"""How much of an article's conversion can run in parallel: its proof units and their dependencies.

Reads an OpenTheory article (version 6 and the `judgment.extended.N`
commands) as a stack machine over object identities: no term is built and
nothing is checked. Every theorem-producing command is a *step*; the other
commands build names, types, terms and lists.

**Units.** A step belongs to the unit of the steps that consume it. A step
is the root of a unit of its own when `thm` exports it (*export*), when a
declaration command consumes it (`defineConstList`, `defineTypeOp`,
`defineSortedTypeOp`, `instance`, `classRelation`: *declaration*), when
steps of more than one unit consume it (*shared*), or when nothing consumes
it (*dead*). So a unit is one root and the steps that only it uses.

**Dependencies.** A unit depends on the units whose roots its steps consume.
An edge to an export root is *soft*: `thm` states that theorem's sequent, so
a consumer could be computed from the statement before the proof. The other
edges are *hard*. `axiom` steps are leaves: they cite statements.

**Schedule.** `simulate` models a converter whose workers compute whole units
ahead (a unit starts once its dependencies have finished; ready units go in
article order) while the producer commits the steps strictly in article
order, each once its unit has computed it, so the output stays the serial
converter's. `--soft` also waits for soft edges. `--barriers` makes every
declaration command a barrier: no unit starting after it is computed before
the producer has committed it.

**Cost.** Step and command counts scaled by a calibration whose defaults come
from the converter's phase split on the 180 MB prefix at one worker: 100.2 s
of conclusions over that prefix's steps, 37.6 s of stack machine over its
commands, 5.0 s of interning and committing over its steps, and 4.8 s of
decoding and publication. A step count is a proxy: a `subst` over a large
term costs more than a `refl`. The producer also pays a scan at decoding
speed.
"""
import argparse
import heapq
import json
import sys
import time
from array import array

_NUM = -10    # a number n is the entry _NUM - n; names, types, terms and lists are _OBJ
_OBJ = -1

# step commands: (non-step pops above the step operands, step operands, non-step pops below them,
# non-step pushes before the results, step results)
_STEP = {
    b'refl': (1, 0, 0, 0, 1), b'betaConv': (1, 0, 0, 0, 1), b'assume': (1, 0, 0, 0, 1),
    b'axiom': (2, 0, 0, 0, 1), b'defineConst': (2, 0, 0, 1, 1), b'defineInstance': (3, 0, 0, 0, 1),
    b'definitionThm': (1, 0, 0, 0, 1), b'ofClass': (2, 0, 0, 0, 1),
    b'sym': (0, 1, 0, 0, 1), b'absThm': (0, 1, 1, 0, 1), b'subst': (0, 1, 1, 0, 1),
    b'trans': (0, 2, 0, 0, 1), b'appThm': (0, 2, 0, 0, 1), b'eqMp': (0, 2, 0, 0, 1),
    b'deductAntisym': (0, 2, 0, 0, 1), b'proveHyp': (0, 2, 0, 0, 1),
    # declarations that consume a theorem and produce theorems
    b'defineConstList': (0, 1, 1, 1, 1), b'defineTypeOp': (0, 1, 4, 3, 2),
    b'defineSortedTypeOp': (0, 1, 4, 3, 2),
}
_CONSUMES_FOR_DECLARATION = {b'defineConstList', b'defineTypeOp', b'defineSortedTypeOp'}

# other commands: (pops, pushes)
_PLAIN = {
    b'typeOp': (1, 1), b'varType': (1, 1), b'opType': (2, 1), b'const': (1, 1), b'var': (2, 1),
    b'varTerm': (1, 1), b'constTerm': (2, 1), b'appTerm': (2, 1), b'absTerm': (2, 1),
    b'declareTypeOp': (2, 1), b'declareConst': (2, 1), b'overloadedConst': (2, 1), b'sortedVarType': (2, 1),
    b'defineClass': (4, 1), b'nil': (0, 1), b'cons': (2, 1), b'hdTl': (1, 2), b'pop': (1, 0),
    b'version': (1, 0), b'pragma': (1, 0), b'source': (1, 0),
}
_DECLARATIONS = {
    b'defineConst', b'defineConstList', b'defineTypeOp', b'defineSortedTypeOp', b'declareTypeOp',
    b'declareConst', b'overloadedConst', b'defineClass', b'defineInstance', b'instance', b'classRelation',
}

EXPORT, DECLARATION, SHARED, DEAD, SPLIT = 1, 2, 3, 4, 5
KIND_NAMES = {EXPORT: 'export', DECLARATION: 'declaration', SHARED: 'shared', DEAD: 'dead', SPLIT: 'split'}
RULES = sorted(_STEP)
_RULE_INDEX = {r: i for i, r in enumerate(RULES)}


class Graph:
    """An article's steps in article order, with their step operands."""

    def __init__(self):
        self.in0 = array('i')
        self.in1 = array('i')
        self.rule = array('b')
        self.root = array('b')            # EXPORT or DECLARATION when such a command consumed the step
        self.commands_before = array('i')  # non-step commands since the previous step
        self.barriers = array('i')        # the step count at each declaration command
        self.commands = 0
        self.bytes = 0
        self.rule_counts = {}
        self.articles = 0


def scan(path, limit_bytes=None, progress=False):
    """Read the article (or its first `limit_bytes`) once and return its step graph."""
    g = Graph()
    stack = []
    table = {}
    in0, in1, rule_of, root_of, before = g.in0, g.in1, g.rule, g.root, g.commands_before
    plain = 0
    read = 0
    started = time.time()
    with open(path, 'rb') as f:
        for raw in f:
            read += len(raw)
            if limit_bytes is not None and read > limit_bytes:
                read -= len(raw)
                break
            c0 = raw[0]
            if c0 == 34:                      # a name
                stack.append(_OBJ)
                continue
            if 48 <= c0 <= 57:                # a number
                stack.append(_NUM - int(raw))
                continue
            if c0 == 45:                      # a negative number: never a key
                stack.append(_OBJ)
                continue
            c = raw.rstrip()
            if not c or c0 == 35:
                continue
            g.commands += 1
            if progress and g.commands % 20_000_000 == 0:
                print(f'  {read / 1e9:.2f} GB, {len(in0):,} steps, {time.time() - started:.0f} s', file=sys.stderr)
            if c == b'def':
                key = stack.pop()
                table[key] = stack[-1]
                plain += 1
                continue
            if c == b'ref':
                stack.append(table[stack.pop()])
                plain += 1
                continue
            if c == b'remove':
                stack.append(table.pop(stack.pop()))
                plain += 1
                continue
            shape = _STEP.get(c)
            if shape is not None:
                above, n, below, pre, results = shape
                if above:
                    del stack[len(stack) - above:]
                ops = stack[len(stack) - n:] if n else []
                if n:
                    del stack[len(stack) - n:]
                if below:
                    del stack[len(stack) - below:]
                if c in _CONSUMES_FOR_DECLARATION:
                    for x in ops:
                        if x >= 0 and root_of[x] == 0:
                            root_of[x] = DECLARATION
                for _ in range(pre):
                    stack.append(_OBJ)
                a = ops[0] if n > 0 else -1
                b = ops[1] if n > 1 else -1
                r = _RULE_INDEX[c]
                for _ in range(results):
                    in0.append(a)
                    in1.append(b)
                    rule_of.append(r)
                    root_of.append(0)
                    before.append(plain)
                    plain = 0
                    stack.append(len(in0) - 1)
                g.rule_counts[c] = g.rule_counts.get(c, 0) + 1
                if c in _DECLARATIONS:
                    g.barriers.append(len(in0))
                continue
            if c == b'thm':
                del stack[-2:]
                x = stack.pop()
                if x >= 0:
                    root_of[x] = EXPORT
                plain += 1
                continue
            if c == b'instance' or c == b'classRelation':
                x = stack.pop()
                if x >= 0 and root_of[x] == 0:
                    root_of[x] = DECLARATION
                del stack[-3 if c == b'instance' else -2:]
                g.barriers.append(len(in0))
                plain += 1
                continue
            p = _PLAIN.get(c)
            if p is None:
                raise ValueError(f'unknown command {c!r} at byte {read}')
            if p[0]:
                del stack[-p[0]:]
            for _ in range(p[1]):
                stack.append(_OBJ)
            if c == b'version':
                g.articles += 1
            if c in _DECLARATIONS:
                g.barriers.append(len(in0))
            plain += 1
    g.bytes = read
    g.trailing_commands = plain
    return g


_TERM_BASE = -(1 << 40)


def term_sharing(path, g, units, limit_bytes=None, cap=50):
    """How many types and terms the units would build if each built its own: a second pass over the article.

    Every type, term, constant and list is a node with its operand nodes. A unit needs the nodes its steps
    (and its root's `thm` statement) take as operands, transitively. Returns the nodes the article builds,
    the nodes some unit needs, and the sum over units of the nodes each needs; the last over the second is
    the duplication a per-unit build would pay. Stops once that sum passes `cap` times the nodes.
    """
    tin0 = array('i')
    tin1 = array('i')
    step_terms = [[] for _ in range(len(g.in0))]
    export_terms = {}
    stack = []
    table = {}
    steps = 0
    read = 0

    def node(a=-1, b=-1):
        tin0.append(a)
        tin1.append(b)
        return _TERM_BASE - (len(tin0) - 1)

    def tid(x):
        return _TERM_BASE - x if x <= _TERM_BASE else -1

    with open(path, 'rb') as f:
        for raw in f:
            read += len(raw)
            if limit_bytes is not None and read > limit_bytes:
                break
            c0 = raw[0]
            if c0 == 34 or c0 == 45:
                stack.append(_OBJ)
                continue
            if 48 <= c0 <= 57:
                stack.append(_NUM - int(raw))
                continue
            c = raw.rstrip()
            if not c or c0 == 35:
                continue
            if c == b'def':
                key = stack.pop()
                table[key] = stack[-1]
            elif c == b'ref':
                stack.append(table[stack.pop()])
            elif c == b'remove':
                stack.append(table.pop(stack.pop()))
            elif c in _STEP:
                above, n, below, pre, results = _STEP[c]
                operands = []
                for _ in range(above):
                    operands.append(stack.pop())
                for _ in range(n):
                    stack.pop()
                for _ in range(below):
                    operands.append(stack.pop())
                terms = [tid(x) for x in operands if tid(x) >= 0]
                for _ in range(pre):
                    stack.append(node(*(terms[:2] if c == b'defineConst' else [])))
                for _ in range(results):
                    if steps < len(step_terms):
                        step_terms[steps] = terms
                    stack.append(steps)
                    steps += 1
            elif c == b'thm':
                concl = tid(stack.pop())
                hyps = tid(stack.pop())
                x = stack.pop()
                if x >= 0:
                    export_terms[x] = [t for t in (concl, hyps) if t >= 0]
            elif c == b'instance' or c == b'classRelation':
                del stack[-(4 if c == b'instance' else 3):]
            elif c == b'hdTl':
                t = tid(stack.pop())
                stack.append(_TERM_BASE - tin0[t] if t >= 0 and tin0[t] >= 0 else _OBJ)
                stack.append(_TERM_BASE - tin1[t] if t >= 0 and tin1[t] >= 0 else _OBJ)
            elif c in _PLAIN:
                pops, pushes = _PLAIN[c]
                operands = [tid(stack.pop()) for _ in range(pops)]
                if pushes:
                    if c == b'cons':  # (tail, head) popped: keep head first
                        stack.append(node(operands[1], operands[0]))
                    else:
                        ins = [t for t in operands if t >= 0][:2]
                        stack.append(node(*ins))
            else:
                raise ValueError(f'unknown command {c!r}')
    nodes = len(tin0)
    stamp = array('i', [-1]) * nodes
    needed = bytearray(nodes)
    total = 0
    owner = units.owner
    roots = [[] for _ in range(units.count)]
    for st in range(min(steps, len(owner))):
        if step_terms[st]:
            roots[owner[st]].extend(step_terms[st])
    for x, ts in export_terms.items():
        if x < len(owner):
            roots[owner[x]].extend(ts)
    for u in range(units.count):
        todo = [t for t in roots[u] if t >= 0]
        while todo:
            t = todo.pop()
            if stamp[t] == u:
                continue
            stamp[t] = u
            needed[t] = 1
            total += 1
            a, b = tin0[t], tin1[t]
            if a >= 0 and stamp[a] != u:
                todo.append(a)
            if b >= 0 and stamp[b] != u:
                todo.append(b)
        if total > cap * max(1, nodes):
            return dict(nodes=nodes, needed=None, per_unit_total=total, duplication=None, stopped_at_unit=u)
    distinct = sum(needed)
    return dict(nodes=nodes, needed=distinct, per_unit_total=total,
                duplication=total / distinct if distinct else 0)


class Units:
    """The units of a graph, numbered in the order of their roots (article order)."""

    def __init__(self, g, split=None):
        n = len(g.in0)
        in0, in1, root_of = g.in0, g.in1, g.root
        cut = bytearray(n)
        if split:
            # A step whose exclusive subtree (the steps only it consumes, transitively, short of other cuts) has
            # at least `split` steps also roots a unit: a proof's independent subproofs become units of their own.
            consumers = bytearray(n)
            for s in range(n):
                a, b = in0[s], in1[s]
                if a >= 0 and consumers[a] < 2:
                    consumers[a] += 1
                if b >= 0 and b != a and consumers[b] < 2:
                    consumers[b] += 1
            size = array('i', [0]) * n
            for s in range(n):
                k = 1
                a, b = in0[s], in1[s]
                if a >= 0 and consumers[a] == 1 and not root_of[a] and not cut[a]:
                    k += size[a]
                if b >= 0 and b != a and consumers[b] == 1 and not root_of[b] and not cut[b]:
                    k += size[b]
                size[s] = k
                if k >= split:
                    cut[s] = 1
            del consumers, size
        seen = array('i', [-1]) * n
        multi = bytearray(n)
        owner = array('i', [0]) * n
        roots = array('i')
        kinds = array('b')
        for s in range(n - 1, -1, -1):
            kind = root_of[s]
            if not kind:
                if seen[s] < 0:
                    kind = DEAD
                elif multi[s]:
                    kind = SHARED
                elif cut[s]:
                    kind = SPLIT
            if kind:
                u = len(roots)
                roots.append(s)
                kinds.append(kind)
            else:
                u = seen[s]
            owner[s] = u
            for x in (in0[s], in1[s]):
                if x >= 0:
                    if seen[x] < 0:
                        seen[x] = u
                    elif seen[x] != u:
                        multi[x] = 1
        count = len(roots)
        last = count - 1
        for s in range(n):
            owner[s] = last - owner[s]
        roots.reverse()
        kinds.reverse()
        self.owner, self.roots, self.kinds, self.count = owner, roots, kinds, count
        self.steps = array('i', [0]) * count
        self.commands = array('i', [0]) * count
        self.first = array('i', [-1]) * count
        hard = [[] for _ in range(count)]
        soft = [[] for _ in range(count)]
        before = g.commands_before
        for s in range(n):
            u = owner[s]
            self.steps[u] += 1
            self.commands[u] += before[s]
            if self.first[u] < 0:
                self.first[u] = s
            for x in (in0[s], in1[s]):
                if x >= 0:
                    v = owner[x]
                    if v != u:
                        (soft if kinds[v] == EXPORT else hard)[u].append(v)
        self.hard = [sorted(set(h)) for h in hard]
        self.soft = [sorted(set(h)) for h in soft]


def shape(g, units):
    """Counts, sizes and the critical path, in steps."""
    count = units.count
    kinds = {}
    for k in units.kinds:
        kinds[KIND_NAMES[k]] = kinds.get(KIND_NAMES[k], 0) + 1
    steps = sorted(units.steps)
    total = sum(steps)

    def critical(edges):
        finish = array('q', [0]) * count
        for u in range(count):
            finish[u] = units.steps[u] + max((finish[v] for v in edges(u)), default=0)
        return max(finish, default=0)

    def pct(q):
        return steps[min(len(steps) - 1, int(q * len(steps)))] if steps else 0

    depth = array('i', [0]) * len(g.in0)
    in0, in1 = g.in0, g.in1
    longest = 0
    for s in range(len(in0)):
        a, b = in0[s], in1[s]
        d = 1 + max(depth[a] if a >= 0 else 0, depth[b] if b >= 0 else 0)
        depth[s] = d
        if d > longest:
            longest = d
    del depth
    hard_cp = critical(lambda u: units.hard[u])
    all_cp = critical(lambda u: units.hard[u] + units.soft[u])
    return dict(
        bytes=g.bytes, articles=g.articles, commands=g.commands, steps=len(g.in0),
        units=count, units_by_root=kinds,
        unit_steps=dict(mean=total / count if count else 0, p50=pct(0.5), p90=pct(0.9), p99=pct(0.99),
                        max=steps[-1] if steps else 0),
        largest_unit_share=(steps[-1] / total) if total else 0,
        hard_edges=sum(len(h) for h in units.hard), soft_edges=sum(len(h) for h in units.soft),
        critical_path_steps_hard=hard_cp, critical_path_steps_all=all_cp,
        parallelism_bound_hard=total / hard_cp if hard_cp else 0,
        parallelism_bound_all=total / all_cp if all_cp else 0,
        step_critical_path=longest, step_parallelism_bound=total / longest if longest else 0,
        declaration_barriers=len(g.barriers),
        rules={k.decode(): v for k, v in sorted(g.rule_counts.items())},
    )


def simulate(g, units, workers, cal, soft=False, barriers=False, terms_serial=False):
    """Wall time of the model converter with `workers` unit workers and one producer (seconds).

    With `terms_serial` the producer builds every type and term itself (the stack machine stays serial) and the
    workers only compute steps; otherwise each unit's worker builds the terms its steps follow.
    """
    count = units.count
    command = 0.0 if terms_serial else cal['command'] * cal.get('term_duplication', 1.0)
    cost = [units.steps[u] * cal['step'] + units.commands[u] * command for u in range(count)]
    if terms_serial:
        cal = dict(cal, scan=cal['scan'] + cal['command'])
    finish = [0.0] * count
    start = [0.0] * count
    free = [0.0] * workers
    heapq.heapify(free)
    owner = units.owner
    n = len(g.in0)
    # The producer: scans, then commits each step in article order once its unit has computed it.
    per_step_commit = cal['commit']
    scan_per_command = cal['scan']
    order = sorted(range(count), key=lambda u: units.first[u])
    # Barrier: a unit whose first step is at or after barrier position b waits for the producer to pass b.
    # The producer's progress depends on the units, so barriers are resolved in one forward sweep below.
    barrier_positions = list(g.barriers) if barriers else []
    produced_at = {}  # step position -> time the producer committed it (only needed at barrier positions)
    if not barriers:
        for u in order:
            ready = max((finish[v] for v in units.hard[u] + (units.soft[u] if soft else [])), default=0.0)
            w = heapq.heappop(free)
            start[u] = max(w, ready)
            finish[u] = start[u] + cost[u]
            heapq.heappush(free, finish[u])
        return _commit(g, units, start, cost, cal), max(finish, default=0.0)
    # With barriers: dispatch units in article order, but a unit past a barrier waits for the producer's commit
    # of every step before it. Interleave dispatch and commit.
    bi = 0
    committed = 0.0
    step_time = cal['step']
    progress = [0] * count  # steps of each unit the producer has committed
    t = 0.0
    s = 0
    ui = 0
    while ui < count or s < n:
        u = order[ui] if ui < count else None
        limit = units.first[u] if u is not None else n
        # A barrier at or before this unit's first step must be committed before the unit starts.
        while bi < len(barrier_positions) and barrier_positions[bi] <= limit and s < barrier_positions[bi]:
            # commit up to the barrier: the units owning those steps must have been dispatched already
            target = barrier_positions[bi]
            while s < target:
                v = owner[s]
                ready = start[v] + (progress[v] + 1) * (cost[v] / max(1, units.steps[v]))
                t = max(t, ready) + per_step_commit + g.commands_before[s] * scan_per_command
                progress[v] += 1
                s += 1
            bi += 1
        if u is None:
            while s < n:
                v = owner[s]
                ready = start[v] + (progress[v] + 1) * (cost[v] / max(1, units.steps[v]))
                t = max(t, ready) + per_step_commit + g.commands_before[s] * scan_per_command
                progress[v] += 1
                s += 1
            break
        gate = t if (bi > 0 and barrier_positions[bi - 1] <= limit) else 0.0
        ready = max([finish[v] for v in units.hard[u] + (units.soft[u] if soft else [])] + [gate])
        w = heapq.heappop(free)
        start[u] = max(w, ready)
        finish[u] = start[u] + cost[u]
        heapq.heappush(free, finish[u])
        ui += 1
    return t + cal['fixed'], max(finish, default=0.0)


def _commit(g, units, start, cost, cal):
    owner = units.owner
    done = [0] * units.count
    t = 0.0
    per_step = cal['commit']
    scan = cal['scan']
    before = g.commands_before
    for s in range(len(g.in0)):
        u = owner[s]
        done[u] += 1
        ready = start[u] + done[u] * (cost[u] / units.steps[u])
        t = max(t, ready) + per_step + before[s] * scan
    return t + cal['fixed']


def calibration(g, args):
    """Seconds per step, per command, per commit and fixed, from the reference phase split."""
    steps = args.reference_steps or len(g.in0)
    commands = args.reference_commands or g.commands
    return dict(
        step=args.conclusions / steps,
        command=args.stack_machine / commands,
        commit=args.interning / steps,
        scan=args.decoding / commands,
        fixed=args.publication * (len(g.in0) / steps),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('article')
    parser.add_argument('--limit-bytes', type=float, help='read only this prefix (whole lines)')
    parser.add_argument('--workers', default='1,2,4,8,16,32', help='worker counts to simulate')
    parser.add_argument('--conclusions', type=float, default=100.2, help='reference: seconds of conclusions')
    parser.add_argument('--stack-machine', type=float, default=37.6, help='reference: seconds of stack machine')
    parser.add_argument('--interning', type=float, default=5.0, help='reference: seconds of interning and commit')
    parser.add_argument('--decoding', type=float, default=1.2, help='reference: seconds of decoding (the scan)')
    parser.add_argument('--publication', type=float, default=3.6, help='reference: seconds of publication')
    parser.add_argument('--reference-steps', type=int, help='steps of the reference prefix (default: this input)')
    parser.add_argument('--reference-commands', type=int, help='commands of the reference prefix')
    parser.add_argument('--modes', default='hard,hard_and_soft,hard_with_barriers',
                        help='simulations to run: hard, hard_and_soft, hard_with_barriers')
    parser.add_argument('--split', type=int, help='also root a unit at every exclusive subproof of this many steps')
    parser.add_argument('--terms', action='store_true',
                        help='also measure how many terms the units share (a second pass; prefixes only)')
    parser.add_argument('--term-duplication', type=float, default=1.0,
                        help='scale each unit\'s stack-machine work by this factor (terms several units rebuild)')
    parser.add_argument('--progress', action='store_true')
    args = parser.parse_args()
    t0 = time.time()
    g = scan(args.article, int(args.limit_bytes) if args.limit_bytes else None, args.progress)
    t1 = time.time()
    units = Units(g, args.split)
    t2 = time.time()
    report = shape(g, units)
    cal = calibration(g, args)
    cal['term_duplication'] = args.term_duplication
    serial = len(g.in0) * (cal['step'] + cal['commit']) + g.commands * (cal['command'] + cal['scan']) + cal['fixed']
    report['calibration'] = cal
    report['serial_seconds'] = serial
    sims = {}
    for w in [int(x) for x in args.workers.split(',')]:
        row = {}
        for name, soft, barriers, terms_serial in (('hard', False, False, False), ('hard_and_soft', True, False, False),
                                                   ('hard_with_barriers', False, True, False),
                                                   ('terms_serial', False, False, True)):
            if name not in args.modes.split(','):
                continue
            wall, compute = simulate(g, units, w, cal, soft, barriers, terms_serial)
            row[name] = dict(wall=round(wall, 1), speedup=round(serial / wall, 2) if wall else 0)
        sims[w] = row
    report['simulated'] = sims
    if args.terms:
        report['terms'] = term_sharing(args.article, g, units, int(args.limit_bytes) if args.limit_bytes else None)
    report['tool_seconds'] = dict(scan=round(t1 - t0, 1), units=round(t2 - t1, 1), rest=round(time.time() - t2, 1))
    print(json.dumps(report, indent=1))


if __name__ == '__main__':
    main()
