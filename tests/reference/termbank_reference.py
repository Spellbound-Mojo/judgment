"""Reference model of termbank's structural hash, metadata, and structural order.

It defines the values termbank must reproduce (docs/content/spec/termbank.md):
`fnv1a64`, `mix64`, `combine`, the structural hash, loose bound, and flags of
a node, and the structural order. A local atom is its binding site: its
payload is a `LOCAL` row, which gives its binding depth, its name and its
type. Run it from the repository root:

    python3 tests/reference/termbank_reference.py           # print the vectors, check the vector file
    python3 tests/reference/termbank_reference.py --check   # the same
    python3 tests/reference/termbank_reference.py --write   # regenerate the vector file

A head is identified by its id, not its name: two heads may
share a name, and then they have the same key. `Head.id` stands for the
head's index in the bank, which is its registration order.

The structural order (T1.6) compares a pair of nodes:

1. the same node: equal;
2. otherwise their structural hashes, as unsigned integers;
3. then, in this order, head key, head name (its UTF-8 bytes), payload
   hash, pooled bytes (empty for a head that is not pooled), and argument
   count; byte strings compare as unsigned bytes, a proper prefix first;
4. then the arguments left to right, each pair by this same order;
5. last, for a pair whose content is equal, the head indices, and for two
   local atoms their `LOCAL` row ids.

A local atom's structural hash folds `combine` from 0 over the `local` head's
key, its binding depth, `fnv1a64` of its name, and its type's structural hash;
in step 3 its payload hash is its depth and its pooled bytes are its name.

`compare` is this definition. `compare_iterative` is T1.6's iterative form:
a stack of pairs, with a deferred head-index comparison for each pair whose
arguments all compared equal. Generating the vector file checks that the
two agree on every pair, in both hash modes.

The vector file, tests/reference/termbank_vectors.txt, lists random terms
drawn by `generate` with SplitMix64 (each draw adds GOLDEN to the state and
returns mix64 of it) from a fixed seed: bound variables under binders,
pooled and immediate payloads, heads that share a name, and local atoms:
some at one depth with one name and different types, and some that repeat
another's binding site in a separate `LOCAL` row, as on another chain. Every
node it lists is distinct and comes after its arguments, and a local's type
comes before its `LOCAL` row. It is plain text, one record per line, fields
separated by one space:

    termbank-vectors FORMAT SEED                    TERMBANK_FORMAT, then the seed
    head H NAME ARITY N KIND BINDER BVAR FLAGS      one per head, H = 0, 1,... in order
    local R DEPTH NAME TYPE                         a LOCAL row, R = 0, 1,... in order
    node I H PAYLOAD K A1... AK SHASH LOOSE FLAGS  one per node, I = 0, 1,... in order
    cmp I J ORDER WEAK                              one per pair of nodes I < J

A `local` line precedes the first node line of its atom: DEPTH is its
binding depth, NAME its name, TYPE the node number of its type.
ARITY is `fixed` or `atleast`, with the count N. KIND is `none`,
`immediate`, or `pooled`. BVAR is 1 for the bound-variable head, else 0.
PAYLOAD is `-` under a `none` head; `i:` and 16 hexadecimal digits under an
`immediate` one (under `local`, the `LOCAL` row R); `p:` and the bytes, two hexadecimal digits each (possibly
none), under a `pooled` one. A1... AK are the argument node numbers. SHASH
is the structural hash, 16 hexadecimal digits; LOOSE the loose bound; FLAGS
the node's flags. ORDER is compare(I, J); WEAK is compare(I, J) in the
`weak_hash` test build, whose mix64 returns 0, so that every structural
hash is 0. Each is -1 or 1. SEED and other hexadecimal digits are lower
case; all other numbers are decimal. NAME contains no whitespace.
"""
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from literal_reference import rational_bytes

MASK = (1 << 64) - 1
GOLDEN = 0x9E3779B97F4A7C15
TERMBANK_FORMAT = 2


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & MASK
    return h


def mix64(z: int) -> int:
    """SplitMix64's finalizer."""
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def combine(h: int, x: int) -> int:
    return mix64(h ^ ((x + GOLDEN + ((h << 6) & MASK) + (h >> 2)) & MASK))


NONE, IMMEDIATE, POOLED = 0, 1, 2


@dataclass(frozen=True)
class Head:
    name: str
    payload: int = NONE          # NONE, IMMEDIATE or POOLED
    binder: int = 0              # variables bound over the last argument
    bvar: bool = False           # the bound-variable atom
    id: int = 0                  # registration order; separates heads that share a name
    flags: int = 0               # client bits, propagated upward; not hashed

    @property
    def key(self) -> int:
        return fnv1a64(self.name.encode())


@dataclass(frozen=True)
class Local:
    """A `LOCAL` row: a binding site, its depth, name and type. Two rows may share all three."""
    row: int
    depth: int
    name: str
    type: 'Node'


@dataclass(frozen=True)
class Node:
    head: Head
    payload: 'int | bytes | Local' = 0
    args: tuple = field(default=())


def is_local(node: Node) -> bool:
    return isinstance(node.payload, Local)


def payload_hash(node: Node) -> int:
    if is_local(node):
        return node.payload.depth
    if node.head.payload == IMMEDIATE:
        return node.payload & MASK
    if node.head.payload == POOLED:
        return fnv1a64(node.payload)
    return 0


def pooled_bytes(node: Node) -> bytes:
    if is_local(node):
        return node.payload.name.encode()
    return node.payload if node.head.payload == POOLED else b''


def shash(node: Node) -> int:
    """combine over [key, payload hash, argument count, shash of each argument], from 0.

    A local atom folds over [key, depth, fnv1a64(name), shash(type)] instead.
    """
    if is_local(node):
        h = 0
        for x in (node.head.key, node.payload.depth, fnv1a64(node.payload.name.encode()), shash(node.payload.type)):
            h = combine(h, x)
        return h
    h = 0
    for x in (node.head.key, payload_hash(node), len(node.args), *(shash(a) for a in node.args)):
        h = combine(h, x)
    return h


def weak_shash(node: Node) -> int:
    """The structural hash of the `weak_hash` test build: mix64 returns 0, so every hash is 0."""
    return 0


def loose_bound(node: Node) -> int:
    if is_local(node):
        return 0
    if node.head.bvar:
        return node.payload + 1
    result = 0
    for i, a in enumerate(node.args):
        bound = node.head.binder if i == len(node.args) - 1 else 0
        result = max(result, loose_bound(a) - bound)
    return result


def flags(node: Node) -> int:
    """The head's flags OR the flags of every argument."""
    result = node.head.flags
    for a in node.args:
        result |= flags(a)
    return result


def _sign(x, y) -> int:
    return (x > y) - (x < y)


def content_order(a: Node, b: Node, hash_of=shash) -> int:
    """Steps 2 and 3 of the order: structural hashes, then the pair's own content."""
    c = _sign(hash_of(a), hash_of(b))
    if c:
        return c
    ka = (a.head.key, a.head.name.encode(), payload_hash(a), pooled_bytes(a), len(a.args))
    kb = (b.head.key, b.head.name.encode(), payload_hash(b), pooled_bytes(b), len(b.args))
    return _sign(ka, kb)


def compare(a: Node, b: Node, hash_of=shash) -> int:
    """The structural order, defined pair by pair: -1, 0, or 1."""
    if a == b:
        return 0
    c = content_order(a, b, hash_of)
    if c:
        return c
    for x, y in zip(a.args, b.args):
        c = compare(x, y, hash_of)
        if c:
            return c
    return _last_step(a, b)


def _last_step(a: Node, b: Node) -> int:
    """Step 5: head indices, then LOCAL row ids for two local atoms."""
    if a.head.id != b.head.id:
        return -1 if a.head.id < b.head.id else 1
    assert is_local(a) and is_local(b) and a.payload.row != b.payload.row, 'equal content in two nodes'
    return -1 if a.payload.row < b.payload.row else 1


def compare_iterative(a: Node, b: Node, hash_of=shash) -> int:
    """T1.6's iterative form of `compare`: one budget unit per pair popped."""
    stack = [(a, b, False)]
    while stack:
        x, y, deferred = stack.pop()
        if deferred:
            # Every argument pair of (x, y) compared equal: heads or LOCAL rows differ.
            return _last_step(x, y)
        if x == y:
            continue
        c = content_order(x, y, hash_of)
        if c:
            return c
        stack.append((x, y, True))
        stack.extend((p, q, False) for p, q in reversed(tuple(zip(x.args, y.args))))
    return 0


# The heads the kernel registers, as used in the vectors.
BVAR = Head('bvar', IMMEDIATE, bvar=True)
LOCAL = Head('local', IMMEDIATE, id=1, flags=1)
LAM = Head('lam', binder=1)
SCALAR = Head('type:scalar.Scalar')
PLUS = Head('const:scalar.plus')
X = Head('const:session.x')
Y = Head('const:session.y')
RAT = Head('lit:scalar.rational', POOLED)


def vectors():
    x, y = Node(X), Node(Y)
    two = Node(RAT, rational_bytes(Fraction(2)))
    rows = [
        ('fnv1a64("")', fnv1a64(b'')),
        ('fnv1a64("a")', fnv1a64(b'a')),
        ('mix64(1)', mix64(1)),
        ('combine(0, 0)', combine(0, 0)),
        ('shash(x)', shash(x)),
        ('shash(y)', shash(y)),
        ('shash(plus(x, y))', shash(Node(PLUS, 0, (x, y)))),
        ('shash(plus(y, x))', shash(Node(PLUS, 0, (y, x)))),
        ('shash(bvar 0)', shash(Node(BVAR, 0))),
        ('shash(lam(Scalar, bvar 0))', shash(Node(LAM, 0, (Node(SCALAR), Node(BVAR, 0))))),
        ('shash(rational 2)', shash(two)),
        ('shash(local 1 x : Scalar)', shash(Node(LOCAL, Local(0, 1, 'x', Node(SCALAR))))),
    ]
    return rows, compare(x, y), loose_bound(Node(LAM, 0, (Node(SCALAR), Node(BVAR, 1))))


# Generated vectors.

SEED = 0x7465726D62616E6B        # "termbank" in ASCII
NODES = 80                       # nodes in the vector file
MAX_SIZE = 40                    # the largest tree a generated node unfolds to
VECTOR_FILE = Path(__file__).with_name('termbank_vectors.txt')
KIND_NAMES = ('none', 'immediate', 'pooled')


class SplitMix64:
    """Vigna's SplitMix64: each draw adds GOLDEN to the state and returns mix64 of it."""

    def __init__(self, seed: int):
        self.state = seed & MASK

    def next(self) -> int:
        self.state = (self.state + GOLDEN) & MASK
        return mix64(self.state)

    def below(self, n: int) -> int:
        """A draw modulo n."""
        return self.next() % n

    def choice(self, items):
        return items[self.below(len(items))]


def generator_heads():
    """The heads of the generated terms, in registration order: (head, arity, count)."""
    specs = [
        # name, payload, binder, bvar, flags, arity, count
        ('bvar', IMMEDIATE, 0, True, 0, 'fixed', 0),
        ('local', IMMEDIATE, 0, False, 1, 'fixed', 0),      # the kernel's local bit
        ('tvar', POOLED, 0, False, 2, 'fixed', 0),          # the kernel's type-variable bit
        ('app', NONE, 0, False, 0, 'atleast', 2),
        ('lam', NONE, 1, False, 0, 'fixed', 2),
        ('let', NONE, 1, False, 0, 'fixed', 3),
        ('arrow', NONE, 0, False, 0, 'fixed', 2),
        ('type:scalar.Scalar', NONE, 0, False, 0, 'fixed', 0),
        ('const:scalar.plus', NONE, 0, False, 0, 'atleast', 2),
        ('lit:scalar.rational', POOLED, 0, False, 0, 'fixed', 0),
        ('const:session.x', NONE, 0, False, 0, 'fixed', 0),
        ('const:session.f', NONE, 0, False, 0, 'fixed', 1),
        ('const:session.x', NONE, 0, False, 0, 'fixed', 0),  # another session's x
        ('const:session.f', NONE, 0, False, 0, 'fixed', 1),  # another session's f
    ]
    return [(Head(name, payload, binder, bvar, index, flag_bits), arity, count)
            for index, (name, payload, binder, bvar, flag_bits, arity, count) in enumerate(specs)]


def _payload(rng: SplitMix64, head: Head):
    if head.bvar:
        return rng.choice((0, 0, 1, 2, 3, (1 << 32) - 2))   # the largest index termbank accepts
    if head.name == 'tvar':
        return rng.choice((b'a', b'b', 'α'.encode()))
    if head.payload == POOLED:
        return rational_bytes(Fraction(rng.below(7) - 3, 1 + rng.below(3)))
    return 0


def _swap(node: Node, partner: dict) -> Node:
    """`node` with every head that has a same-named partner replaced by it."""
    return Node(partner.get(node.head, node.head), node.payload, tuple(_swap(a, partner) for a in node.args))


def generate(seed: int = SEED, count: int = NODES):
    """Random distinct nodes, each after its arguments: (heads, nodes)."""
    rng = SplitMix64(seed)
    heads = generator_heads()
    by_name = {}
    for head, _, _ in heads:
        by_name.setdefault(head.name, []).append(head)
    partner = {}
    for pair in by_name.values():
        if len(pair) == 2:
            partner[pair[0]], partner[pair[1]] = pair[1], pair[0]
    nodes, size, locals_ = [], {}, []
    type_heads = ('type:scalar.Scalar', 'tvar', 'arrow')

    def add(node: Node):
        if is_local(node):
            add(node.payload.type)
        for a in node.args:
            add(a)
        if node not in size:
            size[node] = 1 + sum(size[a] for a in node.args)
            nodes.append(node)

    while len(nodes) < count:
        if nodes and rng.below(8) == 0:
            # A twin: the same term over the same-named heads, so that the
            # pair's hashes and content are equal and only head indices differ.
            add(_swap(rng.choice(nodes), partner))
            continue
        head, arity, n = rng.choice(heads)
        if head.name == 'local':
            # A local atom over a LOCAL row. Depths and names are few, so locals
            # share a depth and a name with different types; one in two repeats
            # another's binding site in a new row, as on another chain.
            if locals_ and rng.below(2) == 0:
                site = rng.choice(locals_)
                depth, name, type_ = site.depth, site.name, site.type
            else:
                types = [x for x in nodes if x.head.name in type_heads]
                if not types:
                    continue
                depth, name, type_ = 1 + rng.below(3), rng.choice(('x', 'y', 'x')), rng.choice(types)
            local = Local(len(locals_), depth, name, type_)
            locals_.append(local)
            add(Node(head, local))
            continue
        k = n + (rng.below(2) if arity == 'atleast' else 0)
        if k and not nodes:
            continue
        args = tuple(rng.choice(nodes) for _ in range(k))
        if 1 + sum(size[a] for a in args) > MAX_SIZE:
            continue
        add(Node(head, _payload(rng, head), args))
    return heads, nodes[:count]


def _payload_text(node: Node) -> str:
    if node.head.payload == NONE:
        return '-'
    if is_local(node):
        return f'i:{node.payload.row:016x}'
    if node.head.payload == IMMEDIATE:
        return f'i:{node.payload:016x}'
    return 'p:' + node.payload.hex()


def vector_lines(seed: int = SEED, count: int = NODES):
    """The lines of the vector file, in the format of the module docstring."""
    heads, nodes = generate(seed, count)
    number = {node: i for i, node in enumerate(nodes)}
    lines = [f'termbank-vectors {TERMBANK_FORMAT} {seed:016x}']
    for head, arity, n in heads:
        assert head.name and not any(ch.isspace() for ch in head.name)
        lines.append(f'head {head.id} {head.name} {arity} {n} {KIND_NAMES[head.payload]} '
                     f'{head.binder} {int(head.bvar)} {head.flags}')
    for i, node in enumerate(nodes):
        if is_local(node):
            local = node.payload
            assert not any(ch.isspace() for ch in local.name)
            lines.append(f'local {local.row} {local.depth} {local.name} {number[local.type]}')
        fields = ['node', str(i), str(node.head.id), _payload_text(node), str(len(node.args))]
        fields += [str(number[a]) for a in node.args]
        fields += [f'{shash(node):016x}', str(loose_bound(node)), str(flags(node))]
        lines.append(' '.join(fields))
    for i, a in enumerate(nodes):
        for j in range(i + 1, len(nodes)):
            b = nodes[j]
            order, weak = compare(a, b), compare(a, b, weak_shash)
            assert order == compare_iterative(a, b) == -compare_iterative(b, a)
            assert weak == compare_iterative(a, b, weak_shash) == -compare_iterative(b, a, weak_shash)
            lines.append(f'cmp {i} {j} {order} {weak}')
    return lines


def main(argv) -> int:
    rows, order, bound = vectors()
    for name, value in rows:
        print(f'{name:32} 0x{value:016x}')
    print(f'{"compare(x, y)":32} {order}')
    print(f'{"loose_bound(lam(Scalar, bvar 1))":32} {bound}')
    text = '\n'.join(vector_lines()) + '\n'
    if argv == ['--write']:
        VECTOR_FILE.write_text(text, encoding='utf-8')
        print(f'wrote {VECTOR_FILE.name}')
        return 0
    if argv not in ([], ['--check']):
        print('usage: termbank_reference.py [--check | --write]', file=sys.stderr)
        return 2
    if not VECTOR_FILE.is_file() or VECTOR_FILE.read_text(encoding='utf-8') != text:
        print(f'{VECTOR_FILE.name} is missing or stale: run with --write', file=sys.stderr)
        return 1
    print(f'{VECTOR_FILE.name} is up to date')
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
