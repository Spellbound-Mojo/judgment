"""Fail if a package imports something the package graph does not allow, or reaches into another package's private members.

The graph is the one of the architecture note (section 27.4) and of
docs/content/architecture/packages.md. `A: {B,...}` lists what package A may
import directly, besides `std` and itself. Packages not yet in `src/` are
skipped, so the graph can be written down before the code exists.

The thin judgment entry point may not read private members. The imported
implementation packages retain their structural import/export checks;
this lexical scanner does not infer receiver types or prove member ownership.
Their use of private kernel storage remains prohibited by the source contracts
and review. Dunder members such as __len__ are public.
"""
import re
import sys
import tokenize

from packages import GRAPH, ROOT, export_definitions, exports, import_source, present
import mojo_api
from mojo_source import scan, module_name as source_module, resolve as resolve_source

IMPORT = re.compile(r'^\s*(?:from\s+([A-Za-z_.][\w.]*)\s+import\s+(?:\(([^)]*)\)|([^\n]+))'
                    r'|import\s+([^\n]+))', re.M)


OWNERS = frozenset({'termbank', 'judgment_core'})
"""The packages whose own code may use private members of any value."""

MEMBER_LINT = frozenset({'judgment'})
"""The facade has no private object machinery and must use public APIs only."""

TESTING = set()
"""No non-testing module of `judgment_core` may import `judgment_core.testing`."""


VERDICT_TYPES = frozenset({'Verdict'})
VERDICT_BUILDERS = ('termbank/dag/verdict.mojo', 'judgment_core/checker/')
"""Only `judgment_core`'s checker constructs a `Verdict` (TD1.5, KC1.6): `termbank.dag` advances its verified watermark
over the rows a verdict reports passed and trusts its facts. An entry ending in `/` admits every module under that
directory; `verdict.mojo` declares the type. A qualified name counts too; `rebind` and import aliases need review."""

PUBLIC_SUBPACKAGES = frozenset({'termbank.dag'})
"""Subpackages that other packages import directly rather than through their package's exports: `termbank.dag`'s ids
and rows share names with termbank's own."""


def verdict_builder(rel):
    """Whether the module at `rel` (relative to `src/`) may construct a `Verdict`."""
    return any(rel == b or (b.endswith('/') and rel.startswith(b)) for b in VERDICT_BUILDERS)


def verdict_constructions(text):
    """The constructions of a `Verdict` in a source: (line, name), outside strings and comments."""
    found = []
    for statement in scan(text).statements:
        tokens = [t for t in statement.tokens if t.type != tokenize.STRING]
        for i, token in enumerate(tokens):
            if token.type == tokenize.NAME and token.string in VERDICT_TYPES and i + 1 < len(tokens) and tokens[i + 1].string == '(':
                found.append((token.start[0], token.string))
    return found


def testing_problem(package, path, module, root):
    """Report an import of judgment_core's test-build code that `TESTING` does not allow, or None."""
    if package != 'judgment_core':
        return None
    rel = path.relative_to(root / 'src' / package).as_posix()
    if not rel.startswith('testing/') and (module == 'judgment_core.testing' or module.startswith('judgment_core.testing.')):
        if (rel, module) not in TESTING:
            return f'src/{package}/{rel}: may not import {module} (test-build code, K1.13)'
    return None


def private_members(text):
    """The private members a source reads on something other than `self`: (line, name), outside imports, strings, and comments."""
    source = scan(text)
    found, receivers = [], {0: False}
    for index, statement in enumerate(source.statements):
        scope = source.scopes[statement.scope]
        if statement.scope not in receivers:
            allowed = receivers[scope.parent]
            header = source.statements[scope.statement].words
            if scope.kind == 'struct':
                allowed = False
            elif scope.kind == 'def':
                opening = header.index('(') if '(' in header else len(header)
                args = header[opening + 1:]
                receiver = args[:1] == ('self',) or (len(args) > 1 and args[0] in ('mut', 'out', 'var', 'ref', 'deinit') and args[1] == 'self')
                previous = scope.statement - 1
                static = False
                while previous >= 0 and source.statements[previous].words[:1] == ('@',):
                    static |= source.statements[previous].words[:2] == ('@', 'staticmethod')
                    previous -= 1
                method = source.scopes[scope.parent].kind == 'struct' and receiver and not static
                allowed = method or (allowed and 'self' not in args)
            else:
                target = header[:header.index('in')] if header[:1] == ('for',) and 'in' in header else ()
                if header[:1] == ('except',):
                    target = header[1:-1]
                if header[:1] == ('with',) and 'as' in header:
                    target = header[header.index('as') + 1:-1]
                allowed &= 'self' not in target
            receivers[statement.scope] = allowed
        line, importing = [], False
        for token in statement.tokens:
            if token.type == tokenize.STRING:
                continue
            line.append(token)
            if token.string in ('from', 'import'):
                importing = True
            if token.string == 'self' and line[0].string in ('var', 'ref', 'alias', 'comptime') and not any(t.string == '=' for t in line):
                receivers[statement.scope] = False
            if token.string == '=' and line[0].string == 'self':
                receivers[statement.scope] = False
            if len(line) < 3 or importing:
                continue
            receiver, dot, name = line[-3:]
            if dot.string != '.' or name.type != tokenize.NAME or not name.string.startswith('_'):
                continue
            if name.string.startswith('__') and name.string.endswith('__'):
                continue
            if receiver.type == tokenize.NAME and receiver.string == 'self' and receivers[statement.scope]:
                continue
            found.append((name.start[0], name.string))
        for imp in source.imports:
            if imp.statement == index and 'self' in imp.bindings:
                receivers[statement.scope] = False
    return found


def module_name(path, root):
    """A source's absolute module name, including package entry points."""
    return source_module(path, root / 'src')


def resolve(module, path, root):
    """Resolve a relative import; None means it escapes the owning package."""
    return resolve_source(module, path, root / 'src')


def cycles(graph):
    """Find deterministic back edges with an explicit DFS stack."""
    done, active, problems = set(), {}, []
    for start in sorted(graph):
        if start in done:
            continue
        route = [start]
        active[start] = 0
        stack = [iter(sorted(graph[start]))]
        while stack:
            target = next(stack[-1], None)
            if target is None:
                stack.pop()
                done.add(route[-1])
                del active[route.pop()]
            elif target in active:
                problems.append('internal module cycle: ' + ' -> '.join(route[active[target]:] + [target]))
            elif target not in done:
                active[target] = len(route)
                route.append(target)
                stack.append(iter(sorted(graph[target])))
    return problems


def declared_names(text):
    """Names bound by a module, which take precedence over same-named children."""
    return scan(text).bindings


PORT_ACCESS = {}
"""Per package, the private modules of other packages it may import. Empty: every package imports only public package
exports, and `--api-gate` fails on any entry (`gate_failures`)."""


def check(root=ROOT, port_access=None):
    """Report forbidden package edges, private imports, relative escapes, and facade private-member access.

    `port_access` (default `PORT_ACCESS`) names, per package, the private modules it may import.
    """
    ports = PORT_ACCESS if port_access is None else port_access
    problems = []
    unknown = sorted(p.name for p in (root / 'src').iterdir() if p.is_dir() and p.name not in GRAPH)
    problems += [f'src/{name}: not in the package graph of scripts/packages.py' for name in unknown]
    public = {p: exports(p, root) for p in present(root)}
    # A public subpackage is checked against its own entry point's exports.
    public.update({sub: exports(sub.replace('.', '/'), root) for sub in PUBLIC_SUBPACKAGES if (root / 'src' / sub.replace('.', '/') / '__init__.mojo').exists()})
    paths = [path for package in present(root) for path in sorted((root / 'src' / package).rglob('*.mojo'))]
    graph = {module_name(path, root): set() for path in paths}
    bindings, certain = {}, {}
    for path in paths:
        if path.name == '__init__.mojo':
            try:
                inventory = scan(path.read_text())
                bindings[module_name(path, root)] = inventory.bindings
                certain[module_name(path, root)] = inventory.unconditional_bindings
            except (tokenize.TokenError, IndentationError):
                pass  # The normal scan below reports the error.
    # Namespace directories count as modules too, even without __init__.mojo.
    known_modules = {'.'.join(name.split('.')[:n]) for name in graph for n in range(1, len(name.split('.')) + 1)}
    for package in present(root):
        allowed = GRAPH[package] | {'std', package}
        for path in sorted((root / 'src' / package).rglob('*.mojo')):
            try:
                text = path.read_text()
                source = import_source(text)
                members = private_members(text) if package in MEMBER_LINT else []
            except (tokenize.TokenError, IndentationError) as error:
                problems.append(f'{path.relative_to(root)}: cannot scan imports: {error}')
                continue
            for line, name in members:
                problems.append(f'{path.relative_to(root)}:{line}: {package} may not use the private member {name} (only self, and the owners {", ".join(sorted(OWNERS))})')
            if not verdict_builder(path.relative_to(root / 'src').as_posix()):
                try:
                    verdicts = verdict_constructions(text)
                except (tokenize.TokenError, IndentationError):
                    verdicts = []
                for line, name in verdicts:
                    problems.append(f'{path.relative_to(root)}:{line}: only the judgment_core checker constructs a verdict ({name}; scripts/check_layering.py VERDICT_BUILDERS)')
            for match in IMPORT.finditer(source):
                modules = [match[1]] if match[1] else [s.strip().split()[0] for s in match[4].split('#')[0].split(',') if s.strip()]
                for module in modules:
                    prefix = f'{path.relative_to(root)}: {package} may not import {module}'
                    resolved = resolve(module, path, root)
                    if resolved is None:
                        problems.append(prefix + ' (relative import leaves its package)')
                        continue
                    names = [item.strip().split()[0] for item in (match[2] or match[3] or '').split(',') if item.strip()]
                    targets = {resolved}
                    if names:
                        targets = {resolved + '.' + name if name not in certain.get(resolved, ()) and resolved + '.' + name in known_modules else resolved for name in names}
                    if any(name in bindings.get(resolved, ()) and name not in certain.get(resolved, ()) for name in names):
                        targets.add(resolved)
                    for target in sorted(targets):
                        problem = testing_problem(package, path, target, root)
                        if problem:
                            problems.append(problem)
                            continue
                        if target in graph and target.split('.')[0] == package:
                            graph[module_name(path, root)].add(target)
                    dependency = resolved.split('.')[0]
                    if dependency not in allowed:
                        problems.append(prefix)
                    elif dependency in GRAPH and dependency != package:
                        if resolved != dependency and resolved not in PUBLIC_SUBPACKAGES:
                            if resolved not in ports.get(package, ()):
                                problems.append(prefix + ' (use the package exports)')
                        elif match[1] and (resolved in public or dependency in public):
                            exported = public[resolved] if resolved in public else public[dependency]
                            for name in names:
                                if name and name not in exported:
                                    problems.append(prefix + f': {name} is not exported')
    # judgment_core separates its data owner from operations. termbank deliberately
    # keeps facade methods on TermBank and imports their implementations back.
    return problems + cycles({name: edges for name, edges in graph.items() if name.startswith('judgment_core.') or name == 'judgment_core'})


API_PACKAGES = ('judgment', 'judgment_shell', 'scalar')
"""The packages whose public symbols the stateless public API gate reads."""

API_FORBIDDEN = re.compile(
    r'\b(Kernel|KernelState|CheckedJudgment|CheckedTerm|CheckedType|ProofArena|RegionId|ContextId|TheoryId|DeclId|'
    r'HypId|DagBank|DagView|DagWriter|NodeId|ProofId|HeadId|PoolId|LocalId|CtxId|SegId|RowId|DSetId|HSetId|'
    r'Workspace|WorkspaceSlot|Constructor|Translation|Produced|Scratch|Chunk|_Old\w*)\b')
"""Types no public signature may name: kernel handle and arena names the public API must not reintroduce,
termbank.dag's storage and workspace types, raw storage ids, and the construction engine's and checker's types."""

API_EXCEPTIONS = {'judgment_shell': frozenset({'TheoremSource', 'ImportBase', 'ImportedLayer', 'SnapshotRows'})}
"""Per symbol: the Store implementer's interface names termbank.dag types by design; the facade does not re-export
them."""


def api_findings(root=ROOT):
    """Public symbols of API_PACKAGES whose signature, or a public member's, names an API_FORBIDDEN type.

    Returns a dict: package -> list of (symbol, member or '', sorted forbidden names). A re-exported symbol is read at
    its definition and reported under each package that exports it.
    """
    out = {}
    for package in API_PACKAGES:
        if not (root / 'src' / package / '__init__.mojo').exists():
            continue
        found = []
        allowed = API_EXCEPTIONS.get(package, frozenset())
        for name, target in sorted(export_definitions(package, root).items()):
            if name in allowed:
                continue
            source = root / target.path
            items = [item for item in mojo_api.parse(source)[1] if item.name == target.name] if not target.error else []
            if not items:
                reason = target.error or 'declaration is not inspectable'
                found.append((name, '', [f'unresolved public declaration: {target.path}::{target.name} ({reason})']))
                continue
            for item in items:
                parts = [('', item.signature)] + [(m.name, m.signature) for m in item.members]
                for member, signature in parts:
                    hits = sorted(set(API_FORBIDDEN.findall(signature)))
                    if hits:
                        found.append((name, member, hits))
        out[package] = found
    return out


def gate_failures(findings, port_access=None):
    """Why `--api-gate` fails: public signatures naming forbidden types, and any `PORT_ACCESS` entry left.

    Args:
        findings: `api_findings`' result.
        port_access: The port exceptions (default `PORT_ACCESS`).

    Returns:
        One message per failure; empty when the gate passes.
    """
    ports = PORT_ACCESS if port_access is None else port_access
    failures = [f'{package}.{name}{"." + member if member else ""}: {", ".join(hits)}'
                for package, found in findings.items() for name, member, hits in found]
    failures += [f'PORT_ACCESS still lets {package} import {", ".join(sorted(modules))}: the switch empties it'
                 for package, modules in sorted(ports.items()) if modules]
    return failures


def main(argv=None):
    """Check the layering; with `--api-report` list the public-API gate's findings, with `--api-gate` fail on any.

    The gate reports by default, one count per package; it fails only with `--api-gate`.
    """
    args = sys.argv[1:] if argv is None else argv
    problems = check()
    if problems:
        print('\n'.join(problems))
        return 1
    print('layering ok:', ', '.join(f'{p} -> {", ".join(sorted(GRAPH[p])) or "std"}' for p in present()))
    findings = api_findings()
    counts = ', '.join(f'{p} {len({f[0] for f in found})} symbols ({len(found)} signatures)' for p, found in findings.items())
    print('api gate (' + ('enforced' if '--api-gate' in args else 'report only') + '):', counts)
    if '--api-report' in args or '--api-gate' in args:
        for package, found in findings.items():
            for name, member, hits in found:
                print(f'  {package}.{name}{"." + member if member else ""}: {", ".join(hits)}')
    if '--api-gate' in args:
        failures = gate_failures(findings)
        if failures:
            print('\n'.join(failures))
            return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
