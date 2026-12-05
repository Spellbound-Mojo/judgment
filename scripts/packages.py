"""Repository package metadata, shared by build, import, and documentation gates.

Dependencies are direct imports from architecture/packages.md. Repository
packages expose only the names exported by their __init__.mojo; internal
modules remain accessible to their owning package. `apn_mojo` and `fp`
(fp_mojo) are external graph leaves. Pixi installs APN from modular-community;
activation compiles the FP revision pinned in dependencies.toml.
"""
import os
from pathlib import Path

from mojo_source import import_source, scan

ROOT = Path(__file__).resolve().parent.parent
EXTERNAL = frozenset({'apn_mojo', 'fp', 'polynomials', 'poly'})
"""Compiled modules that pixi installs into the environment's lib/mojo; builds never stage them."""


def installed_module(name):
    """The pixi or conda-build environment's compiled file for an external module."""
    prefix = os.environ.get('CONDA_PREFIX') or os.environ.get('PREFIX')
    if not prefix:
        raise KeyError('CONDA_PREFIX')
    return Path(prefix) / 'lib' / 'mojo' / f'{name}.mojoc'


GRAPH = {
    'termbank': frozenset({'fp'}),
    'judgment_core': frozenset({'termbank', 'apn_mojo', 'fp'}),
    'judgment_shell': frozenset({'judgment_core', 'termbank', 'apn_mojo', 'fp'}),
    'judgment_nat': frozenset({'judgment_core', 'judgment_shell', 'termbank', 'apn_mojo', 'fp'}),
    'judgment_search': frozenset({'judgment_shell', 'judgment_core', 'fp'}),
    'scalar': frozenset({'judgment_core', 'judgment_shell', 'termbank', 'apn_mojo', 'fp'}),
    'judgment': frozenset({'judgment_shell', 'scalar'}),
    'judgment_store': frozenset({'judgment_core', 'judgment_shell', 'termbank', 'apn_mojo', 'fp'}),
}
# Insertion order is build order; every repository dependency precedes its user.
PACKAGES = tuple(GRAPH)
OPTIONAL = frozenset({'judgment_store', 'judgment_nat', 'judgment_search'})


def present(root=ROOT):
    """Packages with an entry point, in build order, without requiring Mojo."""
    return [p for p in PACKAGES if (root / 'src' / p / '__init__.mojo').is_file()]


def build_packages(root=ROOT, with_store=False, with_nat=False, with_search=False):
    """The default system and, when requested, its optional persistence, natural-number and search components."""
    chosen = {'judgment_store': with_store, 'judgment_nat': with_nat, 'judgment_search': with_search}
    return [p for p in present(root) if p not in OPTIONAL or chosen[p]]


def known_packages():
    """Repository packages and explicitly named external graph leaves."""
    return set(GRAPH).union(*(set(values) for values in GRAPH.values()))


def dependency_closure(names):
    """Package names and their transitive prerequisites, using the shared graph."""
    found, pending = set(), list(names)
    while pending:
        name = pending.pop()
        if name not in found:
            found.add(name)
            pending.extend(GRAPH.get(name, ()))
    return found


def _defining(root, path, name, depth=0):
    """The file that defines `name`, following a module's own relative re-exports of it."""
    file = root / path
    if not file.is_file() and (root / path[:-len('.mojo')] / '__init__.mojo').is_file():
        path = path[:-len('.mojo')] + '/__init__.mojo'
        file = root / path
    if depth > 8 or not file.is_file():
        return path
    source = scan(file.read_text())
    for imp in source.imports:
        if source.module_scope(imp.scope) and imp.module.startswith('.') and not imp.module.startswith('..'):
            if any(n == name and not alias for n, alias in imp.names):
                sibling = str(Path(path).parent / (imp.module[1:].replace('.', '/') + '.mojo'))
                return _defining(root, sibling, name, depth + 1)
    return path


def exports(package, root=ROOT):
    """Exported names and their defining source paths, read from the entry point."""
    out = {}
    source = scan((root / 'src' / package / '__init__.mojo').read_text())
    for imp in source.imports:
        if source.module_scope(imp.scope) and imp.module.startswith('.'):
            for name, alias in imp.names:
                out[alias or name] = _defining(root, f'src/{package}/{imp.module[1:].replace(".", "/")}.mojo', name)
        elif source.module_scope(imp.scope) and imp.module in GRAPH.get(package, ()) and imp.module in GRAPH:
            upstream = exports(imp.module, root)
            for name, alias in imp.names:
                if name in upstream:
                    out[alias or name] = upstream[name]
    return out


def precompile_command(source, output, includes=(), flags=()):
    """The command that precompiles the package at `source` into `output`, finding its dependencies in `includes`."""
    return ['mojo', 'precompile', *flags, *[a for i in includes for a in ('-I', str(i))], str(source), '-o', str(output)]

