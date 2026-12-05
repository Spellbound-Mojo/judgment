"""Repository package metadata, shared by build, import, and documentation gates.

Dependencies are direct imports from architecture/packages.md. Repository
packages expose only the names exported by their __init__.mojo; internal
modules remain accessible to their owning package. `apn_mojo` and `fp`
(fp_mojo) are external graph leaves. Pixi installs APN from modular-community;
activation compiles the FP revision pinned in dependencies.toml.
"""
import os
from pathlib import Path
from typing import NamedTuple

from mojo_source import import_source, resolve, scan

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


class ExportDefinition(NamedTuple):
    """A resolved declaration, or the reason an exported name cannot be inspected."""
    path: str
    name: str
    error: str | None = None


def _defining(root, path, name, seen=frozenset()):
    """The defining file and original name, following aliases without losing identity.

    Missing declarations and cycles retain an unresolved target. Inventory
    callers can still name the export; the API gate must reject that target.
    """
    file = root / path
    if not file.is_file() and (root / path[:-len('.mojo')] / '__init__.mojo').is_file():
        path = path[:-len('.mojo')] + '/__init__.mojo'
        file = root / path
    key = (path, name)
    if key in seen:
        return ExportDefinition(path, name, 'cyclic re-export')
    if not file.is_file():
        return ExportDefinition(path, name, 'missing source')
    source = scan(file.read_text())
    targets = set()
    if any(d.name == name and source.statements[d.statement].scope == 0 for d in source.declarations):
        targets.add(ExportDefinition(path, name))
    for imp in source.imports:
        if not source.module_scope(imp.scope):
            continue
        module = resolve(imp.module, file, root / 'src')
        if module is None or module.split('.')[0] not in GRAPH:
            continue
        for original, alias in imp.names:
            if (alias or original) == name:
                target = 'src/' + module.replace('.', '/') + '.mojo'
                targets.add(_defining(root, target, original, seen | {key}))
    if len(targets) == 1:
        return targets.pop()
    return ExportDefinition(path, name, 'ambiguous re-export' if targets else 'declaration not found')


def export_definitions(package, root=ROOT):
    """Public names mapped to defining declarations, including aliases and refusals."""
    out = {}
    entry = root / 'src' / package / '__init__.mojo'
    source = scan(entry.read_text())
    owner = package.split('/')[0]
    allowed = GRAPH.get(owner, frozenset()) | {owner}
    for imp in source.imports:
        if not source.module_scope(imp.scope):
            continue
        module = resolve(imp.module, entry, root / 'src')
        if module is None or module.split('.')[0] not in allowed or module.split('.')[0] not in GRAPH:
            continue
        for name, alias in imp.names:
            public = alias or name
            target = _defining(root, 'src/' + module.replace('.', '/') + '.mojo', name)
            if public in out and out[public] != target:
                target = ExportDefinition(f'src/{package}/__init__.mojo', public, 'ambiguous re-export')
            out[public] = target
    return out


def exports(package, root=ROOT):
    """Exported names and their defining source paths, read from the entry point."""
    return {name: target.path for name, target in export_definitions(package, root).items()}


def precompile_command(source, output, includes=(), flags=()):
    """The command that precompiles the package at `source` into `output`, finding its dependencies in `includes`."""
    return ['mojo', 'precompile', *flags, *[a for i in includes for a in ('-I', str(i))], str(source), '-o', str(output)]

