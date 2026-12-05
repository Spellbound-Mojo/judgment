"""Precompile source snapshots and publish one complete immutable build generation.

Compiler diagnostics, package files, and keys move into place together.
Compiling clients pin the returned directory. APN, FP Mojo and the
polynomial packages resolve from the activated environment. FP Mojo's source
revision is installed by scripts/source_dependencies.py during Pixi activation.
"""
import argparse
import hashlib
from pathlib import Path
import re

from packages import EXTERNAL, ROOT, build_packages, dependency_closure
from compilation import compile_package
from artifacts import GenerationStore, package_key, source_files, toolchain_identity

FLAGS = ('--diagnose-missing-doc-strings',)
GENERATED = {'__init__', '__deinit__', '__copyinit__', '__moveinit__'}
"""Members the compiler generates; they have no source to document."""
_DIAGNOSTIC = re.compile(r"^(?P<path>[^:\s]+\.mojo):(?P<line>\d+):\d+: (?:warning|error): (?P<message>.*)$")
_SYMBOL = re.compile(r"public symbol '([^']+)'")


def classify(output):
    """Split a precompile's output into its docstring diagnostics, for source the authors wrote, and its other problems."""
    docs, problems = [], []
    for line in output.splitlines():
        m = _DIAGNOSTIC.match(line)
        if m and 'doc string' in m['message']:
            symbol = _SYMBOL.search(m['message'])
            path = ROOT / m['path']
            source = path.read_text().splitlines()[int(m['line']) - 1] if path.is_file() else ''
            if symbol and symbol[1] in GENERATED and not re.match(r'\s*def\s', source):
                continue
            docs.append(f"{m['path']}:{m['line']}: {m['message']}")
        elif ': warning: ' in line or ': error: ' in line:
            problems.append(line)
    return docs, problems


def without_docstring_diagnostics(output):
    """A precompile's output without its docstring diagnostics, each with the source lines it quotes."""
    kept, skipping = [], False
    for line in output.splitlines():
        m = _DIAGNOSTIC.match(line)
        if m or line.startswith('Imported from '):
            skipping = bool(m) and 'doc string' in m['message']
        if not skipping:
            kept.append(line)
    return '\n'.join(kept)


def package_diagnostics(source, output):
    """Reject unexpected warnings and retain docstrings with repository paths."""
    docs, problems = classify(output)
    if problems:
        print(without_docstring_diagnostics(output), flush=True)
        raise SystemExit(f'precompiling {source.name} warned')
    return ''.join(d.replace(str(source), f'src/{source.name}') + '\n' for d in docs)


def build(output, force=False, with_store=False, with_nat=False, with_search=False):
    """Build a coherent generation; a failure leaves the previous one available."""
    toolchain = toolchain_identity()
    with GenerationStore(output) as store:
        selected = build_packages(with_store=with_store, with_nat=with_nat, with_search=with_search)
        snapshots = {p: source_files(ROOT / 'src' / p) for p in selected}
        for package, sources in snapshots.items():
            # Hash only actual transitive prerequisites, by logical name; the
            # toolchain identity covers the environment's external packages.
            required = sorted(dependency_closure([package]) - {package} - EXTERNAL)
            dependencies = [(name + '.mojoc', hashlib.sha256((store.stage / f'{name}.mojoc').read_bytes()).hexdigest()) for name in required]
            key = package_key(toolchain, FLAGS, sources, dependencies)
            if not compile_package(store, package, key, sources, includes=[store.stage], flags=FLAGS,
                                   force=force, diagnostics=package_diagnostics):
                print(f'{package}: up to date', flush=True)
        if list(snapshots) != build_packages(with_store=with_store, with_nat=with_nat, with_search=with_search) or any(source_files(ROOT / 'src' / p) != sources for p, sources in snapshots.items()):
            raise SystemExit('Sources changed during compilation; rerun the build before publication')
        return store.publish()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', default='build', help='Directory for the .mojoc files')
    parser.add_argument('--force', action='store_true', help='Compile every package, even an unchanged one')
    parser.add_argument('--with-store', action='store_true', help='Also build optional persistence and import support')
    parser.add_argument('--with-nat', action='store_true', help='Also build the optional natural-number theory package')
    parser.add_argument('--with-search', action='store_true', help='Also build the optional concurrent proof-search package')
    args = parser.parse_args()
    build(ROOT / args.output, args.force, args.with_store, args.with_nat, args.with_search)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
