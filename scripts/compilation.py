"""Compile a package snapshot and its metadata inside an unpublished generation."""
from commands import run
from packages import precompile_command
from artifacts import complete_metadata


def compile_package(store, name, key, sources, *, includes=(), flags=(), force=False, diagnostics=None, commit=None):
    """Reuse or build one package; policy validation precedes metadata completion.

    The caller computes the content key and publishes the complete generation.
    A diagnostics policy receives the source snapshot and compiler output and
    returns docstring metadata, or raises to reject the build. Dependencies
    without that policy retain their existing compiler-exit-status policy.
    """
    if not force and store.reuse(name, key, required=('commit',) if commit is not None else ()):
        return False
    source = store.snapshot(name, sources)
    cmd = precompile_command(source, store.stage / f'{name}.mojoc', includes=includes, flags=flags)
    print(' '.join(cmd), flush=True)
    result = run(cmd)
    if result.returncode != 0:
        raise SystemExit(f'precompiling {name} failed:\n{result.output}')
    docs = diagnostics(source, result.output) if diagnostics is not None else ''
    complete_metadata(store.stage, name, key=key, docs=docs, commit=commit)
    return True
