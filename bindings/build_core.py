"""Build the prebuilt core `libjudgment` and prepare the Mojo client.

The core is the facade compiled once at -O3 as a shared library
(`docs/content/spec/prebuilt-core.md`), in two variants: `libjudgment` (the
facade and Scalar) and `libjudgment_store` (the same and the Store's
library publication and OpenTheory APIs). The generated shims are split into parts
(`bindings/core/jd_shims_*.mojo`, and `jd_store_shims_*.mojo` for the Store):
one compiler for the whole core exceeded the machine's 15 GB, while a part
stays under about 5 GB. Each part compiles to an object, cached by its
content and inputs, and a variant's base module (`libjudgment.mojo`,
`libjudgment_store.mojo`) links its parts into one library; the Store variant
reuses the default parts' objects. The registry, the data arena and the
object tables are named runtime globals, so every part shares them.

The build identity (toolchain, package version, ABI, the generator hash of
`bindings/abi.json`, and a hash of the generated sources) is compiled into the library and written into the client's
`_build_info.mojo`; the client refuses a core whose identity differs.

    python bindings/build_core.py                      # build or reuse the default core
    python bindings/build_core.py --variant store      # the Store variant (needs `pixi run build-store`)
    python bindings/build_core.py --jobs 1             # one compiler at a time (about 5 GB peak)
    python bindings/build_core.py --run PROGRAM.mojo   # also build and run a program against the client

Relocation: the library's RUNPATH lists the pixi environment, then
`$ORIGIN`; a distribution places the Mojo runtime libraries
(`libKGENCompilerRTShared.so` and its companions) beside `libjudgment.so`
and drops the pixi entry.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
from packages import build_packages  # noqa: E402

CORE_DIR = ROOT / 'bindings' / 'core'
CORE = CORE_DIR / 'libjudgment.mojo'
STORE_CORE = CORE_DIR / 'libjudgment_store.mojo'
CLIENT = ROOT / 'bindings' / 'mojo_client'
OUT = ROOT / '.cache' / 'prebuilt-core'
LIB_DIR = OUT / 'lib'
OBJ_DIR = OUT / 'obj'
ABI_VERSION = tomllib.loads((ROOT / 'bindings' / 'generator' / 'manifest.toml').read_text())['abi']['version']
PACKAGES = tuple(build_packages(ROOT))
"""The default variant: the facade without the Store."""
STORE_PACKAGES = tuple(build_packages(ROOT, with_store=True))
VARIANTS = {'default': (CORE, 'libjudgment'), 'store': (STORE_CORE, 'libjudgment_store')}
SHLIB_EXT = '.dylib' if sys.platform == 'darwin' else '.so'


def mojo_version():
    return subprocess.run(['mojo', '--version'], check=True, capture_output=True, text=True).stdout.strip()


def parts(variant):
    found = sorted(CORE_DIR.glob('jd_shims_*.mojo'))
    return found + sorted(CORE_DIR.glob('jd_store_shims_*.mojo')) if variant == 'store' else found


def sources(variant='default'):
    common = [CORE_DIR / 'jd_runtime.mojo', CORE_DIR / 'jd_values.mojo', CORE_DIR / 'jd_core_types.mojo']
    if variant == 'store':
        return [STORE_CORE, *common, CORE_DIR / 'jd_store_types.mojo', *parts('store')]
    return [CORE, *common, *parts('default')]


def build_info():
    """The identity the core reports from `jd_build_info` and the client expects; the same for both variants."""
    version = tomllib.loads((ROOT / 'pixi.toml').read_text())['workspace']['version']
    files = sorted(set(sources('default') + sources('store'))) + [CLIENT / 'judgment' / '_runtime.mojo', CLIENT / 'judgment' / '_abi.mojo']
    shims = hashlib.sha256(b''.join(p.read_bytes() for p in files)).hexdigest()[:16]
    generator = json.loads((ROOT / 'bindings' / 'abi.json').read_text())['generator_hash']
    return f'{mojo_version()}; judgment {version}; abi {ABI_VERSION}; generator {generator}; shims {shims}'


def packages_key(packages=PACKAGES):
    stamps = []
    for name in packages:
        stamp = ROOT / 'build' / f'{name}.stamp'
        if not stamp.is_file():
            raise SystemExit(f'missing {stamp}; run `pixi run {"build-store" if name == "judgment_store" else "build"}` first')
        stamps.append(stamp.read_text().strip())
    return hashlib.sha256('\n'.join(stamps).encode()).hexdigest()


def link_flags(variant='default'):
    name = VARIANTS[variant][1][3:]
    return ['-Xlinker', f'-L{LIB_DIR}', '-Xlinker', f'-l{name}', '-Xlinker', '-rpath', '-Xlinker', str(LIB_DIR)]


def run_measured(command):
    """Run a compiler; returns (seconds, peak RSS in GiB, output)."""
    start = time.time()
    p = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    output = p.stdout.read()
    _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    seconds = time.time() - start
    if p.returncode != 0:
        errors = [l for l in output.splitlines() if 'error' in l and 'warning' not in l]
        raise SystemExit(f'failed ({p.returncode}): {" ".join(command)}\n' + '\n'.join(errors[:40]))
    rss_gib = usage.ru_maxrss / (1024 ** 3) if sys.platform == 'darwin' else usage.ru_maxrss / (1024 ** 2)
    return seconds, rss_gib, output


def _keys(info, variant='default'):
    """(the default parts' common key, the Store parts' common key, the library's key)."""
    # A part's object depends on the toolchain, the packages and the generated sources, not on the identity text.
    common = hashlib.sha256(f'{mojo_version()}\n{packages_key()}\n'.encode() + b''.join(
        (CORE_DIR / n).read_bytes() for n in ('jd_runtime.mojo', 'jd_values.mojo', 'jd_core_types.mojo'))).hexdigest()
    store = None
    if variant == 'store':
        store = hashlib.sha256(f'{common}\n{packages_key(STORE_PACKAGES)}\n'.encode()
                               + (CORE_DIR / 'jd_store_types.mojo').read_bytes()).hexdigest()
    key = hashlib.sha256(f'{info}\n{common}\n{store}'.encode() + b''.join(p.read_bytes() for p in sources(variant))).hexdigest()
    return common, store, key


def core_status(variant='default'):
    """'missing', 'stale' or 'current': whether the built library matches the sources, packages and toolchain."""
    name = VARIANTS[variant][1]
    library, stamp = LIB_DIR / f'{name}{SHLIB_EXT}', LIB_DIR / f'{name}.stamp'
    if not library.is_file() or not stamp.is_file():
        return 'missing'
    try:
        key = _keys(build_info(), variant)[2]
    except SystemExit:
        return 'stale'  # the packages are not built
    return 'current' if stamp.read_text().strip() == key else 'stale'


def build_core(info, jobs, variant='default'):
    """Build a variant's shared library unless an identical one exists."""
    LIB_DIR.mkdir(parents=True, exist_ok=True)
    OBJ_DIR.mkdir(parents=True, exist_ok=True)
    base, name = VARIANTS[variant]
    library, stamp = LIB_DIR / f'{name}{SHLIB_EXT}', LIB_DIR / f'{name}.stamp'
    common, store, key = _keys(info, variant)
    if library.is_file() and stamp.is_file() and stamp.read_text().strip() == key:
        if not (LIB_DIR / f'{name}.packages.json').is_file():
            record_packages(variant)
        print(f'core up to date: {library}')
        return
    includes = ['-I', str(ROOT / 'build'), '-I', str(CORE_DIR)]
    mine = parts(variant)
    wanted = {}
    for part in mine:
        k = hashlib.sha256((store if part.stem.startswith('jd_store_') else common).encode() + part.read_bytes()).hexdigest()[:20]
        wanted[part] = OBJ_DIR / f'{part.stem}.{k}.o'
    # Keep the other variant's objects; drop objects of parts that no longer exist, and stale objects of mine.
    stems = {p.stem for p in parts('store')}
    for old in OBJ_DIR.glob('*.o'):
        stem = old.name.split('.')[0]
        if stem not in stems or (any(p.stem == stem for p in mine) and old not in wanted.values()):
            old.unlink()
    todo = [p for p in mine if not wanted[p].is_file()]
    total = time.time()
    peak = [0.0]

    def compile_part(part):
        target = wanted[part]
        partial = target.with_suffix('.partial')
        seconds, rss, _ = run_measured(['mojo', 'build', '-O3', '--emit', 'object', *includes, str(part), '-o',
                                        str(partial)])
        partial.rename(target)
        peak[0] = max(peak[0], rss)
        print(f'  {part.name}: {seconds:.0f} s, {rss:.2f} GiB peak', flush=True)

    print(f'{name}: compiling {len(todo)} of {len(mine)} parts with {jobs} job(s)', flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(compile_part, todo))
    stamp.unlink(missing_ok=True)
    objects = [a for p in mine for a in ('-Xlinker', str(wanted[p]))]
    if sys.platform == 'darwin':
        rpath_flags = ['-Xlinker', '-rpath', '-Xlinker', '@loader_path',
                       '-Xlinker', '-install_name', '-Xlinker', f'@rpath/{name}{SHLIB_EXT}']
    else:
        rpath_flags = ['-Xlinker', '-rpath', '-Xlinker', '$ORIGIN']
    seconds, rss, _ = run_measured(['mojo', 'build', '-O3', '--emit', 'shared-lib', *includes,
                                    '-D', f'JD_BUILD_INFO={info}', str(base), '-o', str(library),
                                    *rpath_flags, *objects])
    peak[0] = max(peak[0], rss)
    print(f'  link: {seconds:.0f} s, {rss:.2f} GiB peak')
    print(f'core built in {time.time() - total:.0f} s; peak compiler RSS {peak[0]:.2f} GiB; '
          f'{library.stat().st_size / 1e6:.1f} MB: {library}')
    record_packages(variant)
    stamp.write_text(key + '\n')


def record_packages(variant):
    """Record the packages' build stamps beside the library: the Python client takes the Store variant only while
    the packages are the ones it was built from."""
    names = STORE_PACKAGES if variant == 'store' else PACKAGES
    stamps = {n: (ROOT / 'build' / f'{n}.stamp').read_text().strip() for n in names}
    (LIB_DIR / f'{VARIANTS[variant][1]}.packages.json').write_text(json.dumps(stamps, indent=1) + '\n')


def write_client_info(info):
    target = CLIENT / 'judgment' / '_build_info.mojo'
    text = ('"""Generated by bindings/build_core.py: the core identity this client accepts."""\n\n'
            f'comptime BUILD_INFO = {json.dumps(info)}\n'
            '"""The toolchain, package version, ABI and shim hash of the matching `libjudgment`."""\n')
    if not target.is_file() or target.read_text() != text:
        target.write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--run', metavar='PROGRAM', help='build PROGRAM against the client and run it')
    parser.add_argument('--jobs', type=int, default=2, help='parts compiled at once (default 2, about 9 GB peak)')
    parser.add_argument('--variant', choices=('default', 'store', 'all'), default='default',
                        help='the core variant: default (libjudgment), store (libjudgment_store) or all')
    parser.add_argument('-o', '--output', help='with --run: where to put the program (default .cache/prebuilt-core/)')
    parser.add_argument('--include', action='append', default=[], help='with --run: another import directory')
    args, rest = parser.parse_known_args()
    info = build_info()
    write_client_info(info)
    variants = ['default', 'store'] if args.variant == 'all' else [args.variant]
    for v in variants:
        build_core(info, args.jobs, v)
    run_variant = variants[-1]
    print('link a client program with: -I', CLIENT, ' '.join(link_flags(run_variant)))
    if args.run:
        program = Path(args.run).resolve()
        binary = Path(args.output).resolve() if args.output else OUT / program.stem
        includes = [x for d in args.include for x in ('-I', str(Path(d).resolve()))]
        r = subprocess.run(['mojo', 'build', '-O3', '-I', str(CLIENT), *includes, str(program), '-o', str(binary),
                            *link_flags(run_variant)])
        if r.returncode != 0:
            sys.exit(r.returncode)
        sys.exit(subprocess.run([str(binary), *rest]).returncode)


if __name__ == '__main__':
    main()
