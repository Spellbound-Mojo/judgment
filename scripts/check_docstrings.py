"""Check that every public declaration of the packages has a docstring.

The build (build.py) compiles each package with
`--diagnose-missing-doc-strings` and saves its diagnostics, except those
for members the compiler generates (the `__init__` of a `@fieldwise_init`
struct, and `__deinit__`, `__copyinit__`, and `__moveinit__`), which have
no source to document. This brings the build up to date, then reports the
saved diagnostics. Run it with `pixi run docstrings`; `pixi run test` runs
it as a gate.
"""
import argparse
import sys

from build import build
from packages import ROOT, build_packages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', default='build', help='The directory of the precompiled packages')
    parser.add_argument('--with-store', action='store_true', help='Include optional persistence support')
    parser.add_argument('--with-nat', action='store_true', help='Include the optional natural-number package')
    parser.add_argument('--with-search', action='store_true', help='Include the optional proof-search package')
    args = parser.parse_args()
    output = ROOT / args.build
    output = build(output, with_store=args.with_store, with_nat=args.with_nat, with_search=args.with_search)
    problems = []
    for package in build_packages(with_store=args.with_store, with_nat=args.with_nat, with_search=args.with_search):
        problems += (output / f'{package}.docstrings').read_text().splitlines()
    for p in problems:
        print(p)
    print(f'{len(problems)} missing or partial docstrings')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
