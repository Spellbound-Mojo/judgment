#!/usr/bin/env python3
"""Qualify the examples against an explicitly supplied, clean nightly checkout."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(argv, *, cwd=None, timeout=600):
    result = subprocess.run(
        [str(arg) for arg in argv], cwd=cwd, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout,
    )
    return result


def checked(argv, *, cwd=None):
    result = run(argv, cwd=cwd)
    if result.returncode:
        raise RuntimeError(f"Command failed: {' '.join(map(str, argv))}\n{result.stdout}")
    return result.stdout.strip()


def qualify_checkout(root):
    if not (root / "src/fp/__init__.mojo").is_file():
        raise RuntimeError(f"No fp source package found at {root / 'src/fp'}")
    checkout_root = Path(checked(["git", "rev-parse", "--show-toplevel"], cwd=root))
    if checkout_root.resolve() != root:
        raise RuntimeError("--fp-root must name the root of the fp_mojo checkout")
    tracked = checked(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)
    extra_source = checked(
        ["git", "ls-files", "--others", "--exclude-standard", "--", "src"], cwd=root,
    )
    ignored_source = checked(
        ["git", "ls-files", "--others", "--ignored", "--exclude-standard", "--", "src"],
        cwd=root,
    )
    if tracked or extra_source or ignored_source:
        raise RuntimeError("Dependency must have no tracked changes or untracked source files")
    revision = checked(["git", "rev-parse", "HEAD"], cwd=root)
    for ref in ("refs/remotes/origin/nightly", "refs/heads/nightly"):
        exists = run(["git", "rev-parse", "--verify", ref], cwd=root)
        if exists.returncode == 0:
            ancestor = run(["git", "merge-base", "--is-ancestor", revision, ref], cwd=root)
            if ancestor.returncode == 0:
                return revision, ref
    raise RuntimeError("HEAD is not in a locally available nightly history; no fetch was attempted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fp-root", type=Path, required=True)
    parser.add_argument("--mojo", default="mojo", help="Mojo executable in an activated environment")
    args = parser.parse_args()
    root = args.fp_root.resolve()
    revision, ref = qualify_checkout(root)
    examples = Path(__file__).resolve().parents[1] / "examples"
    print(checked([args.mojo, "--version"]), flush=True)
    print(f"fp_mojo: {revision} (in {ref})", flush=True)
    positives = sorted(examples.glob("*.mojo"))
    negatives = sorted((examples / "compile_fail").glob("*.mojo"))
    if not positives or not negatives:
        raise RuntimeError("Both positive and compiler rejection examples are required")

    with tempfile.TemporaryDirectory(prefix="mojo-fp-examples-") as directory:
        build = Path(directory)
        print("Precompiling the supplied fp source…", flush=True)
        checked([
            args.mojo, "precompile", "-I", root / "src",
            root / "src/fp", "-o", build / "fp.mojoc",
        ])
        include = ["-I", build, "-I", examples]
        for source in positives:
            print(f"RUN {source.name}", flush=True)
            checked([args.mojo, "run", "-O3", *include, source])
        for source in negatives:
            expected = re.search(r"^# error-regex: (.+)$", source.read_text(), re.MULTILINE)
            if expected is None:
                raise RuntimeError(f"Missing diagnostic expectation in {source}")
            print(f"REJECT {source.name}", flush=True)
            result = run([
                args.mojo, "build", "-O3", *include, source,
                "-o", build / source.stem,
            ])
            if result.returncode == 0:
                raise RuntimeError(f"Invalid program unexpectedly compiled: {source}")
            if result.returncode < 0 or not re.search(expected[1], result.stdout):
                raise RuntimeError(f"Wrong failure for {source.name}:\n{result.stdout}")
    print(f"PASS: {len(positives)} executable examples; {len(negatives)} expected rejections", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
