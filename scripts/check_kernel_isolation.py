"""Fail when a checking module of the kernel reaches the writer of `termbank.dag` (spec KC1.1, item 2).

The checker only reads storage: it imports the read API of `termbank.dag`, the construction engine, literal
arithmetic and fp_mojo, and it writes only its own scratch (KC1.1, CG6). The checking modules are every module of
`judgment_core` named `checker*` and every module under `judgment_core/checker/`, except the construction engine
(KC1.8), which builds rows for producers and so writes storage: `construct.mojo`, `derived.mojo` (built on it),
`core_prefix.mojo` (which writes the core prefix) and the package's `__init__` re-exports.

A module reaches another through its imports. An imported name is followed to the module that defines it, through a
package's `__init__` re-exports, so a re-export of the construction engine does not make a checking module reach the
writer. The writer is `termbank/dag/writer.mojo` and the workspace that commits rows, `termbank/dag/workspace.mojo`.

Prints one import chain per checking module that reaches them and exits 1; prints the count and exits 0 otherwise.
"""
import os
import re
import sys

SRC = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src")
WRITERS = {"termbank/dag/writer.mojo", "termbank/dag/workspace.mojo"}
CONSTRUCTION = {"judgment_core/checker/construct.mojo", "judgment_core/checker/derived.mojo",
                "judgment_core/checker/core_prefix.mojo", "judgment_core/checker/__init__.mojo"}
_FROM = re.compile(r"^\s*from\s+([\w.]+)\s+import\s+(\([^)]*\)|[^\n]*)", re.M)
_IMPORT = re.compile(r"^\s*import\s+([\w.]+(?:\s*,\s*[\w.]+)*)", re.M)


def resolve(module, importer):
    """The source file of a dotted, possibly relative, module name imported by `importer`; None outside src."""
    if module.startswith("."):
        dots = len(module) - len(module.lstrip("."))
        base = os.path.dirname(importer)
        for _ in range(dots - 1):
            base = os.path.dirname(base)
        rest = module[dots:]
        parts = (base.split("/") if base else []) + (rest.split(".") if rest else [])
    else:
        parts = module.split(".")
    path = "/".join(parts)
    for candidate in (path + ".mojo", path + "/__init__.mojo"):
        if os.path.exists(os.path.join(SRC, candidate)):
            return candidate
    return None


def _names(clause):
    """The (name, alias) pairs of an import clause."""
    clause = re.sub(r"#[^\n]*", "", clause)
    pairs = []
    for item in re.split(r"[,()\n]", clause):
        if item.strip():
            parts = [p.strip() for p in item.split(" as ")]
            pairs.append((parts[0], parts[-1]))
    return pairs


def _text(path):
    with open(os.path.join(SRC, path), encoding="utf-8") as f:
        return f.read()


def define(module, name, depth=0):
    """The module defining `name` as imported from `module`: an `__init__` re-export is followed to its source."""
    if not module.endswith("__init__.mojo") or depth > 8:
        return module
    for m in _FROM.finditer(_text(module)):
        for original, exported in _names(m.group(2)):
            if exported != name:
                continue
            target = resolve(m.group(1), module)
            if target:
                sub = resolve(m.group(1) + "." + original, module)
                return sub if sub else define(target, original, depth + 1)
    return module


_IMPORTS = {}


def imports(path):
    """The modules `path` depends on: each imported submodule, or each imported name's defining module."""
    if path in _IMPORTS:
        return _IMPORTS[path]
    out = set()
    text = _text(path)
    for m in _FROM.finditer(text):
        module = m.group(1)
        target = resolve(module, path)
        for original, _ in _names(m.group(2)):
            sub = resolve(module + ("" if module.endswith(".") else ".") + original, path)
            if sub:
                out.add(sub)
            elif target:
                out.add(define(target, original))
    for m in _IMPORT.finditer(text):
        for module in m.group(1).split(","):
            target = resolve(module.strip(), path)
            if target:
                out.add(target)
    _IMPORTS[path] = sorted(out)
    return _IMPORTS[path]


def checking_modules():
    """The kernel's checking modules: `judgment_core/checker*.mojo` and `judgment_core/checker/**`, less the
    construction engine (`CONSTRUCTION`)."""
    found = []
    for directory, _, files in os.walk(os.path.join(SRC, "judgment_core")):
        for name in files:
            rel = os.path.relpath(os.path.join(directory, name), SRC)
            if not name.endswith(".mojo") or rel in CONSTRUCTION:
                continue
            if rel.startswith("judgment_core/checker/") or (os.path.dirname(rel) == "judgment_core"
                                                           and name.startswith("checker")):
                found.append(rel)
    return sorted(found)


def chain(path):
    """One import chain from `path` to a writer module, or None."""
    todo = [(path, [path])]
    seen = set()
    while todo:
        f, trail = todo.pop()
        if f in WRITERS:
            return trail
        if f in seen:
            continue
        seen.add(f)
        todo.extend((g, trail + [g]) for g in imports(f) if g not in seen)
    return None


def main():
    modules = checking_modules()
    bad = 0
    for m in modules:
        trail = chain(m)
        if trail:
            bad += 1
            print(f"{m} reaches the writer: " + " -> ".join(trail))
    print(f"{len(modules)} checking modules: "
          + (f"{bad} reach the writer of termbank.dag" if bad else "none reaches the writer of termbank.dag"))
    if bad:
        sys.exit(1)


if __name__ == "__main__":
    main()
