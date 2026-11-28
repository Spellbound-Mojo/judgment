"""Write a hoist list: where an article completes the proof of each class relation it declares late.

The Isabelle article exports a class relation `c ≤ d` as a block

    <k> ref nil <S> remove thm     S = of_class_c(TYPE[α]) ⟹ of_class_d(TYPE[α]), its proof dictionary key k
    <five names> source  nil <S> axiom ...  "c" "d" <theorem> classRelation

long after the proof stored at key `k` was completed, with instances that
need the edge in between. For each such block this pre-pass writes the line
of `k`'s last `def` before the `thm`, `k`, and the two class names, one
tab-separated line per relation, sorted by line. `convert_dag --hoist FILE`
declares the relation at that `def` (`_Producer.hoist`), which checks the
statement itself; a block of any other shape is left out and counted.

The output depends only on the article's bytes. Usage:

    python3 -I scripts/store/hoist_relations.py ARTICLE|- > HOIST.tsv
"""

import sys
from collections import deque


def _name(literal: str) -> str | None:
    # An article name literal's bytes, as the producer reads them: the quotes stripped, `\\"` and `\\\\` unescaped.
    body = literal[1:-1]
    out = []
    i = 0
    while i < len(body):
        ch = body[i]
        if ch == "\\":
            if i + 1 >= len(body) or body[i + 1] not in ('"', "\\"):
                return None
            out.append(body[i + 1])
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan(lines) -> tuple[list[tuple[int, int, str, str]], int]:
    """The hoist list entries of an article's lines, and the count of classRelation blocks of another shape."""
    last_def: dict[int, int] = {}
    recent = deque(maxlen=6)  # (kind, text) of the last tokens: "n" number, "c" command, "s" name literal
    names = deque(maxlen=2)
    pending = None
    seen_source = seen_axiom = False
    entries = []
    other = 0
    for n, raw in enumerate(lines, 1):
        line = raw.rstrip("\n")
        if line.startswith('"'):
            names.append(line)
            recent.append(("s", line))
            continue
        tokens = list(recent)
        if line == "def" and tokens and tokens[-1][0] == "n":
            last_def[int(tokens[-1][1])] = n
        if line == "thm":
            # <k> ref nil <statement key> remove thm
            if (len(tokens) >= 5 and tokens[-1] == ("c", "remove") and tokens[-3] == ("c", "nil")
                    and tokens[-4] == ("c", "ref") and tokens[-5][0] == "n"):
                key = int(tokens[-5][1])
                pending = (key, last_def.get(key))
            else:
                pending = None
            seen_source = seen_axiom = False
        elif line == "source":
            seen_source = True
        elif line == "axiom":
            seen_axiom = True
        elif line == "classRelation":
            sub = _name(names[0]) if len(names) == 2 else None
            sup = _name(names[1]) if len(names) == 2 else None
            if pending and pending[1] is not None and seen_source and seen_axiom and sub and sup:
                entries.append((pending[1], pending[0], sub, sup))
            else:
                other += 1
            pending = None
        recent.append(("n", line) if line.lstrip("-").isdigit() else ("c", line))
    entries.sort()
    return entries, other


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    path = sys.argv[1]
    source = sys.stdin if path == "-" else open(path, encoding="utf-8")
    with source:
        entries, other = scan(source)
    for line, key, sub, sup in entries:
        sys.stdout.write(f"{line}\t{key}\t{sub}\t{sup}\n")
    print(f"hoist_relations: {len(entries)} relations, {other} classRelation blocks of another shape", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
