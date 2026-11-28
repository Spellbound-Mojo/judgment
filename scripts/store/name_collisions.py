"""List the theorem names an article's sources give that need an override (ST9.9, Definitions L-3a and L-3b).

Every `source` of an extended article names a statement, under version 6,
by its long name: the session, `.` and the full name. This pre-pass reads
the article as a stack machine, collects each source's long name and
normalizes it, and prints the long names that need an entry in the
override table (`convert_dag --names`, judgment_mathlib's
`isabelle_names.tsv`):

    NO-NAME    <long name>                       no normalized name
    COLLISION  <name>  <long name>  <long name>  ...  two long names, one name

A collision is a candidate: convert_dag refuses it (CONFLICT) only when the
long names name different statements, which this pass does not decide.
With `--names TABLE` the table's overrides apply first, so the output is
what the table leaves unsettled; `--check` exits 1 when anything is
listed. The output depends only on the article's bytes, in the order of
the names. convert_dag stays authoritative: this pass mirrors Definition
L-3b to find every entry before a long conversion. Usage:

    python3 -I scripts/store/name_collisions.py [--names TABLE] [--check] ARTICLE ... > REPORT.tsv
"""

import re
import sys
from collections import defaultdict

# Stack effects (inputs, outputs) of every command of the extended format (ST6.5).
SIGNATURES = {
    "nil": (0, 1), "cons": (2, 1), "typeOp": (1, 1), "opType": (2, 1), "varType": (1, 1),
    "const": (1, 1), "constTerm": (2, 1), "var": (2, 1), "varTerm": (1, 1), "appTerm": (2, 1),
    "absTerm": (2, 1), "refl": (1, 1), "assume": (1, 1), "betaConv": (1, 1), "absThm": (2, 1),
    "appThm": (2, 1), "eqMp": (2, 1), "deductAntisym": (2, 1), "trans": (2, 1), "proveHyp": (2, 1),
    "subst": (2, 1), "sym": (1, 1), "axiom": (2, 1), "thm": (3, 0), "defineConst": (2, 2),
    "defineConstList": (2, 2), "defineTypeOp": (5, 5), "defineSortedTypeOp": (5, 5), "hdTl": (1, 2),
    "pragma": (1, 0), "version": (1, 0), "sortedVarType": (2, 1), "overloadedConst": (2, 1),
    "defineInstance": (3, 1), "defineClass": (4, 1), "instance": (4, 0), "classRelation": (3, 0),
    "ofClass": (2, 1), "definitionThm": (1, 1), "source": (1, 0), "declareTypeOp": (2, 1),
    "declareConst": (2, 1),
}
_NUMBER = re.compile(r"-?(0|[1-9][0-9]*)")


def _name(literal):
    # An article name literal's text: the quotes stripped, `\"` and `\\` unescaped.
    body, out, i = literal[1:-1], [], 0
    while i < len(body):
        if body[i] == "\\" and i + 1 < len(body):
            i += 1
        out.append(body[i])
        i += 1
    return "".join(out)


def normalized_component(c):
    """Definition L-3b for one component, or None when it has no normalized form."""
    m = re.fullmatch(r"(.*)\((\d+)\)", c)
    if m:
        c = m.group(1) + "_" + m.group(2)
    c = c.replace("'", "_prime").replace("-", "_")
    c = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", c)
    c = re.sub(r"(?<=[A-Z])(?=[A-Z][a-z])", "_", c)
    c = re.sub(r"_+", "_", c.lower())
    return c if re.fullmatch(r"[a-z][a-z0-9_]*", c) else None


def normalized_name(long_name):
    """Definition L-3b: the normalized name of a long name, or None."""
    parts = [normalized_component(c) for c in long_name.split(".")]
    if any(p is None for p in parts) or parts[0] == "judgment":
        return None
    return ".".join(parts)


def library_name(name):
    """Definition L-3a."""
    return re.fullmatch(r"[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)*", name) is not None and not name.startswith("judgment.") \
        and name != "judgment"


def overrides(path):
    """An override table: long name → library name, refusing what convert_dag refuses."""
    table = {}
    with open(path, encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            fields = line.split("\t")
            if len(fields) != 2 or not library_name(fields[1]) or fields[0] in table:
                sys.exit(f"{path}:{number}: not a long name, a tab and a library name, once")
            table[fields[0]] = fields[1]
    return table


def sources(stream):
    """Yield each source's five names, in article order."""
    stack, dictionary = [], {}
    for number, line in enumerate(stream, 1):
        token = line.rstrip("\n")
        if not token:
            continue
        if token.startswith('"'):
            stack.append(_name(token))
        elif _NUMBER.fullmatch(token):
            stack.append(int(token))
        elif token == "def":
            key = stack.pop()
            dictionary[key] = stack[-1]
        elif token in ("ref", "remove"):
            key = stack.pop()
            stack.append(dictionary.pop(key) if token == "remove" else dictionary[key])
        elif token == "pop":
            stack.pop()
        elif token == "nil":
            stack.append(())
        elif token == "cons":
            tail = stack.pop()
            stack.append((stack.pop(), tail))
        elif token == "source":
            names, cell = [], stack.pop()
            while cell != () and len(names) < 6:
                names.append(cell[0])
                cell = cell[1]
            if len(names) != 5 or not all(isinstance(n, str) for n in names):
                sys.exit(f"line {number}: a source that is not five names")
            yield names
        elif token in SIGNATURES:
            inputs, outputs = SIGNATURES[token]
            if inputs:
                del stack[-inputs:]
            stack.extend([None] * outputs)
        else:
            sys.exit(f"line {number}: unknown command {token}")


def report(paths, table):
    """The entries the articles need beyond `table`: (no-name long names, {name: long names})."""
    by_name, missing = defaultdict(set), set()
    for path in paths:
        stream = sys.stdin if path == "-" else open(path, encoding="utf-8")
        with stream:
            for names in sources(stream):
                long_name = names[2] + "." + names[4]
                name = table.get(long_name) or normalized_name(long_name)
                if name is None:
                    missing.add(long_name)
                else:
                    by_name[name].add(long_name)
    return sorted(missing), {n: sorted(ls) for n, ls in sorted(by_name.items()) if len(ls) > 1}


def main(argv):
    table, check, paths = {}, False, []
    args = iter(argv)
    for a in args:
        if a == "--names":
            table = overrides(next(args))
        elif a == "--check":
            check = True
        else:
            paths.append(a)
    if not paths:
        sys.exit(__doc__)
    missing, collisions = report(paths, table)
    for long_name in missing:
        print("NO-NAME\t" + long_name)
    for name, longs in collisions.items():
        print("\t".join(["COLLISION", name] + longs))
    print(f"name_collisions: {len(missing)} without a name, {len(collisions)} collisions", file=sys.stderr)
    return 1 if check and (missing or collisions) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
