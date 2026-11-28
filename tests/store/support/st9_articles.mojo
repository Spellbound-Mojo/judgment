"""Small articles for the proof-DAG library tests.

`CORE_ONLY` proves x = x (x : A) and f = f (f : A -> A), declares
`id := \\x:A. x` and proves (\\x. x) = id from its definition, then proves
p = p (p : bool) and y = y (y : B), a renaming of the first: every
statement cites only the logic core and the definition, and has at most
one type variable.
"""

comptime CORE_ONLY = String(
    "6\nversion\n",
    # 0 A, 1 B, 2 bool
    "\"A\"\nvarType\n0\ndef\npop\n\"B\"\nvarType\n1\ndef\npop\n\"bool\"\ntypeOp\nnil\nopType\n2\ndef\npop\n",
    # 3 A -> bool, 4 A -> A -> bool
    "\"->\"\ntypeOp\n0\nref\n2\nref\nnil\ncons\ncons\nopType\n3\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n3\nref\nnil\ncons\ncons\nopType\n4\ndef\npop\n",
    # 5 x : A, 6 the term x; |- x = x
    "\"x\"\n0\nref\nvar\n5\ndef\npop\n5\nref\nvarTerm\n6\ndef\npop\n",
    "6\nref\nrefl\n\"=\"\nconst\n4\nref\nconstTerm\n6\nref\nappTerm\n6\nref\nappTerm\n7\ndef\npop\nnil\n7\nref\nthm\n",
    # 8 A -> A, 9 (A -> A) -> bool, 10 (A -> A) -> (A -> A) -> bool, 11 f : A -> A, 12 the term f; |- f = f
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n8\ndef\npop\n",
    "\"->\"\ntypeOp\n8\nref\n2\nref\nnil\ncons\ncons\nopType\n9\ndef\npop\n",
    "\"->\"\ntypeOp\n8\nref\n9\nref\nnil\ncons\ncons\nopType\n10\ndef\npop\n",
    "\"f\"\n8\nref\nvar\n11\ndef\npop\n11\nref\nvarTerm\n12\ndef\npop\n",
    "12\nref\nrefl\n\"=\"\nconst\n10\nref\nconstTerm\n12\nref\nappTerm\n12\nref\nappTerm\n13\ndef\npop\nnil\n13\nref\nthm\n",
    # id := \\x:A. x (24 the abstraction, 25 its theorem, 26 the constant); |- (\\x. x) = id by sym, citing the definition
    "\"id\"\n5\nref\n6\nref\nabsTerm\n24\ndef\ndefineConst\n25\ndef\npop\n26\ndef\npop\n",
    "25\nref\nsym\nnil\n\"=\"\nconst\n10\nref\nconstTerm\n24\nref\nappTerm\n26\nref\n8\nref\nconstTerm\nappTerm\nthm\n",
    # 14 bool -> bool, 15 bool -> bool -> bool, 16 p : bool; |- p = p, with no type variable
    "\"->\"\ntypeOp\n2\nref\n2\nref\nnil\ncons\ncons\nopType\n14\ndef\npop\n",
    "\"->\"\ntypeOp\n2\nref\n14\nref\nnil\ncons\ncons\nopType\n15\ndef\npop\n",
    "\"p\"\n2\nref\nvar\n16\ndef\npop\n16\nref\nvarTerm\n17\ndef\npop\n",
    "17\nref\nrefl\n\"=\"\nconst\n15\nref\nconstTerm\n17\nref\nappTerm\n17\nref\nappTerm\n18\ndef\npop\nnil\n18\nref\nthm\n",
    # 19 B -> bool, 20 B -> B -> bool, 21 y : B; |- y = y, a renaming of |- x = x
    "\"->\"\ntypeOp\n1\nref\n2\nref\nnil\ncons\ncons\nopType\n19\ndef\npop\n",
    "\"->\"\ntypeOp\n1\nref\n19\nref\nnil\ncons\ncons\nopType\n20\ndef\npop\n",
    "\"y\"\n1\nref\nvar\n21\ndef\npop\n21\nref\nvarTerm\n22\ndef\npop\n",
    "22\nref\nrefl\n\"=\"\nconst\n20\nref\nconstTerm\n22\nref\nappTerm\n22\nref\nappTerm\n23\ndef\npop\nnil\n23\nref\nthm\n",
)


comptime AXIOMS = String(
    "6\nversion\n",
    # 0 bool, 1 bool -> bool, 2 bool -> bool -> bool, 3 p : bool, 4 the term p, 5 p = p
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"p\"\n0\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
    # axiom |- p = p, then the same axiom again: one Axiom, one provenance record (axiom.0)
    "nil\n5\nref\naxiom\npop\nnil\n5\nref\naxiom\n",
    # |- p = p by the axiom, exported: it restates the axiom and is left out
    "nil\n5\nref\nthm\n",
)
"""Two `axiom` commands stating p = p (p : bool), no type variable: one `Axiom` with the old reader's provenance."""


comptime MULTI = String(
    "6\nversion\n",
    # 0 A, 1 B, 2 C, 3 bool
    "\"A\"\nvarType\n0\ndef\npop\n\"B\"\nvarType\n1\ndef\npop\n\"C\"\nvarType\n2\ndef\npop\n\"bool\"\ntypeOp\nnil\nopType\n3\ndef\npop\n",
    # |- f = f, f : A -> B (two type variables)
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n4\ndef\npop\n\"->\"\ntypeOp\n4\nref\n3\nref\nnil\ncons\ncons\nopType\n5\ndef\npop\n\"->\"\ntypeOp\n4\nref\n5\nref\nnil\ncons\ncons\nopType\n6\ndef\npop\n\"f\"\n4\nref\nvar\n7\ndef\npop\n7\nref\nvarTerm\n8\ndef\npop\n8\nref\nrefl\n\"=\"\nconst\n6\nref\nconstTerm\n8\nref\nappTerm\n8\nref\nappTerm\n9\ndef\npop\nnil\n9\nref\nthm\n",
    # |- g = g, g : B -> A, a renaming
    "\"->\"\ntypeOp\n1\nref\n0\nref\nnil\ncons\ncons\nopType\n10\ndef\npop\n\"->\"\ntypeOp\n10\nref\n3\nref\nnil\ncons\ncons\nopType\n11\ndef\npop\n\"->\"\ntypeOp\n10\nref\n11\nref\nnil\ncons\ncons\nopType\n12\ndef\npop\n\"g\"\n10\nref\nvar\n13\ndef\npop\n13\nref\nvarTerm\n14\ndef\npop\n14\nref\nrefl\n\"=\"\nconst\n12\nref\nconstTerm\n14\nref\nappTerm\n14\nref\nappTerm\n15\ndef\npop\nnil\n15\nref\nthm\n",
    # |- h = h, h : A -> B -> C (three type variables)
    "\"->\"\ntypeOp\n1\nref\n2\nref\nnil\ncons\ncons\nopType\n16\ndef\npop\n\"->\"\ntypeOp\n0\nref\n16\nref\nnil\ncons\ncons\nopType\n17\ndef\npop\n\"->\"\ntypeOp\n17\nref\n3\nref\nnil\ncons\ncons\nopType\n18\ndef\npop\n\"->\"\ntypeOp\n17\nref\n18\nref\nnil\ncons\ncons\nopType\n19\ndef\npop\n\"h\"\n17\nref\nvar\n20\ndef\npop\n20\nref\nvarTerm\n21\ndef\npop\n21\nref\nrefl\n\"=\"\nconst\n19\nref\nconstTerm\n21\nref\nappTerm\n21\nref\nappTerm\n22\ndef\npop\nnil\n22\nref\nthm\n",
    # |- k = k, k : C -> B -> A, a renaming
    "\"->\"\ntypeOp\n1\nref\n0\nref\nnil\ncons\ncons\nopType\n23\ndef\npop\n\"->\"\ntypeOp\n2\nref\n23\nref\nnil\ncons\ncons\nopType\n24\ndef\npop\n\"->\"\ntypeOp\n24\nref\n3\nref\nnil\ncons\ncons\nopType\n25\ndef\npop\n\"->\"\ntypeOp\n24\nref\n25\nref\nnil\ncons\ncons\nopType\n26\ndef\npop\n\"k\"\n24\nref\nvar\n27\ndef\npop\n27\nref\nvarTerm\n28\ndef\npop\n28\nref\nrefl\n\"=\"\nconst\n26\nref\nconstTerm\n28\nref\nappTerm\n28\nref\nappTerm\n29\ndef\npop\nnil\n29\nref\nthm\n",
)
"""Four theorems over the logic core with two and three type variables, each stated twice up to renaming."""
