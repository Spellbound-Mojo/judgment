"""Refusals through the client match the facade's: `pixi run core-test` builds it against both and diffs the output.

Mixing two sessions' objects is not compared: the facade reports `WRONG_KERNEL`, and the core refuses the
foreign handle with `BAD_HANDLE` before the facade sees it (`test_handles.mojo`).
"""

from judgment import Session, arrow, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    try:
        _ = s.prop("P")
        print("redeclared P")
    except e:
        print("prop P again:", e)
    var proof = s.theorem("t", implies(P, Q))
    try:
        _ = proof.select("missing")
    except e:
        print("select missing:", e)
    var h = proof.intro("h")
    try:
        proof.exact(h)
    except e:
        print("exact with the premise:", e)
    try:
        _ = proof.left(h)
    except e:
        print("left of an atom:", e)
    try:
        _ = proof.finish()
    except e:
        print("finish with an open goal:", e)
    try:
        _ = s.theorem("t", P & Q)
        _ = s.theorem("t", P & Q)
    except e:
        print("second theorem t:", e)
    # Kernel kinds: a KERNEL refusal carries its cause's kind; a library kind carries none.
    var T = s.declare_type("T")
    var U = s.declare_type("U")
    try:
        _ = s.declare_type("T")
    except e:
        print("type T again:", e, "| kernel kind:", String(e.kernel_kind.value()) if e.kernel_kind else String("none"))
    var f = s.symbol("f", arrow(T, T))
    var u = s.symbol("u", U)
    try:
        _ = f(u)
    except e:
        print("ill-typed application:", e.kind, "| kernel kind:", String(e.kernel_kind.value()) if e.kernel_kind else String("none"))
    var K = s.type_constructor("K", 1)
    try:
        _ = K.apply([T, T])
    except e:
        print("constructor with too many arguments:", e, "| kernel kind:",
              String(e.kernel_kind.value()) if e.kernel_kind else String("none"))
