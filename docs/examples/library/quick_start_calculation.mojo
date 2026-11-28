"""Prove an equality by stating each intermediate expression and its reason."""

from judgment import Session


def main() raises:
    var s = Session()
    var proof = s.theorem("transitivity")
    var A = proof.type_var("A")
    var values = proof.vars("a b c", A)
    var a, b, c = values[0], values[1], values[2]
    var ab = proof.given("ab", a == b)
    var bc = proof.given("bc", b == c)
    proof.goal(a == c)

    var chain = proof.calc(a)
    chain.eq(b, using=ab, label="ab")
    chain.eq(c, using=bc, label="bc")
    print(chain.format())
    proof.exact(chain.finish())
    print(proof.finish())
