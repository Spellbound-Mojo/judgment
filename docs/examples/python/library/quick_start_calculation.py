"""Prove an equality by stating each intermediate expression and its reason."""

from judgment import Session


def main():
    s = Session()
    proof = s.theorem("transitivity")
    A = proof.type_var("A")
    values = proof.vars("a b c", A)
    a, b, c = values[0], values[1], values[2]
    ab = proof.given("ab", a == b)
    bc = proof.given("bc", b == c)
    proof.goal(a == c)

    chain = proof.calc(a)
    chain.eq(b, using=ab, label="ab")
    chain.eq(c, using=bc, label="bc")
    print(chain.format())
    proof.exact(chain.finish())
    print(proof.finish())


if __name__ == "__main__":
    main()
