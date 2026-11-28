"""Prove a readable chain and discharge a step after writing the calculation."""

from judgment import Session


def main() raises:
    var s = Session()
    var A = s.declare_type("A")
    var proof = s.theorem("equality_chain")
    var values = proof.vars("a b c", A)
    var a, b, c = values[0], values[1], values[2]
    var ab = proof.given("ab", a == b)
    var bc = proof.given("bc", b == c)
    proof.goal(a == c)

    var chain = proof.calc(a)
    chain.eq(b, using=ab, label="ab")
    var last = chain.step("last_step", to=c)
    last.sorry()
    print(chain.format())
    var outstanding = chain.obligations()
    last = chain.select(outstanding[0])
    last.resume()
    last.exact(bc)
    print(chain.format())
    proof.exact(chain.finish())
    print(proof.finish())
