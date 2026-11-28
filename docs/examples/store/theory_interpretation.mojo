"""Transport types, terms, and checked proofs between theories over a common base snapshot."""
from judgment import Session, arrow, forall, lambda_
from judgment_shell import LibErrorKind
from judgment_store import TypeImage, prepare_interpretation, reuse, transport_term, transport_type
from std.testing import assert_equal, assert_true
from termbank import Budget


def main() raises:
    var budget = Budget(20_000_000)

    # Seal an explicit common base snapshot shared by the abstract and concrete theories.
    var base_session = Session()
    var base = base_session.seal()

    # 1. Abstract source theory: a carrier C, an operator op : C -> C, an involution axiom,
    #    and a derived theorem proving op(op(op(op(x)))) = x.
    var source = Session.open(base)
    var Carrier = source.type_constructor("Carrier", 0)
    var C = Carrier()
    var op = source.symbol("op", arrow(C, C))
    var sx = source.bound_var("x", C)
    var invol = source.axiom("invol", forall(sx, op(op(sx)) == sx))

    var quad_proof = source.theorem("quad", forall(sx, op(op(op(op(sx)))) == sx))
    var x_var = quad_proof.intro_var("x")
    var chain = quad_proof.calc(op(op(op(op(x_var)))))
    chain.eq(op(op(x_var)), invol, "outer_invol")
    chain.eq(x_var, invol, "inner_invol")
    quad_proof.exact(chain.finish())
    var quad = quad_proof.finish()
    assert_equal(len(quad.axioms()), 1)

    # 2. Concrete target theory: a type Concrete where op is interpreted as the identity function.
    var target = Session.open(base)
    var Concrete = target.declare_type("Concrete")
    var ty = target.bound_var("y", Concrete)
    var id_fn = lambda_(ty, ty)
    var target_invol_proof = target.theorem("id_invol", forall(ty, id_fn(id_fn(ty)) == ty))
    _ = target_invol_proof.intro_var("y")
    target_invol_proof.rfl()
    var target_invol = target_invol_proof.finish()
    assert_equal(len(target_invol.axioms()), 0)

    # 3. Transport syntax (types and terms) and reuse a prepared interpretation across operands.
    var type_map: List[TypeImage] = [TypeImage(Carrier, [], Concrete)]
    var translated_ty = transport_type(source, target, base, C, type_map, budget)
    assert_true(translated_ty.same_as(Concrete))
    var translated_stmt = transport_term(source, target, base, quad.statement(), [(op, id_fn)], budget, type_images=type_map)

    var stx = source.transaction()
    var ttx = target.transaction()
    var prepared = prepare_interpretation(source, target, base, [(op, id_fn)], budget, type_images=type_map)
    var prepared_ty = prepared.type_(source, target, base, C, budget)
    var prepared_stmt = prepared.term(source, target, base, quad.statement(), budget)
    stx.discard()
    var retained = ttx.commit(types=[prepared_ty], exprs=[prepared_stmt])
    assert_true(retained.types()[0].same_as(Concrete))
    assert_true(retained.expressions()[0].same_as(translated_stmt))
    print("Transported type:", translated_ty.format(), "| prepared syntax matches:", retained.expressions()[0].same_as(translated_stmt))

    # 4. Replay the source derivation in the target session, discharging the source axiom completely.
    var transported = reuse(
        source, target, base, quad, "concrete.quad_id",
        [(op, id_fn)], [(invol, target_invol)], budget, type_images=type_map,
    )
    assert_true(transported.statement().same_as(translated_stmt))
    assert_equal(len(transported.axioms()), 0)
    assert_equal(len(transported.admissions()), 0)
    print("Source axioms:", len(quad.axioms()), "| transported target axioms:", len(transported.axioms()))

    # 5. Omitting a required source axiom obligation is refused atomically.
    var refused = False
    try:
        _ = reuse(source, target, base, quad, "concrete.missing_obligation", [(op, id_fn)], [], budget, type_images=type_map)
    except e:
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
        refused = True
    assert_true(refused)
    print("Incomplete obligation refused:", refused)
