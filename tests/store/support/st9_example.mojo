"""ST9.10's example rows and byte comparison, shared by the ST9 codec and partition tests."""
from std.testing import assert_equal
from judgment_store._st9_rows import (
    _St9Rows, _NONE, _T_CONTEXT, _T_DECL, _T_DSET, _T_HSET, _T_PROOF, _T_REF, _T_SPINE, _T_THEORY, _T_TYPE,
)


def ops(values: List[Int]) -> List[UInt64]:
    """Row operands, -1 for `_NONE`."""
    var out = List[UInt64]()
    for v in values:
        out.append(_NONE if v < 0 else UInt64(v))
    return out^


def assert_same(a: Span[UInt8, _], b: Span[UInt8, _], what: String) raises:
    """Require equal bytes, naming the first difference."""
    assert_equal(len(a), len(b), String(what, ": length"))
    for i in range(len(a)):
        assert_equal(a[i], b[i], String(what, ": byte ", i))


def example_rows() -> _St9Rows:
    """ST9.10's eighteen rows."""
    var r = _St9Rows()
    r.add(_T_REF, ops([0, 0]))  # 0 core.Prop
    r.add(_T_REF, ops([1, 0]))  # 1 core.True
    r.add(_T_REF, ops([2, 0]))  # 2 core.eq
    r.add(_T_REF, ops([3, 0]))  # 3 core.propext
    r.add(_T_TYPE, ops([0, 0]))  # 4 Prop
    r.add(_T_SPINE, ops([1, 0]))  # 5 True
    r.add(_T_THEORY, ops([0]))  # 6 the root theory
    r.add(_T_CONTEXT, ops([-1, 0, 6]))  # 7 the empty frame
    r.add(_T_SPINE, ops([2, 3, 4, 5, 5]))  # 8 eq[Prop](True, True)
    r.add(_T_HSET, ops([0]))  # 9
    r.add(_T_DSET, ops([0, 0, 0, 0]))  # 10
    r.add(_T_PROOF + 0x00, ops([5, 8, 9, 10, 7, 6, 6]))  # 11 refl True
    r.add(_T_HSET, ops([1, 8]))  # 12
    r.add(_T_PROOF + 0x06, ops([8, 8, 12, 10, 7, 6, 6]))  # 13 assume
    r.add(_T_SPINE, ops([2, 3, 4, 8, 8]))  # 14
    r.add(_T_DSET, ops([1, 0, 0, 0, 3]))  # 15 {propext}
    r.add(_T_PROOF + 0x08, ops([13, 11, 14, 9, 15, 7, 6, 6]))  # 16 deductAntisym
    r.add(_T_DECL, ops([0]))  # 17
    return r^
