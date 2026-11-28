"""The natural numbers' row positions, names and charge, which the `_dag_*` modules read.

`NatName` is exported from the package.
"""
from termbank import Budget
from .errors import NatError, NatErrorKind


comptime _LEAST = 0
comptime _LEAST_ZERO = 1
comptime _LEAST_SUC = 2
comptime _LEAST_INDUCT = 3
comptime _LEAST_INDUCT_ON = 4
comptime _GRAPH = 5
comptime _GRAPH_ZERO = 6
comptime _GRAPH_SUC = 7
comptime _GRAPH_LEAST = 8
comptime _GRAPH_CASES = 9
comptime _GRAPH_UNIQUE = 10
comptime _RECURSOR = 11
comptime _RECURSOR_ZERO = 12
comptime _RECURSOR_SUC = 13
comptime _RECURSOR_UNIQUE = 14
comptime _REPS = 16
comptime _NAT = 18
comptime _ZERO = 19
comptime _SUC = 20
comptime _REP_LEAST = 21
comptime _REP_ZERO = 22
comptime _REP_SUC = 23
comptime _SUC_INJECT = 24
comptime _SUC_NE_ZERO = 25
comptime _LEAST_NAT = 26
comptime _INDUCT = 27
comptime _CASES = 28
comptime _REC = 29
comptime _REC_ZERO = 30
comptime _REC_SUC = 31
comptime _EMBED_LEAST = 33
comptime _ROWS = 36


@fieldwise_init
struct NatName(Equatable, ImplicitlyCopyable):
    """Name one natural-number declaration."""

    var row: Int
    """The row's zero-based position; row n of the page is at n - 1."""

    comptime LEAST = NatName(0)
    """The least closed predicate."""
    comptime LEAST_ZERO = NatName(1)
    """`∀z s. least z s z`."""
    comptime LEAST_SUC = NatName(2)
    """Closure under the successor."""
    comptime LEAST_INDUCT = NatName(3)
    """Induction on a least closed predicate."""
    comptime LEAST_INDUCT_ON = NatName(4)
    """Induction with the hypothesis `least z s y`."""
    comptime GRAPH = NatName(5)
    """The recursion graph."""
    comptime GRAPH_ZERO = NatName(6)
    """The graph contains `(z, a)`."""
    comptime GRAPH_SUC = NatName(7)
    """The graph's closure."""
    comptime GRAPH_LEAST = NatName(8)
    """The graph's domain lies in `least z s`."""
    comptime GRAPH_CASES = NatName(9)
    """Inversion of the graph."""
    comptime GRAPH_UNIQUE = NatName(10)
    """Existence and uniqueness of graph values."""
    comptime RECURSOR = NatName(11)
    """The recursor, by choice."""
    comptime RECURSOR_ZERO = NatName(12)
    """The recursor's zero equation."""
    comptime RECURSOR_SUC = NatName(13)
    """The recursor's successor equation."""
    comptime RECURSOR_UNIQUE = NatName(14)
    """Uniqueness of the recursor."""
    comptime IND_WITNESS = NatName(15)
    """The witness of the representatives' specification."""
    comptime REPS = NatName(16)
    """The specification of `nat.suc_rep` and `nat.zero_rep`."""
    comptime NAT_WITNESS = NatName(17)
    """The witness of the type definition."""
    comptime NAT = NatName(18)
    """The type definition of `nat.nat`."""
    comptime ZERO = NatName(19)
    """`nat.zero`."""
    comptime SUC = NatName(20)
    """`nat.suc`."""
    comptime REP_LEAST = NatName(21)
    """Representatives are least."""
    comptime REP_ZERO = NatName(22)
    """`rep zero = zero_rep`."""
    comptime REP_SUC = NatName(23)
    """`rep (suc n) = suc_rep (rep n)`."""
    comptime SUC_INJECT = NatName(24)
    """The successor is injective."""
    comptime SUC_NE_ZERO = NatName(25)
    """No successor is zero."""
    comptime LEAST_NAT = NatName(26)
    """Every natural number is least."""
    comptime INDUCT = NatName(27)
    """Induction on `nat.nat`."""
    comptime CASES = NatName(28)
    """Every number is zero or a successor."""
    comptime REC = NatName(29)
    """Primitive recursion on `nat.nat`."""
    comptime REC_ZERO = NatName(30)
    """`rec a f zero = a`."""
    comptime REC_SUC = NatName(31)
    """`rec a f (suc n) = f n (rec a f n)`."""
    comptime REC_UNIQUE = NatName(32)
    """Uniqueness of primitive recursion."""
    comptime EMBED_LEAST = NatName(33)
    """The embedding lands in `least z s`."""
    comptime EMBED_ONTO = NatName(34)
    """The embedding reaches `least z s`."""
    comptime EMBED_INJECT = NatName(35)
    """The embedding is injective."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two names.

        Args:
            other: The name to compare with.

        Returns:
            True when they name the same row.
        """
        return self.row == other.row


def _row_names() -> List[String]:
    return [
        "nat.least", "nat.least_zero", "nat.least_suc", "nat.least_induct", "nat.least_induct_on",
        "nat.graph", "nat.graph_zero", "nat.graph_suc", "nat.graph_least", "nat.graph_cases", "nat.graph_unique",
        "nat.recursor", "nat.recursor_zero", "nat.recursor_suc", "nat.recursor_unique",
        "nat.ind_witness", "", "nat.nat_witness", "nat.nat", "nat.zero", "nat.suc",
        "nat.rep_least", "nat.rep_zero", "nat.rep_suc", "nat.suc_inject", "nat.suc_ne_zero", "nat.least_nat",
        "nat.induct", "nat.cases", "nat.rec", "nat.rec_zero", "nat.rec_suc", "nat.rec_unique",
        "nat.embed_least", "nat.embed_onto", "nat.embed_inject",
    ]


def _arithmetic_names() -> List[String]:
    return [
        "nat.pred", "nat.pred.zero", "nat.pred.suc", "nat.add", "nat.add.zero", "nat.add.suc",
        "nat.mult", "nat.mult.zero", "nat.mult.suc", "nat.sub", "nat.sub.zero", "nat.sub.suc", "nat.le", "nat.lt",
        "nat.add_zero_left", "nat.add_suc_left", "nat.mult_zero_left", "nat.mult_suc_left",
        "nat.add_zero_right", "nat.add_suc_right", "nat.add_comm", "nat.add_assoc", "nat.add_cancel", "nat.add_eq_zero",
        "nat.mult_zero_right", "nat.mult_suc_right", "nat.mult_comm", "nat.mult_add", "nat.mult_assoc",
        "nat.sub_add", "nat.sub_self", "nat.zero_sub",
        "nat.le_refl", "nat.le_trans", "nat.le_antisym", "nat.le_total", "nat.zero_le",
        "nat.not_lt_zero", "nat.lt_suc", "nat.lt_irrefl", "nat.lt_iff",
    ]


def _spend(mut budget: Budget, amount: Int = 1) raises NatError:
    """Charge the caller's budget before doing work."""
    try:
        budget.charge(UInt64(amount))
    except error:
        raise NatError(NatErrorKind.LIMIT, error.message)
