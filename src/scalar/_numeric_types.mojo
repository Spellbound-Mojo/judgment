"""Public data for numeric evidence, independent of kernel proof objects."""
from apn_mojo import Rational
from apn_mojo.complex_ball import ComplexBall


struct ExactValue(Copyable):
    """The exact point a+bi+(c+di)pi plus real multiples of principal roots."""
    var re: Rational
    """Rational real part."""
    var im: Rational
    """Rational imaginary part."""
    var pi_re: Rational
    """Coefficient of pi in the real part."""
    var pi_im: Rational
    """Coefficient of pi in the imaginary part."""
    var roots: List[Tuple[Rational, Rational]]
    """Pairs (coefficient, radicand); negative radicands contribute to the imaginary part."""

    def __init__(out self, re: Rational = Rational(0), im: Rational = Rational(0), pi_re: Rational = Rational(0), pi_im: Rational = Rational(0), var roots: List[Tuple[Rational, Rational]] = []):
        """Record exact coordinates.

        Args:
            re: Rational real part.
            im: Rational imaginary part.
            pi_re: Real coefficient of pi.
            pi_im: Imaginary coefficient of pi.
            roots: Rational multiples of principal square roots.
        """
        self.re = re
        self.im = im
        self.pi_re = pi_re
        self.pi_im = pi_im
        self.roots = roots^


@fieldwise_init
struct InfiniteClass(Copyable):
    """A nonfinite scalar value; directed values enclose a unit direction."""
    var kind: UInt8
    """DIRECTED, COMPLEX_INFINITY, or INDETERMINATE."""
    var direction: Optional[ComplexBall]
    """Present exactly for DIRECTED."""
    comptime DIRECTED = UInt8(0)
    """A directed infinity."""
    comptime COMPLEX_INFINITY = UInt8(1)
    """ComplexInfinity."""
    comptime INDETERMINATE = UInt8(2)
    """The carrier's Indeterminate, distinct from missing numeric information."""


@fieldwise_init
struct NumericValue(Copyable):
    """Numeric testing evidence; never a checked judgment or proof."""
    var kind: UInt8
    """BALL, INFINITE, or INCONCLUSIVE."""
    var ball: Optional[ComplexBall]
    """Finite enclosure, present exactly for BALL."""
    var infinite: Optional[InfiniteClass]
    """Nonfinite classification, present exactly for INFINITE."""
    var reason: String
    """Explanation for INCONCLUSIVE; empty for a classified value."""
    comptime BALL = UInt8(0)
    """A finite complex enclosure."""
    comptime INFINITE = UInt8(1)
    """A classified nonfinite value."""
    comptime INCONCLUSIVE = UInt8(2)
    """Insufficient information at the allowed precision."""


@fieldwise_init
struct GuardDecision(Equatable, ImplicitlyCopyable):
    """Three-valued guard evidence for one exact point."""
    var code: UInt8
    """HOLDS, FAILS, or UNDECIDED."""
    comptime HOLDS = Self(0)
    """The guard is certified true numerically."""
    comptime FAILS = Self(1)
    """The guard is certified false numerically."""
    comptime UNDECIDED = Self(2)
    """The available enclosures do not decide the guard."""

    def __eq__(self, other: Self) -> Bool:
        """Compare decision tags.

        Args:
            other: The other decision.

        Returns:
            Whether the tags agree.
        """
        return self.code == other.code
