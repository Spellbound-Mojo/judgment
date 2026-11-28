"""Text inputs for literal reference vectors; independent of kernel codecs."""
from apn_mojo import Integer, Rational


def parse_rational(text: String) raises -> Rational:
    """Read `N` or `N/D` as an exact rational."""
    var parts = text.split("/")
    if len(parts) == 1:
        return Rational(Integer(String(parts[0])))
    return Rational(Integer(String(parts[0])), Integer(String(parts[1])))
