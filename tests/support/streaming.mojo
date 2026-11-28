"""Independent polynomial fixtures for streaming tests and measurements."""
from apn_mojo import Integer, Rational
from judgment_core import PolyTerm, PolyValue


def polynomial(n: Int, shape: Int, bits: Int = 0, alternating: Bool = False) raises -> PolyValue:
    """Build powers (0), fixed support (1), a mixed grid (2), or distinct variables (3).

    Grid n is its side length. All other shapes contain n terms.
    """
    var out = PolyValue()
    var scale = Integer(1) << bits
    if shape == 2:
        out.terms.append(PolyTerm([], Rational(scale)))
        for i in range(1, n):
            out.terms.append(PolyTerm([(Int64(-3), UInt32(i))], Rational(scale)))
            for j in range(1, n):
                out.terms.append(PolyTerm([(Int64(-3), UInt32(i)), (Int64(5), UInt32(j))], Rational(scale)))
        for j in range(1, n):
            out.terms.append(PolyTerm([(Int64(5), UInt32(j))], Rational(scale)))
    else:
        for i in range(n):
            var pairs = List[Tuple[Int64, UInt32]]()
            pairs.append((Int64(i) if shape == 3 else Int64(-3), UInt32(1) if shape == 3 else UInt32(i + 1)))
            if shape == 1:
                pairs.append((Int64(5), UInt32(i + 1)))
            out.terms.append(PolyTerm(pairs^, Rational(-scale if alternating and i % 2 else scale)))
    return out^


def peak_rss() raises -> Int:
    """Read this process's high-water RSS, including fixtures but excluding validation."""
    var status: String
    with open("/proc/self/status", "r") as file:
        status = file.read()
    for row in status.split("\n"):
        var line = String(row)
        if line.startswith("VmHWM:"):
            var fields = line.replace("VmHWM:", "").strip().split(" ")
            return Int(String(fields[0]))
    raise Error("Linux did not report VmHWM")
