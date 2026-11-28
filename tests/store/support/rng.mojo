"""SplitMix64, matching the kernel's test generator for reproducible mutation seeds."""


struct SplitMix64(Movable):
    """Generate deterministic 64-bit draws using wrapping unsigned arithmetic."""

    var state: UInt64

    def __init__(out self, seed: UInt64):
        """Seed the generator."""
        self.state = seed

    def next(mut self) -> UInt64:
        """Draw the next word."""
        self.state += 0x9E3779B97F4A7C15
        var z = self.state
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB
        return z ^ (z >> 31)

    def below(mut self, n: Int) -> Int:
        """Draw in the half-open interval from zero to the positive bound."""
        return Int(self.next() % UInt64(n))
