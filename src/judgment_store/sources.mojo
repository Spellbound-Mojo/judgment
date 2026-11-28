"""Explicit provenance for external article statements."""

@fieldwise_init
struct Source(Copyable):
    """Identify an external theorem without treating its source as evidence."""
    var prover: String
    """The originating prover or interchange system."""
    var release: String
    """Its release or package version."""
    var session: String
    """The source session or package collection."""
    var theory: String
    """The source theory or package."""
    var theorem: String
    """The theorem identifier; standard article readers fill in its position."""

    def _size(self) -> Int:
        return self.prover.byte_length() + self.release.byte_length() + self.session.byte_length() + self.theory.byte_length() + self.theorem.byte_length()

    def _key(self) -> String:
        return String(self.prover.byte_length(), ":", self.prover,
                      self.release.byte_length(), ":", self.release,
                      self.session.byte_length(), ":", self.session,
                      self.theory.byte_length(), ":", self.theory,
                      self.theorem.byte_length(), ":", self.theorem)


