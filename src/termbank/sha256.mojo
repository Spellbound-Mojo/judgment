"""SHA-256 for byte messages, following FIPS 180-4 sections 4.1.2, 5, and 6.2 (shared graph integrity and ST1.2).

The state and schedule have fixed size; input is borrowed only during an
update. Arithmetic on UInt32 deliberately wraps modulo 2**32. This
non-raising primitive has the specified ST1.2 signature; readers account
for hashing work when admitting and charging their input bytes.
"""
# The standard library names the fixed inline array `Array`.
from std.collections import Array as InlineArray


@always_inline
def _rotate(value: UInt32, count: Int) -> UInt32:
    """Rotate a word right by a count strictly between zero and 32."""
    return (value >> UInt32(count)) | (value << UInt32(32 - count))


struct Sha256(Copyable, Movable):
    """Accumulate a SHA-256 digest in fixed working space.

    Feed byte spans with `update`, then obtain the digest with `finish`.
    The FIPS 180-4 message domain is fewer than 2**64 bits (2**61 bytes)
    across all updates. Callers enforce their input limits before hashing.
    """

    var _state: InlineArray[UInt32, 8]
    var _buffer: InlineArray[UInt8, 64]
    var _used: Int
    var _bytes: UInt64

    def __init__(out self):
        """Initialize the eight chaining words for an empty message (FIPS 180-4 section 5.3.3)."""
        self._state = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
            0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
        ]
        self._buffer = InlineArray[UInt8, 64](fill=0)
        self._used = 0
        self._bytes = 0

    def update(mut self, data: Span[UInt8, _]):
        """Append bytes to the message without retaining the input span.

        Empty updates do nothing. Work is linear in the input length;
        storage is fixed and independent of message size or chunking.

        Args:
            data: The next bytes; total message length must remain below 2**61 bytes.
        """
        self._bytes += UInt64(len(data))
        var start = 0
        if self._used:
            var count = min(64 - self._used, len(data))
            for i in range(count):
                self._buffer[self._used + i] = data[i]
            self._used += count
            start = count
            if self._used == 64:
                Self._compress(self._state, Span(self._buffer))
                self._used = 0
        # Borrow complete blocks directly, including unaligned input. Only the
        # incomplete prefix/tail needs to pass through the incremental buffer.
        while len(data) - start >= 64:
            Self._compress(self._state, data[start:start + 64])
            start += 64
        for i in range(len(data) - start):
            self._buffer[self._used + i] = data[start + i]
        self._used += len(data) - start

    def finish(var self) -> InlineArray[UInt8, 32]:
        """Pad the message and return its SHA-256 digest in network byte order.

        Transfer the state with `state^.finish()`, or finalize an explicit
        copy with `state.copy().finish()` to keep appending to the original.

        Returns:
            The 32 digest bytes, most significant byte of each word first.
        """
        # The padding length describes the original message, not these bytes.
        var bits = self._bytes << 3
        self._buffer[self._used] = 0x80
        self._used += 1
        if self._used > 56:
            for i in range(self._used, 64):
                self._buffer[i] = 0
            Self._compress(self._state, Span(self._buffer))
            self._used = 0
        for i in range(self._used, 56):
            self._buffer[i] = 0
        for i in range(8):
            self._buffer[56 + i] = UInt8(bits >> UInt64(56 - 8 * i))
        Self._compress(self._state, Span(self._buffer))
        var digest = InlineArray[UInt8, 32](fill=0)
        for i in range(8):
            for j in range(4):
                digest[4 * i + j] = UInt8(self._state[i] >> UInt32(24 - 8 * j))
        return digest^

    @staticmethod
    def _compress(mut state: InlineArray[UInt32, 8], block: Span[UInt8, _]):
        """Process one full block with the SHA-256 compression function (FIPS 180-4 section 6.2.2)."""
        # The first 32 bits of the fractional cube roots of the first 64 primes.
        var constants: InlineArray[UInt32, 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
            0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
            0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
            0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
            0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
            0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
            0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
            0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
            0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
            0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
            0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
        ]
        var words = InlineArray[UInt32, 16](fill=0)
        comptime for i in range(16):
            var start = 4 * i
            words[i] = (UInt32(block[start]) << 24) | (UInt32(block[start + 1]) << 16) | (
                UInt32(block[start + 2]) << 8
            ) | UInt32(block[start + 3])
        var a = state[0]
        var b = state[1]
        var c = state[2]
        var d = state[3]
        var e = state[4]
        var f = state[5]
        var g = state[6]
        var h = state[7]
        # A rolling schedule with compile-time indices avoids dynamic indexing
        # and keeps the sixteen live words available to the register allocator.
        comptime for i in range(64):
            comptime if i >= 16:
                var x = words[(i - 15) % 16]
                var y = words[(i - 2) % 16]
                var small0 = _rotate(x, 7) ^ _rotate(x, 18) ^ (x >> 3)
                var small1 = _rotate(y, 17) ^ _rotate(y, 19) ^ (y >> 10)
                words[i % 16] += small0 + words[(i - 7) % 16] + small1
            var big1 = _rotate(e, 6) ^ _rotate(e, 11) ^ _rotate(e, 25)
            var choose = (e & f) ^ (~e & g)
            var first = h + big1 + choose + constants[i] + words[i % 16]
            var big0 = _rotate(a, 2) ^ _rotate(a, 13) ^ _rotate(a, 22)
            var majority = (a & b) ^ (a & c) ^ (b & c)
            var second = big0 + majority
            h = g
            g = f
            f = e
            e = d + first
            d = c
            c = b
            b = a
            a = first + second
        state[0] += a
        state[1] += b
        state[2] += c
        state[3] += d
        state[4] += e
        state[5] += f
        state[6] += g
        state[7] += h


def sha256(data: Span[UInt8, _]) -> InlineArray[UInt8, 32]:
    """Hash a byte span with SHA-256 (FIPS 180-4).

    Args:
        data: The complete message, fewer than 2**61 bytes.

    Returns:
        The 32 digest bytes in network byte order.
    """
    var state = Sha256()
    state.update(data)
    return state^.finish()
