"""Read tests/reference/termbank_vectors.txt and expose its parsed heads, nodes and hashes (T1.5, T1.6).

The file's format is described in docs/content/spec/termbank.md and in the
reference script. A test reads it from the repository root.
"""

comptime VECTOR_FILE = "tests/reference/termbank_vectors.txt"
"""The vector file, relative to the repository root."""


@fieldwise_init
struct VectorArity(ImplicitlyCopyable):
    var n: UInt32
    var is_at_least: Bool

    @staticmethod
    def fixed(n: UInt32) -> Self:
        return Self(n, False)

    @staticmethod
    def at_least(n: UInt32) -> Self:
        return Self(n, True)


@fieldwise_init
struct VectorPayload(ImplicitlyCopyable):
    comptime NONE = Self(0)
    comptime IMMEDIATE = Self(1)
    comptime POOLED = Self(2)
    var code: UInt8


@fieldwise_init
struct VectorHead(Copyable, Movable):
    var name: String
    var arity: VectorArity
    var payload: VectorPayload
    var binder: UInt8
    var bvar: Bool
    var flags: UInt8


def hex_of(data: List[UInt8]) -> String:
    """Write bytes in lower-case hexadecimal."""
    comptime digits = "0123456789abcdef"
    var out = String()
    for b in data:
        out += String(digits[byte = Int(b) // 16])
        out += String(digits[byte = Int(b) % 16])
    return out


def clip(text: String, n: Int) -> String:
    """Keep at most the first n bytes of a vector diagnostic."""
    return String(text[byte = 0 : min(n, text.byte_length())])


def parse_hex(text: String) raises -> UInt64:
    """Parse lower-case hexadecimal digits into 64 bits."""
    var value: UInt64 = 0
    for byte in text.as_bytes():
        var b = Int(byte)
        var d: UInt64
        if b >= ord("0") and b <= ord("9"):
            d = UInt64(b - ord("0"))
        elif b >= ord("a") and b <= ord("f"):
            d = UInt64(b - ord("a") + 10)
        else:
            raise Error(String("not a hexadecimal digit in ", text))
        value = (value << 4) | d
    return value


def parse_bytes(text: String) raises -> List[UInt8]:
    """Parse pairs of hexadecimal digits into bytes."""
    var result = List[UInt8]()
    var digits = text.as_bytes()
    if len(digits) % 2 != 0:
        raise Error(String("odd number of digits in ", text))
    var i = 0
    while i < len(digits):
        var pair = String(text[byte = i : i + 2])
        result.append(UInt8(parse_hex(pair)))
        i += 2
    return result^


struct VectorFile(Movable):
    """The parsed vector file."""

    var heads: List[VectorHead]
    """The heads, in registration order."""
    var local_depth: List[UInt32]
    """Each `LOCAL` row's binding depth."""
    var local_name: List[String]
    """Each `LOCAL` row's name."""
    var local_type: List[Int]
    """Each `LOCAL` row's type, a node number."""
    var node_head: List[Int]
    """Each node's head number."""
    var node_payload: List[String]
    """Each node's payload field: `-`, `i:` and 16 digits, or `p:` and byte pairs."""
    var node_args: List[List[Int]]
    """Each node's argument node numbers."""
    var shash: List[UInt64]
    """Each node's structural hash."""
    var loose: List[UInt32]
    """Each node's loose bound."""
    var flags: List[UInt8]
    """Each node's flags."""
    var cmp_i: List[Int]
    """The first node of each compared pair."""
    var cmp_j: List[Int]
    """The second node of each compared pair."""
    var cmp_order: List[Int]
    """compare(I, J)."""
    var cmp_weak: List[Int]
    """compare(I, J) in the `weak_hash` test build."""

    def __init__(out self, path: String = VECTOR_FILE) raises:
        """Read and parse the vector file."""
        self.heads = List[VectorHead]()
        self.local_depth = List[UInt32]()
        self.local_name = List[String]()
        self.local_type = List[Int]()
        self.node_head = List[Int]()
        self.node_payload = List[String]()
        self.node_args = List[List[Int]]()
        self.shash = List[UInt64]()
        self.loose = List[UInt32]()
        self.flags = List[UInt8]()
        self.cmp_i = List[Int]()
        self.cmp_j = List[Int]()
        self.cmp_order = List[Int]()
        self.cmp_weak = List[Int]()
        var text: String
        with open(path, "r") as f:
            text = f.read()
        for line in text.split("\n"):
            if line.byte_length() == 0:
                continue
            var f = line.split(" ")
            var tag = String(f[0])
            if tag == "head":
                var arity = VectorArity.fixed(UInt32(Int(f[4]))) if String(f[3]) == "fixed" else VectorArity.at_least(UInt32(Int(f[4])))
                var kind = VectorPayload.NONE
                if String(f[5]) == "immediate":
                    kind = VectorPayload.IMMEDIATE
                elif String(f[5]) == "pooled":
                    kind = VectorPayload.POOLED
                self.heads.append(
                    VectorHead(String(f[2]), arity^, kind^, UInt8(Int(f[6])), Int(f[7]) == 1, UInt8(Int(f[8])))
                )
            elif tag == "local":
                self.local_depth.append(UInt32(Int(f[2])))
                self.local_name.append(String(f[3]))
                self.local_type.append(Int(f[4]))
            elif tag == "node":
                var k = Int(f[4])
                self.node_head.append(Int(f[2]))
                self.node_payload.append(String(f[3]))
                var args = List[Int]()
                for a in range(k):
                    args.append(Int(f[5 + a]))
                self.node_args.append(args^)
                self.shash.append(parse_hex(String(f[5 + k])))
                self.loose.append(UInt32(Int(f[6 + k])))
                self.flags.append(UInt8(Int(f[7 + k])))
            elif tag == "cmp":
                self.cmp_i.append(Int(f[1]))
                self.cmp_j.append(Int(f[2]))
                self.cmp_order.append(Int(f[3]))
                self.cmp_weak.append(Int(f[4]))

    def node_count(self) -> Int:
        """Count the nodes."""
        return len(self.node_head)
