"""The shared T1.5 structural-hash, loose-bound and flag fold."""
from .hash import combine


struct _NodeMetadata(ImplicitlyCopyable):
    var hash: UInt64
    var loose: UInt32
    var flags: UInt8
    var binder: UInt32

    def __init__(out self, head_key: UInt64, payload_hash: UInt64, count: Int, flags: UInt8, binder: UInt8):
        self.hash = combine(combine(combine(0, head_key), payload_hash), UInt64(count))
        self.loose = 0
        self.flags = flags
        self.binder = UInt32(binder)

    def add(mut self, hash: UInt64, loose: UInt32, flags: UInt8, last: Bool):
        self.hash = combine(self.hash, hash)
        self.flags |= flags
        var bound = loose
        if last: bound = bound - self.binder if bound >= self.binder else 0
        self.loose = max(self.loose, bound)
