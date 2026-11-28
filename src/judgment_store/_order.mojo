"""The Store's one stable sort of positions, charged to the caller's budget (G3)."""
from termbank import Budget
from .errors import StoreError
from ._identity_types import Identity, _identity_less, _spend


trait _Precedes:
    """A strict order on the positions of some items."""

    def precedes(self, a: Int, b: Int) -> Bool:
        """Whether the item at position `a` comes strictly before the item at position `b`."""
        ...


def _order_charge(n: Int) -> Int:
    """The work `_stable_order` charges for `n` items: `n · (k + 1)`, `k` the least with `2^k ≥ n + 1`.

    A bottom-up merge sort makes at most `k` passes of `n` steps over `n` items, after `n` steps to start.
    """
    var log = 1
    while (1 << log) < n + 1:
        log += 1
    return n * (log + 1)


def _stable_order[K: _Precedes](keys: K, n: Int, mut budget: Budget, offset: Optional[Int] = None) raises StoreError -> List[Int]:
    """The positions `0, …, n - 1` sorted by `keys`, equal items in their original order.

    Parameters:
        K: The order.

    Args:
        keys: The order on positions.
        n: The number of items.
        budget: Charged `_order_charge(n)` before any work.
        offset: The offset a refused charge reports.

    Returns:
        The positions in sorted order.

    Raises:
        StoreError: `LIMIT` when the budget cannot pay the charge.
    """
    _spend(budget, _order_charge(n), offset)
    return _merge_order(keys, n)


def _merge_order[K: _Precedes](keys: K, n: Int) -> List[Int]:
    """`_stable_order` without its charge: a bottom-up merge sort, for a caller with no budget of its own.

    Parameters:
        K: The order.

    Args:
        keys: The order on positions.
        n: The number of items.

    Returns:
        The positions in sorted order, equal items in their original order.
    """
    var src = List[Int](capacity=n)
    for i in range(n):
        src.append(i)
    var dst = src.copy()
    var width = 1
    while width < n:
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(lo + 2 * width, n)
            var i = lo
            var j = mid
            for k in range(lo, hi):
                if j >= hi or (i < mid and not keys.precedes(src[j], src[i])):
                    dst[k] = src[i]
                    i += 1
                else:
                    dst[k] = src[j]
                    j += 1
            lo = hi
        swap(src, dst)
        width *= 2
    return src^


struct _ByIdentity[o: Origin[mut=False]](_Precedes):
    """Identities in increasing byte order."""

    var ids: Span[Identity, Self.o]
    """The items."""

    def __init__(out self, ref[Self.o] ids: List[Identity]):
        """Order the identities `ids`."""
        self.ids = Span(ids)

    def precedes(self, a: Int, b: Int) -> Bool:
        """Whether identity `a` is below identity `b`."""
        return _identity_less(self.ids[a], self.ids[b])


def _sorted_identities(ids: List[Identity], mut budget: Budget) raises StoreError -> List[Identity]:
    """The identities `ids` in increasing order, charged as `_stable_order`."""
    var order = _stable_order(_ByIdentity(ids), len(ids), budget)
    var out = List[Identity](capacity=len(ids))
    for i in order:
        out.append(ids[i])
    return out^


def _bytes_less(a: Span[UInt8, _], b: Span[UInt8, _]) -> Bool:
    """Unsigned byte order, with a prefix preceding its extension (SG6)."""
    for i in range(min(len(a), len(b))):
        if a[i] != b[i]:
            return a[i] < b[i]
    return len(a) < len(b)


struct _ByBytes[o: Origin[mut=False]](_Precedes):
    var names: Span[String, Self.o]

    def __init__(out self, ref[Self.o] names: List[String]):
        self.names = Span(names)

    def precedes(self, a: Int, b: Int) -> Bool:
        return _bytes_less(self.names[a].as_bytes(), self.names[b].as_bytes())


def _ordered[T: Copyable](items: List[T], order: List[Int]) -> List[T]:
    """Apply a permutation returned by the shared stable sort."""
    var out = List[T](capacity=len(order))
    for i in order:
        out.append(items[i].copy())
    return out^
