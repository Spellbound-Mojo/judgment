"""Stable structural ordering of selected expression positions (T1.6)."""
from termbank import Budget
from .errors import LibError, _charge
from ._ws_handles import Expr, compare
from .ws_session import Session


def _sort_term_indices(d: Session, terms: List[Expr], mut items: List[Int], mut budget: Budget) raises LibError:
    # Bottom-up stable merges: widths double to the finite input size; charge
    # every pass before copying/comparing its positions (G1-G3).
    var n = len(items)
    var buffer = List[Int]()
    var width = 1
    while width < n:
        _charge(budget, UInt64(n) * 3)
        buffer.clear()
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(mid + width, n)
            var i = lo
            var j = mid
            for _ in range(lo, hi):
                var left = j == hi
                if not left and i < mid:
                    left = compare(d, terms[items[i]], terms[items[j]]) <= 0
                if left:
                    buffer.append(items[i])
                    i += 1
                else:
                    buffer.append(items[j])
                    j += 1
            lo = hi
        swap(items, buffer)
        width = min(width, n - width) + width
