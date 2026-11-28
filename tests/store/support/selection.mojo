"""Selection graphs and an independent queue oracle for the packed selection tests."""
from judgment_store._manifest import _Manifest, _ManifestPartition
from store.support.library_fs import bytes_of, hash_of


def boundary_graph(size: Int) -> _Manifest:
    """`size` partitions; the last two depend on the first, and the last also on its predecessor."""
    var parts = List[_ManifestPartition]()
    var file = hash_of(bytes_of("x"))
    for i in range(size):
        var deps = List[Int]()
        if i > 0 and i >= size - 2:
            deps.append(0)
            if i == size - 1 and i > 1:
                deps.append(i - 1)
        parts.append(_ManifestPartition(String("p", i), 0, file, 1, 0, file, deps^, 0, 0, 0, 0))
    return _Manifest([], None, parts^, [], [], [])


def queue_oracle(m: _Manifest, requests: List[String]) -> List[Int]:
    """The positions the requested partitions and their dependencies select, increasing."""
    # Forward queue expansion with byte-per-position membership, not a reverse
    # dependency sweep or the production packed representation.
    var queue = List[Int]()
    for request in requests:
        for i in range(len(m.partitions)):
            if m.partitions[i].name == request:
                queue.append(i)
    var seen = List[Bool](length=len(m.partitions), fill=False)
    var cursor = 0
    while cursor < len(queue):
        var i = queue[cursor]
        cursor += 1
        if seen[i]:
            continue
        seen[i] = True
        for dep in m.partitions[i].dependencies:
            queue.append(dep)
    var result = List[Int]()
    for i in range(len(seen)):
        if seen[i]:
            result.append(i)
    return result^


def request_cost(m: _Manifest, requests: List[String]) -> Int:
    """The charge for matching the requested names against every partition name."""
    var cost = 0
    for name in requests:
        for part in m.partitions:
            cost += name.byte_length() + part.name.byte_length() + 1
    return cost
