# error-regex: expression must be mutable in assignment
"""The supported Node accessor cannot mutate a shared configuration payload."""
from async_shared_config import Snapshot, Table


def main():
    var snapshot: Snapshot = Table(List[Int]([1, 2]))
    snapshot.get[0]().values[0] = 9
