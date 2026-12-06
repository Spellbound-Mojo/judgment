# expect: expression must be mutable in assignment
"""A native category has no writable byte field that can bypass decoding."""
from judgment_shell import DependencyClass


def main():
    var category = DependencyClass.CORE
    category.code = UInt8(255)
