# expect: cannot call function that may raise 'Error' in context that supports an error type of 'StoreError'
"""A store boundary must explicitly convert plain errors (ST1.1)."""
from judgment_store import StoreError


def plain_failure() raises:
    raise Error("unclassified")


def store_call() raises StoreError:
    plain_failure()


def main():
    try:
        store_call()
    except error:
        print(error)
