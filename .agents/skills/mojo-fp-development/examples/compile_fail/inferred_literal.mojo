# error-regex: \.value of the first type is 'Int' but the second type is 'Array
"""A bare literal selects an Array scalar instead of a List traversal."""
from fp.functions import pipeline
from callback_selection import double


def main():
    _ = pipeline([1, 2, 3]).map(double).get()
