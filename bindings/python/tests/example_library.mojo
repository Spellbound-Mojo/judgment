"""Publish the library of `docs/examples/store/load_library.mojo` at a path, for the Python clients.

The Python client does not publish libraries (version 1); its Store example
and tests read the library this program publishes, with the Mojo example's own
`publish_example`. Build it against the packages and the Store example's
folder: `mojo build -I build -I docs/examples/store`.
"""
from std.sys import argv

from load_library import publish_example


def main() raises:
    publish_example(String(argv()[1]))
