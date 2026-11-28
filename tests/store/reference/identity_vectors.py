"""Independent SHA-256 identities of the core declarations and of the empty declaration, using only hashlib.

Writes ``tests/store/reference/identity_vectors.txt``, which ``test_identity.mojo``
reads; use --check to verify the checked-in file without writing.
"""
import argparse
import hashlib
from pathlib import Path


CORE_NAMES = ("Prop", "True", "False", "and", "or", "imp", "forall", "eq", "not", "iff", "exists", "propext", "itself", "TYPE", "arrow")
OUTPUT = Path(__file__).resolve().parent / "identity_vectors.txt"


def core(name):
    return hashlib.sha256(b"judgment/core/1\0" + name.encode()).digest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = [f"core.{name} {core('core.' + name).hex()}" for name in CORE_NAMES]
    rows.append("empty-declaration " + hashlib.sha256(b"judgment/decl/1\0").hexdigest())
    data = ("\n".join(rows) + "\n").encode()
    if args.check:
        assert OUTPUT.read_bytes() == data, f"Fixture differs: {OUTPUT}"
    else:
        OUTPUT.write_bytes(data)
    print(f"{len(rows)} identities {'verified' if args.check else 'written'}")


if __name__ == "__main__":
    main()
