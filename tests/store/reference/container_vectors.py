"""Independent ST1.3 envelopes and refusals, from struct and hashlib (G12).

Generate with --output tests/store/corpus; use --check to verify the checked-in
fixtures without writing. Valid envelopes have version 2 and termbank
format 2. Payload bytes are deliberately opaque: this tests the container
envelope. Only kinds 4 (manifest) and 6 (partition) are known; unsupported
versions and kinds are refused at their respective fields.
"""
import argparse
import hashlib
from pathlib import Path
import struct

COMMIT = b"0123456789abcdef0123456789abcdef01234567"


def seal(body):
    return bytes(body) + hashlib.sha256(body).digest()


def envelope(kind=6, sections=(), commit=COMMIT, version=2):
    body = b"JDGB" + struct.pack("<III", version, 2, len(commit)) + commit
    body += struct.pack("<BI", kind, len(sections))
    for tag, payload in sections:
        body += struct.pack("<IQ", tag, len(payload)) + payload
    return seal(body)


def change(data, at, replacement, *, reseal=True):
    result = bytearray(data)
    result[at:at + len(replacement)] = replacement
    return seal(result[:-32]) if reseal else bytes(result)


def fixtures():
    empty = envelope()
    # Offsets below: tag 61, length 65, payload 73, second tag 76, digest 88.
    partition = envelope(sections=((1, b"\x00\x01\xff"), (4, b"")))
    yield "empty_partition", empty, "ok"
    yield "partition", partition, "ok"
    yield "v2_partition", envelope(6, tuple((tag, bytes([tag])) for tag in range(1, 10))), "ok"
    yield "v2_manifest", envelope(4, tuple((tag, bytes([tag])) for tag in range(1, 7))), "ok"
    yield "other_kernel", envelope(commit=b"F" * 40), "ok"
    yield "empty_input", b"", "FORMAT 0"
    yield "short_header", empty[:60], "FORMAT 60"
    yield "short_digest", empty[:-1], "FORMAT 92"
    yield "bad_magic", change(partition, 0, b"XXXX"), "FORMAT 0"
    for version in (0, 1, 3):
        yield f"unsupported_version_{version}", change(partition, 4, struct.pack("<I", version)), "FORMAT 4"
    for kind in (0, 1, 2, 3, 5, 7):
        yield f"unsupported_kind_{kind}", change(partition, 56, bytes([kind])), "FORMAT 56"
    yield "partition_tag11", envelope(6, ((11, b"",),)), "FORMAT 61"
    yield "other_termbank", change(partition, 8, struct.pack("<I", 1)), "VERSION 8"
    yield "short_commit_length", change(partition, 12, struct.pack("<I", 39)), "FORMAT 12"
    yield "huge_commit_length", change(partition, 12, b"\xff" * 4), "FORMAT 12"
    yield "nonhex_commit", change(partition, 16, b"g"), "FORMAT 16"
    yield "invalid_utf8_commit", change(partition, 55, b"\xff"), "FORMAT 55"
    yield "huge_count", change(partition, 57, b"\xff" * 4), "FORMAT 57"
    yield "zero_tag", change(partition, 61, b"\0" * 4), "FORMAT 61"
    yield "unknown_tag", change(partition, 61, b"\xff" * 4), "FORMAT 61"
    yield "duplicate_tag", change(partition, 76, struct.pack("<I", 1)), "FORMAT 76"
    yield "reordered_tags", envelope(6, ((4, b"abc"), (1, b""))), "FORMAT 76"
    yield "u64_length_overflow", change(partition, 65, b"\xff" * 8), "FORMAT 65"
    yield "signed_length_overflow", change(partition, 65, struct.pack("<Q", 1 << 63)), "FORMAT 65"
    yield "payload_consumes_digest", change(partition, 65, struct.pack("<Q", len(partition))), "FORMAT 65"
    yield "trailing_body_byte", seal(partition[:-32] + b"x"), "FORMAT 88"
    yield "payload_corruption", change(partition, 73, b"x", reseal=False), "DIGEST 88"
    yield "bad_digest", partition[:-1] + bytes([partition[-1] ^ 1]), "DIGEST 88"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.check:
        args.output.mkdir(parents=True, exist_ok=True)
    count = 0
    for name, data, expected in fixtures():
        for suffix, contents in (("bin", data), ("expect", (expected + "\n").encode())):
            path = args.output / f"container_{name}.{suffix}"
            if args.check:
                assert path.read_bytes() == contents, f"Fixture differs: {path}"
            else:
                path.write_bytes(contents)
        count += 1
    print(f"{count} independent container fixtures {'verified' if args.check else 'written'}")


if __name__ == "__main__":
    main()
