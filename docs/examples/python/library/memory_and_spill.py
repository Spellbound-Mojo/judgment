"""Cap workspace memory, recover after a limit refusal, and spill a sealed bank to disk."""
import os
from tempfile import TemporaryDirectory

from judgment import JudgmentError, LibErrorKind, Session


def _long_name(i: int) -> str:
    return f"sym_{i}_" + ("x" * 16384)


def main():
    s = Session(work=100_000_000)
    t = s.declare_type("T")
    c = s.symbol("c", t)

    # Cap workspace storage at its current usage; an allocation that needs a new chunk raises LIMIT.
    used = s.memory_used()
    assert used > 0
    s.set_memory_limit(used)
    assert s.memory_limit() == used

    blocked = ""
    for i in range(16):
        name = _long_name(i)
        try:
            s.symbol(name, t)
        except JudgmentError as e:
            assert e.kind == LibErrorKind.LIMIT
            blocked = name
            break
    assert blocked
    assert c.format() == "c"
    print("Memory cap enforced: LIMIT; earlier handle still valid")

    # Raise the cap and retry the refused declaration.
    s.set_memory_limit(s.memory_used() + (64 << 20))
    assert s.symbol(blocked, t).format() == blocked
    print("After raising cap: declaration succeeded")

    # Configure spill storage, seal verified rows, reopen, and spill eligible pages to disk.
    with TemporaryDirectory() as spill_dir:
        s.set_spill_directory(spill_dir)
        assert len(os.listdir(spill_dir)) == 0
        for i in range(16, 96):
            s.symbol(_long_name(i), t)
        snapshot = s.seal()
        reopened = Session.open(snapshot, work=100_000_000)
        spilled = reopened.spill()
        assert spilled > 0
        assert len(os.listdir(spill_dir)) == 1
        assert reopened.import_symbol("c").format() == "c"
        assert reopened.import_symbol(_long_name(20)).format() == _long_name(20)
        print("Spilled verified pages to disk and read symbol back: True")
        del reopened, snapshot, s


if __name__ == "__main__":
    main()
