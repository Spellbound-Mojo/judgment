# Re-checking a library

Loads are strict: one stored row that the checker refuses refuses the whole
load. After a checker fix or a profile change, re-check a version to find
out whether it still checks. `Library.recheck(budget, workers)` loads every
partition of a version and checks every row, without writing anything.

## The call

```text
var lib = Library.open(path)
var report = lib.recheck(budget, workers=4)
print(report)    # version, rows, declarations, providers, exports
```

`Library.recheck` builds a fresh bank with the logic core and the profile the
version's manifest names, loads every partition in manifest order with every
check of [Algorithm L-5](../theory/library.md#checking-a-library), decides
every theory, and checks every row across `workers` threads. It returns a
`LibraryRecheck`: the version, the rows the bank verified, the version's
declarations in load order, the statements they provide, and the theorems
it proves. The report is the same at every worker count.

A failure raises the load's error: `FORMAT`, `DIGEST` or `IO` for a version
or partition that is missing or malformed, `VERSION` for a partition of
another format, `LIBRARY` for a row the checker refuses or a manifest over
another profile, `LIMIT` for an exhausted budget. Nothing of the library or
of your session changes either way. A library written before format 2.2 is
refused earlier, by `Library.open` (`VERSION`).

## When a version fails

A version is never changed in place. Take what fails out of the library with
a change, published as a new version
([changing a library](changing.md)):

- `change.replace(name, export)` gives a theorem a new proof of the same
  statement;
- `change.withdraw(key)` withdraws a theorem or axiom that nothing in the
  version cites; withdraw its dependents first, in the same change.

Re-check the new version once it is published.

## Example

This program publishes a library, opens it, rechecks it and reports what it
verified, then opens a session over its snapshot.

<!-- example: docs/examples/store/load_library.mojo -->

## See also

- ST7.5, the re-checking contract;
- [Loading a library](loading.md);
- [Changing a library](changing.md).
