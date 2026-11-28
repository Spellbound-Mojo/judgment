# Publication

A library's files are written once and named by their content: partitions
are kind-6 containers in `parts/`, manifests kind-4 containers in
`manifests/`, each named by the SHA-256 of its bytes. One small file,
`CURRENT`, names the current version's manifest, and only it ever changes.

## One current version

`LibraryChange.publish()` holds the library's `LOCK` while it writes. It
installs each new partition as soon as it has encoded it, then the manifest,
each written to a temporary file, flushed and renamed into place. It then
reads `CURRENT` again and replaces it with an atomic rename only if it still
names `change.base()`; otherwise it refuses with `CONFLICT` and `CURRENT`
stays as it was (ST7.2).
A reader reads `CURRENT` once and then only immutable files, so it always
sees one complete version.

A file that already exists under its name is compared with the bytes to
write and kept. The same holds within one publication: two sub-partitions of
a chain whose rows encode alike have the same bytes, so the file is written
once and the manifest names it at both positions
(ST9.1).

## Example

This program publishes two versions of a library: the same exports give
the same version identity, and a change whose base is no longer `CURRENT`
is refused with `CONFLICT`.

<!-- example: docs/examples/store/publish_library.mojo -->

## See also

- [Publishing a library](../guides/publishing.md)
- ST9 proof-DAG partitions
- ST8 partition metadata sections
