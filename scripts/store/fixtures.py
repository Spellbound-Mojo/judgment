"""Read-only preflight for the exact Store test selection.

Required cached articles must match members of the hash-pinned archives.
Fetching remains an explicit command; the suite never downloads missing data.
"""
import json
from pathlib import Path
import tarfile

from store.fetch_opentheory import MAX_ARCHIVE, MAX_MEMBER, archive_files

ROOT = Path(__file__).resolve().parents[2]
REMEDY = 'Run python scripts/store/fetch_opentheory.py to fetch or restore the pinned fixtures.'


def accepted_articles(root=ROOT):
    """The complete classical accepted corpus, regardless of local availability."""
    table = root / 'tests/store/dual_run/table.tsv'
    return sorted({fields[0] for line in table.read_text().splitlines()[1:]
                   for fields in [line.split('\t')]
                   if len(fields) >= 4 and fields[1] == 'classical' and fields[3] == 'accept'})


def requirements(labels, root=ROOT):
    """Map required files to the selected checks that need them, including variants."""
    registry = json.loads((root / 'tests/store/opentheory/requirements.json').read_text())
    required = {}
    for label in sorted(labels):
        program = label.split(' [', 1)[0]
        files = registry['programs'].get(program, [])
        if program in registry['classical_corpus']:
            files = accepted_articles(root)
        for file in files:
            required.setdefault(file, []).append(label)
    return required


def inspect(labels, root=ROOT):
    """Return actionable missing/corrupt inputs without invoking a compiler or network."""
    required = requirements(labels, root)
    if not required:
        return []
    packages = {package['name']: package for package in
                json.loads((root / 'tests/store/opentheory/packages.json').read_text())['packages']}
    issues, cached = [], {}

    def issue(path, reason, users, remedy=REMEDY):
        issues.append(dict(path=str(path), reason=reason, required_by=sorted(set(users)), remedy=remedy))

    for file, users in sorted(required.items()):
        path = root / file
        relative = Path(file)
        if relative.parts[:2] != ('.cache', 'opentheory'):
            if not path.is_file():
                issue(file, 'required repository article is missing', users, 'Restore this tracked corpus file.')
            continue
        package = relative.parts[2]
        archive = Path('.cache/opentheory') / f'{package}.tgz'
        if package not in cached:
            all_users = [label for name, labels in required.items()
                         if name.startswith(f'.cache/opentheory/{package}/') for label in labels]
            try:
                with (root / archive).open('rb') as stream:
                    data = stream.read(MAX_ARCHIVE + 1)
                cached[package] = archive_files(packages[package], data)
            except FileNotFoundError:
                cached[package] = None
                issue(archive, 'required pinned archive is missing', all_users)
            except (OSError, ValueError, tarfile.TarError) as error:
                cached[package] = None
                issue(archive, f'invalid pinned archive: {error}', all_users,
                      f'Remove {archive}, then run python scripts/store/fetch_opentheory.py.')
        files = cached[package]
        if files is None:
            continue
        if relative.name not in files:
            issue(file, 'required article is absent from the authenticated archive', users)
            continue
        try:
            with path.open('rb') as stream:
                body = stream.read(MAX_MEMBER + 1)
            if body != files[relative.name]:
                issue(file, 'article differs from its authenticated archive member', users)
        except FileNotFoundError:
            issue(file, 'required extracted article is missing', users)
        except OSError as error:
            issue(file, f'cannot read required article: {error}', users)
    return issues


def require(labels, root=ROOT):
    """Enforce the same corpus contract for direct reference-script invocation."""
    issues = inspect(labels, root)
    if issues:
        detail = '\n'.join(f"{item['path']}: {item['reason']}\n{item['remedy']}" for item in issues)
        raise RuntimeError('Store fixtures are incomplete:\n' + detail)
