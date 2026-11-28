"""Conservative transitive source dependencies for cached Mojo test drivers."""
import hashlib
import threading
import tokenize
from pathlib import Path

from packages import EXTERNAL, dependency_closure, known_packages

from mojo_source import scan


class Fingerprints:
    """Share content reads between drivers; re-stat on every observation, including after compilation."""
    def __init__(self):
        self.files = {}
        self.lock = threading.Lock()

    def read(self, path):
        with self.lock:
            stat = path.stat()
            stamp = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
            previous = self.files.get(path)
            if previous is None or previous[0] != stamp:
                data = path.read_bytes()
                previous = (stamp, data, hashlib.sha256(data).digest())
                self.files[path] = previous
            return previous


def logical_path(path, root, compiled):
    """Separate logical package identity from the pinned physical generation path."""
    path = Path(path)
    if path.is_relative_to(compiled):
        return ('package', str(path.relative_to(compiled)))
    return ('source', str(path.relative_to(root)) if path.is_relative_to(root) else str(path))


def dependencies(root, members, includes, fingerprints, compiled):
    """Resolve imports to source files, falling back to all tests if uncertain.

    Resolve both module and package forms and visit ancestor initializers.
    A binding in an initializer takes precedence over a same-named child.
    Recompute candidate paths on every call so new shadow modules invalidate
    a key. Ambiguous candidates and unknown imports use the conservative set.
    Compiled imports resolve against the pinned directory, with transitive
    prerequisites from the shared graph. Unknown imports keep all packages.
    """
    selected, pending, observations = set(), [], {}
    directories = {}
    uncertain = False
    packages = set()
    search = [root / directory for directory in includes]

    def observe(path):
        # Resolution ABA: a shadow module may appear and disappear during a
        # build. Directory stamps guard publication, but stay out of the key
        # so an unrelated new source does not invalidate existing drivers.
        parent = path if path.is_dir() else path.parent
        while not parent.is_dir():
            parent = parent.parent
        stat = parent.stat()
        directories[str(parent)] = (stat.st_dev, stat.st_ino, stat.st_mtime_ns, stat.st_ctime_ns)
        observations[str(path)] = path.is_file() or path.is_dir()
        return observations[str(path)]

    def candidates(module, importer):
        nonlocal uncertain
        if module.startswith('.'):
            dots = len(module) - len(module.lstrip('.'))
            base = importer.parent
            for _ in range(dots - 1):
                base = base.parent
            if not base.is_relative_to(root / 'tests'):
                uncertain = True
                return []
            bases = [base / module[dots:].replace('.', '/')]
        else:
            bases = [base / module.replace('.', '/') for base in [importer.parent, *search]]
        choices = []
        for base in dict.fromkeys(bases):
            # A compiled top-level package resolves its private modules too.
            # Its include position precedes later namespace test directories.
            if not module.startswith('.') and base.is_relative_to(compiled):
                artifact = compiled / f'{module.split(".")[0]}.mojoc'
                if observe(artifact):
                    # Keep same-position source probes too: an added source
                    # beside an artifact makes resolution ambiguous.
                    for source in (artifact.with_suffix('.mojo'), artifact.with_suffix('') / '__init__.mojo'):
                        if observe(source):
                            choices.append(source)
                    if choices:
                        uncertain = True  # Earlier or same-position source ambiguity.
                    return [*choices, artifact]
            file, entry = base.with_suffix('.mojo'), base / '__init__.mojo'
            found = [p for p in (file, entry) if observe(p)]
            if found:
                choices.extend(found)
            elif observe(base):
                choices.append(base)  # namespace package
        if len(set(choices)) > 1:
            uncertain = True
        return choices

    def enqueue(path):
        if path.is_file():
            pending.append(path)
        parent = path.parent
        while parent.is_relative_to(root / 'tests'):
            entry = parent / '__init__.mojo'
            if observe(entry):
                pending.append(entry)
            parent = parent.parent

    for member in members:
        enqueue(member)
    while pending:
        path = pending.pop()
        if path in selected:
            continue
        selected.add(path)
        try:
            source = scan(fingerprints.read(path)[1].decode())
        except (OSError, UnicodeError, tokenize.TokenError, IndentationError):
            uncertain = True
            continue
        for imp in source.imports:
            choices = candidates(imp.module, path)
            if not choices:
                top = imp.module.split('.')[0]
                # The toolchain identity covers the environment's external packages.
                if top != 'std' and top not in EXTERNAL:
                    if observe(compiled / f'{top}.mojoc'):
                        packages.add(top)
                        if top not in known_packages():
                            uncertain = True
                    else:
                        uncertain = True
                continue
            for target in choices:
                if target.suffix == '.mojoc':
                    packages.add(target.stem)
                    if target.stem not in known_packages():
                        uncertain = True
                    continue
                enqueue(target)
                bindings = set()
                if target.name == '__init__.mojo':
                    try:
                        bindings = scan(fingerprints.read(target)[1].decode()).unconditional_bindings
                    except (OSError, UnicodeError, tokenize.TokenError, IndentationError):
                        uncertain = True
                for name, _ in imp.names:
                    if name == '*':
                        uncertain = True
                    elif name not in bindings and (target.is_dir() or target.name == '__init__.mojo'):
                        base = target if target.is_dir() else target.parent
                        for child in (base / f'{name}.mojo', base / name / '__init__.mojo'):
                            if observe(child):
                                enqueue(child)
    if uncertain:
        selected.update((root / 'tests').rglob('*.mojo'))
        packages.update(p.stem for p in compiled.glob('*.mojoc'))
    for package in sorted(dependency_closure(packages)):
        for extension in ('mojoc', 'stamp'):
            path = compiled / f'{package}.{extension}'
            if observe(path):
                selected.add(path)
    resolution = sorted((logical_path(path, root, compiled), exists) for path, exists in observations.items())
    return selected, resolution, sorted(directories.items())
