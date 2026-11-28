"""Documentation inventories and rendering; no MkDocs or CLI dependency.

Three directives: `example` runs a maintained program, `source` shows one,
and `api` renders a public declaration of a package, with its docstring,
from the sources (`mojo_api.py`). The audit requires every name a package
exports from its `__init__.mojo` to have an `api` directive on its
reference page, and every rendered declaration and member a docstring.
"""
import json
from html import escape
from itertools import count
import posixpath
import re
from pathlib import Path

from mojo_source import scan
from packages import ROOT, exports, present
CONTENT = ROOT / 'docs/content'
EXAMPLES = ROOT / 'docs/examples'
DIRECTIVE = re.compile(r'<!--\s*(example|source|api):\s*([^>]*?)\s*-->')
FENCE = re.compile(r'(^```[^\n]*\n.*?^```[ \t]*$)', re.M | re.S)


def data(name):
    return json.loads((ROOT / 'docs' / name).read_text())


def relative(page, destination):
    return posixpath.relpath(destination, posixpath.dirname(page) or '.')


def directives(text):
    """The directives of a page, ignoring any inside fenced code."""
    return DIRECTIVE.findall(''.join(FENCE.split(text)[::2]))


def _example_bar(key, page):
    """The header line of an example: its file name and a download link."""
    source = relative(page, 'downloads/' + key)
    return (f'<div class="example-bar" markdown="span"><span class="example-file">{posixpath.basename(key)}</span> '
            f'[Download]({source}){{ .example-download }}</div>')


def language_tabs(mojo, python, ids, default='mojo'):
    """Both labeled panels remain readable until JavaScript enhances their controls."""
    ident = f'language-{next(ids)}'
    buttons, panels = [], []
    for language, label, body in (('mojo', 'Mojo', mojo), ('python', 'Python', python)):
        panel = f'{ident}-{language}'
        buttons.append(f'<button type="button" id="{panel}-tab" data-language="{language}" '
                       f'aria-controls="{panel}">{label}</button>')
        panels.append(f'<div id="{panel}" class="language-panel" data-language="{language}" '
                      f'aria-labelledby="{panel}-tab" markdown="1">\n'
                      f'<p class="language-label">{label}</p>\n\n{body}\n\n</div>')
    return (f'<div class="language-tabs" data-default-language="{default}" markdown="1">\n'
            f'<div class="language-tablist" aria-label="Code language" hidden>{"".join(buttons)}</div>\n\n'
            + '\n\n'.join(panels) + '\n\n</div>\n')


def example_pair(key):
    """An existing maintained port; no automatic code translation."""
    if key.startswith('docs/examples/python/') and key.endswith('.py'):
        mojo = 'docs/examples/' + key[len('docs/examples/python/'):].removesuffix('.py') + '.mojo'
        return mojo, key
    if key.startswith('docs/examples/') and key.endswith('.mojo'):
        python = 'docs/examples/python/' + key[len('docs/examples/'):].removesuffix('.mojo') + '.py'
        if (ROOT / python).is_file(): return key, python
    return None


def example_markdown(key, page, ids=None):
    ids = count(1) if ids is None else ids
    pair = example_pair(key)
    if pair and all(k in data('examples.json')['examples'] for k in pair):
        return language_tabs(*(_example_markdown(k, page) for k in pair), ids,
                             default='python' if key.endswith('.py') else 'mojo')
    return _example_markdown(key, page)


def _example_markdown(key, page):
    """A complete program as one unit: its file, the code, how to run it and what it prints."""
    spec = data('examples.json')['examples'][key]
    code = (ROOT / key).read_text().rstrip()
    language, command = _language(key)
    return (f'<div class="example" markdown="1">\n{_example_bar(key, page)}\n\n'
            f'```{language}\n{code}\n```\n\n'
            f'<div class="example-run" markdown="1"><span class="example-label">Run from the repository root</span> '
            f'`{command}`</div>\n\n'
            f'<div class="example-output" markdown="1"><span class="example-label">Output</span>\n\n'
            f'```text\n{spec["stdout"].rstrip()}\n```\n\n</div>\n</div>\n')


_MOJO_CLIENT_IMPORT = re.compile(r'^from (\S+) import \(?((?:[^()\n]|\n(?=\s))*?)\)?\s*$', re.M)
_MOJO_CLIENT_NAMES = None


def _mojo_client_names():
    """Public names exported by the thin Mojo client (`bindings/mojo_client/judgment`)."""
    global _MOJO_CLIENT_NAMES
    if _MOJO_CLIENT_NAMES is None:
        text = (ROOT / 'bindings/mojo_client/judgment/__init__.mojo').read_text()
        blocks = re.findall(r'import \(([^)]*)\)', text) + re.findall(r'import ([^(\n]+)\n', text)
        _MOJO_CLIENT_NAMES = {n.strip() for block in blocks for n in block.replace('\n', ' ').split(',') if n.strip()}
    return _MOJO_CLIENT_NAMES


def _uses_prebuilt_mojo_client(path, seen=None):
    """Return `(uses_client, needs_include)` for a Mojo example against `bindings/mojo_client`."""
    seen = set() if seen is None else seen
    if path in seen:
        return True, False
    seen.add(path)
    names = _mojo_client_names()
    needs_include = False
    for module, raw in _MOJO_CLIENT_IMPORT.findall(path.read_text()):
        items = [n.strip() for n in raw.replace('\n', ' ').split(',') if n.strip()]
        top = module.split('.')[0]
        if top == 'std':
            continue
        if top == 'judgment':
            if module != 'judgment' or not set(items) <= names:
                return False, False
            continue
        sibling = path.parent / f'{top}.mojo'
        if sibling.is_file():
            ok, _ = _uses_prebuilt_mojo_client(sibling, seen)
            if not ok:
                return False, False
            needs_include = True
            continue
        return False, False
    return True, needs_include


def _language(key):
    """The code fence and the run command of an example: Mojo (prebuilt core when portable), or Python."""
    if key.endswith('.py'):
        return 'python', f'PYTHONPATH=bindings/python:{posixpath.dirname(key)} pixi run python {key}'
    uses_client, needs_include = _uses_prebuilt_mojo_client(ROOT / key)
    if uses_client:
        if needs_include:
            return 'mojo', f'pixi run core-run {key} --include {posixpath.dirname(key)}'
        return 'mojo', f'pixi run core-run {key}'
    return 'mojo', f'pixi run mojo run -I src {key}'


def source_markdown(key, page, ids=None):
    ids = count(1) if ids is None else ids
    pair = example_pair(key)
    if pair:
        return language_tabs(*(_source_markdown(k, page) for k in pair), ids,
                             default='python' if key.endswith('.py') else 'mojo')
    return _source_markdown(key, page)


def _source_markdown(key, page):
    """Show a maintained example file that is not run on its own."""
    code = (ROOT / key).read_text().rstrip()
    language = _language(key)[0]
    return f'<div class="example" markdown="1">\n{_example_bar(key, page)}\n\n```{language}\n{code}\n```\n\n</div>\n'


def _api_target(value):
    """The file and the declaration an `api` directive names."""
    parts = value.split()
    assert len(parts) == 2, f'An api directive names a file and a declaration: {value}'
    return parts[0], parts[1]


def _sections_markdown(doc):
    """A docstring as Markdown: its prose, then its sections as lists."""
    from mojo_api import split_doc
    prose, sections = split_doc(doc)
    out = [prose] if prose else []
    labels = dict(Args='Arguments', Parameters='Parameters', Returns='Returns', Raises='Raises')
    for name in ('Parameters', 'Args', 'Returns', 'Raises'):
        if name not in sections:
            continue
        entries = sections[name]
        if len(entries) == 1 and not entries[0][0]:
            out.append(f'**{labels[name]}.** {entries[0][1]}')
            continue
        lines = [f'**{labels[name]}.**', '']
        for key, text in entries:
            lines.append(f'- `{key}`: {text}' if key else f'- {text}')
        out.append('\n'.join(lines))
    return '\n\n'.join(out)


def api_markdown(value, page, ids=None):
    """A public declaration: its signature and docstring, and, for a struct, each public member."""
    from mojo_api import find
    from docs_python_api import python_api
    ids = count(1) if ids is None else ids
    path, name = _api_target(value)
    item = find(ROOT / path, name)
    assert item is not None, f'api directive names no public declaration: {value}'
    api = python_api()
    python_name = api.name(path, item)
    mojo = f'```text\n{item.signature}\n```'
    fields = [m for m in item.members if m.kind == 'var']
    if fields:
        table = ['| Field | Type | Description |', '|---|---|---|']
        for m in fields:
            sig = m.signature.split(':', 1)[1].strip() if ':' in m.signature else ''
            table.append(f'| `{m.name}` | `{sig}` | {" ".join(m.doc.split())} |')
        mojo += '\n\n' + '\n'.join(table)
    if python_name:
        if item.kind == 'def':
            python = _python_signature(api.call(path, None, item))
        else:
            python = f'```python\nfrom judgment import {python_name}\n```'
            constructor = api.constructor(python_name)
            if constructor:
                python += f'\n\nPython constructor:\n\n```python\n{constructor}\n```'
            visible_fields = api.fields(python_name)
            exposed = [m for m in fields if m.name in visible_fields]
            if exposed:
                python += '\n\n| Field | Description |\n|---|---|\n'
                python += '\n'.join(f'| `{m.name}` | {" ".join(m.doc.split())} |' for m in exposed)
            if api.abi['types'].get(python_name, {}).get('variant') == 'store':
                python += '\n\nRequires the Python core built with Store support.'
        signature = language_tabs(mojo, python, ids)
    else:
        signature = mojo
    out = [f'### `{item.name}`', '', signature, '', _sections_markdown(item.doc), '',
           f'<p class="api-source">Defined in <code>{escape(path)}</code>.</p>', '']
    for m in item.members:
        if m.kind == 'var':
            continue
        signature = f'```text\n{m.signature}\n```'
        if python_name:
            signature = language_tabs(signature, _python_signature(api.call(path, python_name, m)), ids)
        out += [f'#### `{item.name}.{m.name}`', '', signature, '', _sections_markdown(m.doc), '']
    return '\n'.join(out) + '\n'


def _python_signature(result):
    if result is None:
        return '<p class="language-unavailable">This overload is available only in Mojo; it is not exposed by the Python client.</p>'
    signature, notes = result
    return (f'```python\n{signature}\n```' if signature else '') + ''.join('\n\n' + note for note in notes)


def render_markdown(text, page):
    ids = count(1)
    def replace(match):
        kind, value = match.groups()
        if kind == 'example':
            return example_markdown(value, page, ids)
        if kind == 'api':
            return api_markdown(value, page, ids)
        return source_markdown(value, page, ids)
    return ''.join(part if index % 2 else DIRECTIVE.sub(replace, part)
                   for index, part in enumerate(FENCE.split(text)))


def audit_docs():
    import sys
    sys.path.insert(0, str(ROOT / 'scripts'))
    from mojo_api import find
    examples = set()
    documented = set()
    pages = sorted(CONTENT.rglob('*.md'))
    for page in pages:
        text = page.read_text()
        assert text.startswith('# '), f'Missing page title: {page}'
        # Executable Mojo comes from maintained files, never drifting copies.
        assert not re.search(r'^```mojo\s*$', text, re.M), f'Use an example directive: {page}'
        for kind, value in directives(text):
            if kind == 'example':
                examples.add(value)
                pair = example_pair(value)
                if pair:
                    examples.update(pair)
            elif kind == 'api':
                path, name = _api_target(value)
                item = find(ROOT / path, name)
                assert item is not None, f'api directive names no public declaration: {page}: {value}'
                assert item.doc, f'Public declaration without a docstring: {value}'
                for m in item.members:
                    assert m.doc, f'Public member without a docstring: {value}.{m.name}'
                documented.add((path, name))
            else:
                path = ROOT / value
                assert path.is_file() and path.suffix in ('.mojo', '.py') and path.is_relative_to(EXAMPLES), \
                    f'Source directive must name a file in docs/examples: {page}: {value}'
    for package in present():
        entry = scan((ROOT / 'src' / package / '__init__.mojo').read_text())
        aliases = {alias: name for imp in entry.imports for name, alias in imp.names if alias}
        for name, path in exports(package).items():
            assert (path, aliases.get(name, name)) in documented, \
                f'Exported name without an api directive: {package}.{name} ({path})'
    manifest = data('examples.json')['examples']
    assert examples == set(manifest), 'Unused or missing executable example'
    for name, spec in manifest.items():
        assert (ROOT / name).is_file() and (name.endswith('.mojo') or name.startswith('docs/examples/python/')
                                            and name.endswith('.py')), f'Missing example: {name}'
        assert isinstance(spec['stdout'], str) and spec['stdout'].endswith('\n'), f'Bad expected output: {name}'
        if name.startswith('docs/examples/python/'):
            twin = 'docs/examples/' + name[len('docs/examples/python/'):].removesuffix('.py') + '.mojo'
            assert twin in manifest, f'A Python port needs its Mojo example in the manifest: {name} ({twin})'
            assert manifest[twin]['stdout'] == spec['stdout'], \
                f'A Python port must print what its Mojo example prints: {name}'
    return dict(pages=len(pages), examples=len(examples), api=len(documented))
