"""Read the public API of Mojo sources: structs, traits, functions, and constants, with their docstrings.

The documentation's `api` directive (docs_contract.py) renders reference
pages from what this module reads. It understands the subset of Mojo that
the packages use: top-level `struct`, `trait`, `def`, and `comptime` declarations,
preceded by decorators; inside a struct or trait, `var` fields, `comptime` members,
and `def` methods; and a docstring right after each declaration, in the
Google style of the sources (a summary, paragraphs, and `Args:`,
`Parameters:`, `Returns:`, and `Raises:` sections). Names that start with
`_` are private, and so are dunder methods other than `__init__`.
"""
from dataclasses import dataclass, field
from pathlib import Path
import re
import textwrap
import tokenize

from mojo_source import scan

SECTIONS = ('Args', 'Parameters', 'Returns', 'Raises')


@dataclass
class Item:
    """A declaration and its docstring."""

    kind: str
    name: str
    signature: str
    doc: str
    line: int
    members: list = field(default_factory=list)


def _docstring(statement):
    """Read a standalone triple-quoted string token."""
    if statement is None or len(statement.tokens) != 1 or statement.tokens[0].type != tokenize.STRING:
        return ''
    text = statement.tokens[0].string.lstrip('rRuUbBfF')
    if len(text) < 6 or text[0] not in (chr(34), chr(39)) or text[:3] != text[0] * 3:
        return ''
    lines = text[3:-3].splitlines()
    return (lines[0] + '\n' + textwrap.dedent('\n'.join(lines[1:]))).strip() if lines else ''


def _public(name):
    """Whether a name is part of the public API."""
    if name == '__init__':
        return True
    return not name.startswith('_')


def parse(path):
    """The module docstring and the public top-level items of a Mojo source file."""
    source = scan(Path(path).read_text())
    statements = source.statements
    module_doc = _docstring(statements[0] if statements else None)
    items, containers = [], {}
    for decl in source.declarations:
        stmt = statements[decl.statement]
        scope = source.scopes[stmt.scope]
        if decl.kind not in ('struct', 'trait', 'def', 'comptime', 'var') or not _public(decl.name):
            continue
        parent = containers.get(scope.statement) if scope.kind in ('struct', 'trait') else None
        if stmt.scope != 0 and parent is None:
            continue
        if stmt.scope == 0 and decl.kind == 'var':
            continue
        signature = ' '.join(source.spelling(stmt).splitlines()).strip()
        if decl.kind in ('struct', 'trait', 'def'):
            signature = re.sub(r'\s+', ' ', signature.removesuffix(':').rstrip()).replace('( ', '(').replace(' )', ')').replace(', )', ')')
        decorators = []
        previous = decl.statement - 1
        while previous >= 0 and statements[previous].scope == stmt.scope and statements[previous].words[:1] == ('@',):
            decorators.insert(0, source.spelling(statements[previous]))
            previous -= 1
        next_stmt = statements[decl.statement + 1] if decl.statement + 1 < len(statements) else None
        doc = _docstring(next_stmt)
        item = Item(decl.kind, decl.name, '\n'.join(decorators + [signature]), doc, stmt.line)
        if parent is None:
            items.append(item)
        else:
            parent.members.append(item)
        if decl.kind in ('struct', 'trait'):
            containers[decl.statement] = item
    return module_doc, items


def find(path, name):
    """A public top-level item of a file, by name."""
    for item in parse(path)[1]:
        if item.name == name:
            return item
    return None


def split_doc(doc):
    """Split a docstring into its prose and its sections, each a list of (name, text) entries or one text."""
    prose = []
    sections = {}
    section = None
    for line in doc.splitlines():
        head = line.strip().rstrip(':')
        if line.strip().endswith(':') and head in SECTIONS and not line.startswith(' '):
            section = head
            sections[section] = []
            continue
        if section is None:
            prose.append(line)
        else:
            sections[section].append(line)
    out = {}
    for name, body in sections.items():
        entries = []
        for line in body:
            if not line.strip():
                continue
            if line.startswith('    ') and not line.startswith('        '):
                text = line.strip()
                m = re.match(r'([A-Za-z_][A-Za-z0-9_]*|\*?[a-z_]+):\s*(.*)', text)
                if m and name in ('Args', 'Parameters'):
                    entries.append([m[1], m[2]])
                elif m and name == 'Raises' and m[1][0].isupper():
                    entries.append([m[1], m[2]])
                elif entries:
                    entries[-1][1] += ' ' + text
                else:
                    entries.append(['', text])
            elif entries:
                entries[-1][1] += ' ' + line.strip()
            else:
                entries.append(['', line.strip()])
        out[name] = entries
    return '\n'.join(prose).strip(), out
