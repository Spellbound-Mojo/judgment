"""Shared lexical inventory of Mojo sources, independent of architecture policy.

Python's tokenizer recognizes Mojo's strings, comments, brackets and indentation;
we retain Mojo tokens (including transfer operators) without parsing its types.
Consumers decide which imports, bindings or declarations are permitted.
"""
from dataclasses import dataclass
from functools import lru_cache
import io
import tokenize


@dataclass(frozen=True)
class Import:
    module: str
    names: tuple  # (name, alias), empty for a plain import
    alias: str
    line: int
    scope: int
    statement: int

    @property
    def bindings(self):
        return tuple(alias or name for name, alias in self.names) if self.names else (self.alias or self.module.split('.')[0],)


@dataclass(frozen=True)
class Statement:
    tokens: tuple
    scope: int

    @property
    def words(self):
        return tuple(t.string for t in self.tokens)

    @property
    def line(self):
        return self.tokens[0].start[0]

    @property
    def end_line(self):
        return self.tokens[-1].end[0]


@dataclass(frozen=True)
class Scope:
    parent: int
    kind: str
    statement: int


@dataclass(frozen=True)
class Declaration:
    kind: str
    name: str
    statement: int


@dataclass(frozen=True)
class Source:
    text: str
    tokens: tuple
    statements: tuple
    scopes: tuple
    imports: tuple
    declarations: tuple
    lines: tuple

    def module_scope(self, scope):
        while scope:
            if self.scopes[scope].kind in ('def', 'struct', 'trait'):
                return False
            scope = self.scopes[scope].parent
        return True

    def _bindings(self, unconditional):
        names = {d.name for d in self.declarations if (self.statements[d.statement].scope == 0 if unconditional else self.module_scope(self.statements[d.statement].scope))}
        for imp in self.imports:
            stmt = self.statements[imp.statement]
            module = imp.scope == 0 if unconditional else self.module_scope(imp.scope)
            if module and stmt.words[:1] in (('from',), ('import',)):
                names.update(imp.bindings)
        return names

    @property
    def bindings(self):
        return self._bindings(False)

    @property
    def unconditional_bindings(self):
        return self._bindings(True)

    def spelling(self, statement):
        """Original statement spelling, without a trailing comment or separator."""
        first, last = statement.tokens[0].start, statement.tokens[-1].end
        selected = list(self.lines[first[0] - 1:last[0]])
        selected[-1] = selected[-1][:last[1]]
        selected[0] = selected[0][first[1]:]
        return ''.join(selected)


def _names(tokens):
    groups, group = [], []
    for token in tokens:
        if token.string in ('(', ')'):
            continue
        if token.string == ',':
            if group:
                groups.append(group)
            group = []
        else:
            group.append(token.string)
    if group:
        groups.append(group)
    result = []
    for words in groups:
        if 'as' in words:
            at = words.index('as')
            result.append((''.join(words[:at]), ''.join(words[at + 1:])))
        else:
            result.append((''.join(words), ''))
    return tuple(result)


@lru_cache(maxsize=256)
def scan(text):
    """Tokenize once, retaining logical statements, scopes and source locations.

    Invalid lexical input raises TokenError/IndentationError; callers must report
    it or use a conservative dependency fallback, never assume an empty file.
    """
    tokens = tuple(tokenize.generate_tokens(io.StringIO(text).readline))
    lines = text.splitlines(keepends=True)
    for token in tokens:
        if token.type == tokenize.COMMENT:
            row, column = token.start
            lines[row - 1] = lines[row - 1][:column] + "\n"
    statements, scopes, current, stack = [], [Scope(-1, 'module', -1)], [], [0]
    depth = 0
    inline = set()
    for token in tokens:
        if token.type == tokenize.INDENT:
            previous = len(statements) - 1
            words = statements[previous].words if previous >= 0 else ()
            kind = words[0] if words and words[0] in ('struct', 'def', 'trait') else 'block'
            scopes.append(Scope(stack[-1], kind, previous))
            stack.append(len(scopes) - 1)
        elif token.type == tokenize.DEDENT:
            stack.pop()
        elif token.type in (tokenize.NEWLINE, tokenize.ENDMARKER) or (token.string == ';' and depth == 0):
            if current:
                statements.append(Statement(tuple(current), stack[-1]))
                current = []
            if token.type in (tokenize.NEWLINE, tokenize.ENDMARKER):
                while stack[-1] in inline:
                    stack.pop()
        elif token.type not in (tokenize.COMMENT, tokenize.NL, tokenize.ENCODING):
            if token.type == tokenize.ERRORTOKEN and token.string.isspace():
                continue
            if depth == 0 and current and current[-1].string == ':' and (current[0].string in ('def', 'struct', 'trait', 'if', 'elif', 'else', 'for', 'while', 'with', 'try', 'except', 'finally') or (len(current) > 1 and current[0].string == 'comptime' and current[1].string in ('if', 'for', 'while'))):
                statements.append(Statement(tuple(current), stack[-1]))
                kind = current[0].string if current[0].string in ('def', 'struct', 'trait') else 'block'
                scopes.append(Scope(stack[-1], kind, len(statements) - 1))
                stack.append(len(scopes) - 1)
                inline.add(stack[-1])
                current = []
            current.append(token)
            if token.type == tokenize.OP:
                depth += int(token.string in ('(', '[', '{')) - int(token.string in (')', ']', '}'))
    imports, declarations = [], []
    for index, stmt in enumerate(statements):
        words = stmt.words
        if len(words) >= 2 and words[0] in ('struct', 'def', 'trait', 'comptime', 'var', 'ref', 'alias') and stmt.tokens[1].type == tokenize.NAME and words[1] not in ('if', 'for', 'while', 'assert'):
            declarations.append(Declaration(words[0], words[1], index))
        # Imports can also follow an inline block header.
        for i, token in enumerate(stmt.tokens):
            if token.type != tokenize.NAME or token.string not in ('from', 'import'):
                continue
            if token.string == 'from':
                if 'import' not in words[i + 1:]:
                    raise tokenize.TokenError('incomplete from import', token.start)
                at = words.index('import', i + 1)
                imports.append(Import(''.join(words[i + 1:at]), _names(stmt.tokens[at + 1:]), '', token.start[0], stmt.scope, index))
            else:
                imports.extend(Import(module, (), alias, token.start[0], stmt.scope, index) for module, alias in _names(stmt.tokens[i + 1:]))
            break
    return Source(text, tokens, tuple(statements), tuple(scopes), tuple(imports), tuple(declarations), tuple(lines))


def import_source(text):
    """Canonical import spelling for legacy text consumers."""
    lines = []
    for imp in scan(text).imports:
        if imp.names:
            names = ', '.join(n + (' as ' + a if a else '') for n, a in imp.names)
            lines.append(f'from {imp.module} import {names}')
        else:
            lines.append('import ' + imp.module + (' as ' + imp.alias if imp.alias else ''))
    return '\n'.join(lines) + '\n'


def module_name(path, source_root):
    """Absolute source module name, including package entry points."""
    parts = list(path.relative_to(source_root).with_suffix('').parts)
    if parts[-1] == '__init__':
        parts.pop()
    return '.'.join(parts)


def resolve(module, path, source_root):
    """Resolve relative dots within a source root, or None for an escape."""
    if not module.startswith('.'):
        return module
    dots = len(module) - len(module.lstrip('.'))
    parent = path.relative_to(source_root).parent.parts
    if dots > len(parent):
        return None
    return '.'.join((*parent[:len(parent) - dots + 1], *module[dots:].split('.'))).rstrip('.')
