"""Fix mechanically what the text checks of `leanstyle` refuse, where a machine safely can.

Two refusals are fixed: a line over 100 columns, which is wrapped, and a missing copyright
header, which is added. Nothing else is: a module docstring has to say something, and a file
over 1,500 lines has to be split by someone who knows where.

Wrapping changes white space only, and that is checked: the line's characters other than white
space are the same before and after, in the same order (a trailing comment may move above its
line). Lean reads columns, so a break is made only where the continuation is read as it was on
one line:

- inside brackets, where Lean ignores columns;
- right after a `by` or `:=`, where the rest becomes an ordinary indented block;
- outside brackets, only before the first `by`, `do`, `calc`, `match`, `with` or `=>` of the
  line, since after one of those a continuation must stay to the right of where that block
  started, which a wrapped line can't do.

A line with no such place is left alone and reported. The fix is text: build the modules it
changes before relying on it.
"""
from __future__ import annotations

import re
from pathlib import Path

import leanstyle

LIMIT = leanstyle.MAX_COLUMNS
OPENING, CLOSING = "([{⟨⦃", ")]}⟩⦄"
SAVERS = ("by", "do", "calc", "match", "with", "=>")
# A `by` block's tactics move to the next line as they are, so a break right after it is safe.
BLOCK_OPENERS = ("by", ":=", "=>")
AFTER = (",", ":=", "by", "→", "∧", "∨", "↔", "=", "≤", "<", "≥", ">", "≠", "+", "*", "∘", "=>",
         "↦", "∈", "⊆", "•", "-", "/", "<|", "$", ";", "<;>")
WORD = re.compile(r"[^\s()\[\]{}⟨⟩⦃⦄,]+|[()\[\]{}⟨⟩⦃⦄,]")
HEADER_TEXT = """/-
Copyright (c) {year} Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
"""


def same_characters(old: str, new: list[str]) -> bool:
    return "".join(old.split()) == "".join("".join(new).split())


def wrap_text(line: str, lead: str) -> list[str] | None:
    """Wrap a line of a comment or docstring at a space, never inside `code` or $mathematics$.
    `lead` starts each continuation line."""
    out, rest = [], line
    while len(rest) > LIMIT:
        inside = False
        best = -1
        start = len(rest) - len(rest.lstrip())
        for i, char in enumerate(rest[:LIMIT + 1]):
            if char in "`$":
                inside = not inside
            elif char == " " and not inside and i > start + len(lead.strip()) and rest[i + 1:i + 2] != " ":
                if i <= LIMIT and rest[:i].strip() not in ("-", "*", "--", "/--", "/-!", "/-"):
                    best = i
        if best < 0:
            return None
        out.append(rest[:best].rstrip())
        rest = lead + rest[best + 1:].lstrip()
        if not rest.strip():
            return None
    out.append(rest)
    return out


def wrap_code(text: str, code: str, cont: str, floor: int | None = None, depth: int = 0) -> list[str] | None:
    """Wrap one line of Lean. `code` is `text` with strings blanked, `cont` starts a continuation
    line, and `floor`, if set, is the bracket depth a break must be deeper than, because a block
    that reads columns is open at that depth."""
    if len(text) <= LIMIT:
        return [text]
    indent = len(text) - len(text.lstrip())
    first = indent
    while text[first:first + 2] in ("· ", ". "):  # Never part a bullet from its tactic.
        first += 2
    tokens = [(m.start(), m.group()) for m in WORD.finditer(code)]
    best = None  # (score, position, block opener?, depth there, floor there)
    here, limit = depth, floor
    norms = 0  # Inside `‖ … ‖`, which Lean doesn't read as a bracket: a poor place to break.
    for k, (at, token) in enumerate(tokens):
        norms += token.count("‖")
        if token in OPENING:
            here += 1
        elif token in CLOSING:
            here -= 1
            if limit is not None and here < limit:
                limit = floor  # The bracket that held the block has closed, and the block with it.
        end = at + len(token)
        last = k + 1 == len(tokens)
        if not last and tokens[k + 1][0] > end and at >= first:
            following = tokens[k + 1][1]
            opener = token in BLOCK_OPENERS and not (token == ":=" and following == "by")
            allowed = limit is None or here > limit or token in ("by", "=>")
            if token == ":=" and following == "by":
                allowed = False  # Keep `:= by` together, and break after the `by`.
            if allowed and end <= LIMIT and end > first + 1 and text[end:].strip():
                rest_fits = len(cont) + len(text[end:].strip()) <= LIMIT
                top = here == depth
                score = (-(here - depth) * 25 + (10 if token in AFTER else 0)
                         + (6 if opener and top else -15 if token in ("by", "=>") else 0)
                         - (12 if norms % 2 else 0) + (8 if rest_fits else 0) + end * 0.2)
                if best is None or score > best[0]:
                    best = (score, end, token in ("by", "=>") and (limit is None or here <= limit
                                                                   or top), here, limit)
        if token in SAVERS and not last and limit is None:
            limit = here  # From here on, only deeper breaks.
    if best is None:
        return None
    _, end, after_by, there, there_limit = best
    head, tail = text[:end].rstrip(), text[end:].strip()
    if after_by:  # The tactics become a block of their own, one step in from the line.
        lead = " " * (indent + 2)
        rest = wrap_code(lead + tail, lead + code[end:].strip(), " " * (indent + 6))
    else:
        rest = wrap_code(cont + tail, cont + code[end:].strip(), cont, there_limit, there)
    return None if rest is None else [head] + rest


def fix_line(text: str, code: str, in_comment: bool) -> list[str] | None:
    """The lines that replace an over-long line, or None if there is no safe place to break."""
    indent = " " * (len(text) - len(text.lstrip()))
    if in_comment:
        stripped = text.lstrip()
        if stripped.startswith("--"):
            new = wrap_text(text, indent + "-- ")
        else:
            item = re.match(r"(?:[-*]|\d+\.)\s+", stripped)
            new = wrap_text(text, indent + " " * (len(item.group()) if item else 0))
        return new if new and same_characters(text.replace("--", ""), [n.replace("--", "") for n in new]) else None
    comment = ""
    kept = text
    bare = code.rstrip()
    if len(bare) < len(text.rstrip()) and text[len(bare):].lstrip().startswith("--"):
        comment, kept = text[len(bare):].strip(), text[:len(bare)]
        code = bare
    new = wrap_code(kept, code[:len(kept)], indent + "    ")
    if new is None or any(len(line) > LIMIT for line in new):
        return None
    if not same_characters(kept, new):
        return None
    if comment:
        above = fix_line(indent + comment, " " * len(indent + comment), True) if len(indent + comment) > LIMIT \
            else [indent + comment]
        if above is None:
            return None
        new = above + new
    return new


def blanked(text: str) -> tuple[list[str], list[bool]]:
    """Each line with its string literals blanked, and whether the line is wholly comment."""
    code, spans = leanstyle.code_of(text)
    strings_only = list(text)
    for start, end, *_ in leanstyle.scan(text)[1]:
        for k in range(start, end):
            if strings_only[k] != "\n":
                strings_only[k] = " "
    # `code` blanks comments too: a line that is blank there but not in the file is a comment.
    lines, plain = text.split("\n"), code.split("\n")
    return "".join(strings_only).split("\n"), [bool(l.strip()) and not p.strip() for l, p in zip(lines, plain)]


def fix_text(text: str, wanted=None, year: int = 2026, header: bool = True) -> tuple[str, list[str], list[str]]:
    """`text` with its over-long lines wrapped and its header added, what was fixed, and what
    couldn't be. `wanted(line)` says whether a long line is to be fixed: by default, every one."""
    fixed: list[str] = []
    left: list[str] = []
    lines = text.split("\n")
    no_strings, in_comment = blanked(text)
    # Trailing comments are blanked for the code wrapper, and kept by position.
    code_only = leanstyle.code_of(text)[0].split("\n")
    out: list[str] = []
    for number, line in enumerate(lines, 1):
        if len(line) <= LIMIT or "http" in line or (wanted and not wanted(line)):
            out.append(line)
            continue
        new = fix_line(line, line if in_comment[number - 1] else code_only[number - 1], in_comment[number - 1])
        if new is None:
            left.append(f"{number}: the line has {len(line)} columns and no safe place to break")
            out.append(line)
        else:
            fixed.append(f"{number}: wrapped into {len(new)} lines")
            out += new
    result = "\n".join(out)
    if header and not leanstyle.HEADER.match(result) and not result.startswith("/-"):
        result = HEADER_TEXT.format(year=year) + result
        fixed.insert(0, "1: added the copyright header")
    return result, fixed, left


def fix_files(root: Path, files: list[str], base_text=None, write: bool = True,
              year: int = 2026) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    """Fix the Lean files among `files`. With `base_text(rel)`, the file's text where the branch
    started, only what the branch added is fixed, as only that is refused. Returns what was fixed
    and what was left, by file."""
    fixed: dict[str, list[str]] = {}
    left: dict[str, list[str]] = {}
    for rel in files:
        if not leanstyle.lean_file(root, rel):
            continue
        path = root / rel
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        old = base_text(rel) if base_text else None
        had = {line.rstrip() for line in old.split("\n")} if old else set()
        wanted = (lambda line: line.rstrip() not in had) if old else None
        header = not (old and not leanstyle.HEADER.match(old))  # A missing header it already lacked is the backlog's.
        new, done, kept = fix_text(text, wanted, year, header)
        if done:
            fixed[rel] = done
            if write:
                path.write_text(new, encoding="utf-8")
        if kept:
            left[rel] = kept
    return fixed, left
