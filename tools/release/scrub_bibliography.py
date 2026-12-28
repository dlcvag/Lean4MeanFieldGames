#!/usr/bin/env python3
"""Scrub a BibTeX file for the public release (owner's decision D3).

Removes the `abstract`, `furthernotes`, `local-url` and `priority` fields and the
catalog-timestamp fields (`added-at`, `date-added`, `date-modified`, `posted-at`,
`timestamp`) from every entry. `priority` was added by the owner's decision of
9 December 2026.
Every entry, every key and every other field stays byte-for-byte unchanged: only the
text of a removed field, with its line, is deleted. If the removed field was the last
of its entry, the comma after the previous field stays, which BibTeX accepts.

    python3 tools/release/scrub_bibliography.py --check [files...]   # report counts, write nothing
    python3 tools/release/scrub_bibliography.py [files...]           # rewrite in place

With no files, every `bibliography/*.bib` is processed. `--fields a,b` replaces the
default list. Standard library only.
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter
from pathlib import Path

DEFAULT_FIELDS = (
    "abstract",
    "furthernotes",
    "local-url",
    "priority",
    "added-at",
    "date-added",
    "date-modified",
    "posted-at",
    "timestamp",
)

_NON_ENTRY = {"comment", "string", "preamble"}


class BibError(ValueError):
    pass


def _skip_ws(s: str, i: int) -> int:
    while i < len(s) and s[i].isspace():
        i += 1
    return i


def _skip_braced(s: str, i: int) -> int:
    """`s[i]` is an opening brace; return the index just after its match."""
    depth = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise BibError("unbalanced braces")


def _skip_quoted(s: str, i: int) -> int:
    """`s[i]` is an opening quote; a quote closes it only at brace depth 0."""
    depth = 0
    i += 1
    n = len(s)
    while i < n:
        c = s[i]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        elif c == '"' and depth == 0:
            return i + 1
        i += 1
    raise BibError("unterminated quoted value")


def _skip_value(s: str, i: int) -> int:
    """Skip a field value: pieces joined by `#`, each braced, quoted or bare."""
    n = len(s)
    while True:
        i = _skip_ws(s, i)
        if i >= n:
            raise BibError("value expected")
        if s[i] == "{":
            i = _skip_braced(s, i)
        elif s[i] == '"':
            i = _skip_quoted(s, i)
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in ",#}){":
                j += 1
            if j == i:
                raise BibError("value expected")
            i = j
        k = _skip_ws(s, i)
        if k < n and s[k] == "#":
            i = k + 1
            continue
        return i


def scrub(text: str, fields=DEFAULT_FIELDS):
    """Return (new_text, Counter of removed field names)."""
    fields = {f.lower() for f in fields}
    removed: Counter = Counter()
    out: list[str] = []
    n = len(text)
    pos = 0  # start of text not yet emitted
    i = 0
    while i < n:
        at = text.find("@", i)
        if at < 0:
            break
        # An entry starts with '@' as the first non-blank character of its line.
        ls = text.rfind("\n", 0, at) + 1
        if text[ls:at].strip():
            i = at + 1
            continue
        j = at + 1
        while j < n and (text[j].isalpha()):
            j += 1
        etype = text[at + 1 : j].lower()
        j = _skip_ws(text, j)
        if j >= n or text[j] not in "{(":
            i = at + 1
            continue
        opener = text[j]
        closer = "}" if opener == "{" else ")"
        if etype in _NON_ENTRY:
            if opener == "{":
                i = _skip_braced(text, j)
            else:
                k = text.find(")", j)
                i = n if k < 0 else k + 1
            continue
        # Regular entry: key, then fields.
        k = j + 1
        while k < n and text[k] != ",":
            if text[k] == closer:
                break
            k += 1
        if k >= n:
            raise BibError(f"unterminated entry at offset {at}")
        if text[k] == closer:  # entry with a key and no fields
            i = k + 1
            continue
        k += 1
        while True:
            k = _skip_ws(text, k)
            if k >= n:
                raise BibError(f"unterminated entry at offset {at}")
            if text[k] == closer:
                k += 1
                break
            fs = k
            while k < n and text[k] not in "=,{}()" and not text[k].isspace():
                k += 1
            name = text[fs:k].lower()
            k = _skip_ws(text, k)
            if k >= n or text[k] != "=":
                raise BibError(f"field '{name}' without '=' at offset {fs}")
            k = _skip_value(text, k + 1)
            fe = k
            k2 = _skip_ws(text, k)
            if k2 < n and text[k2] == ",":
                fe = k2 + 1
                k = fe
            if name in fields:
                start = fs
                end = fe
                ls2 = text.rfind("\n", 0, fs) + 1
                if not text[ls2:fs].strip():
                    start = ls2
                    e = end
                    while e < n and text[e] in " \t":
                        e += 1
                    if e < n and text[e] == "\r":
                        e += 1
                    if e < n and text[e] == "\n":
                        end = e + 1
                    elif e >= n:
                        end = e
                else:
                    while end < n and text[end] in " \t":
                        end += 1
                out.append(text[pos:start])
                pos = end
                removed[name] += 1
        i = k
    out.append(text[pos:])
    return "".join(out), removed


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*", type=Path)
    ap.add_argument("--check", action="store_true", help="report counts and write nothing; exit 1 if anything would change")
    ap.add_argument("--fields", help="comma-separated field names to remove, replacing the default list")
    args = ap.parse_args(argv)
    fields = tuple(f.strip() for f in args.fields.split(",")) if args.fields else DEFAULT_FIELDS
    files = args.files or sorted((Path(__file__).resolve().parents[2] / "bibliography").glob("*.bib"))
    changed = False
    for path in files:
        with open(path, encoding="utf-8", newline="") as fh:
            old = fh.read()
        new, removed = scrub(old, fields)
        total = sum(removed.values())
        print(f"{path}: {total} field(s) {'would be ' if args.check else ''}removed")
        for name in fields:
            if removed[name.lower()]:
                print(f"  {name}: {removed[name.lower()]}")
        if new != old:
            changed = True
            if not args.check:
                with open(path, "w", encoding="utf-8", newline="") as fh:
                    fh.write(new)
    return 1 if (args.check and changed) else 0


if __name__ == "__main__":
    sys.exit(main())
