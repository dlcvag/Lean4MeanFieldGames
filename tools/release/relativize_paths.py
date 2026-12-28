#!/usr/bin/env python3
"""Replace absolute paths into the owner's home folder in tracked text files.

Standard library only. A path into the repository, or into one of its worktrees, becomes
repository-relative. Any other path under the home folder becomes `~/...`, so
`/Users/gomesd/WorkLocal/...` becomes `~/WorkLocal/...`.

    python3 tools/release/relativize_paths.py --check    # counts by file and form, writes nothing
    python3 tools/release/relativize_paths.py            # rewrites the files

Some files are never touched, because rewriting them would break a recorded hash or change the
meaning of a record: see `EXCLUDED_PREFIXES`, `EXCLUDED_NAMES` and `EXCLUDED_SUFFIXES`. Their hits
are counted and listed, so that a person can decide about them.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HOME = "/Users/gomesd"
REPO = HOME + "/Dropbox (Personal)/Work/Lean/Lean4MFG"
WORKTREES = HOME + "/WorkLocal/lean4mfg/worktrees"

# Never rewritten, and why. Hash inputs first: `reviews/*.comparison.md` is covered by the
# `comparison_sha256` of a review record, `refutations/` and Challenge configurations are read by
# the export fingerprint, and the manifests and toolchain pin are hashed by the replay cache.
EXCLUDED_PREFIXES = {
    "reviews/": "review records store comparison_sha256 of the comparisons",
    "refutations/": "refutation records and their hashes",
    "bibliography/": "canonical bibliography",
    "vault/": "a note's statement is part of the fingerprint an approval covers",
    "docs/drafts/": "working drafts the scrub list removes, and scripts that use these paths",
    "docs/release/": "release notes that describe these paths, so rewriting them would falsify them",
    "tools/macos/": "an AppleScript that needs the real folder to run",
    "tools/release/": "this script and its test name the patterns",
    "tests/test_relativize_paths.py": "this script's test names the patterns",
}
EXCLUDED_NAMES = {
    "ledger.csv": "generated record of statuses",
    "lean-toolchain": "pin hashed by the export",
    "lake-manifest.json": "pin hashed by the export and the replay cache",
    "lakefile.toml": "hashed by the export",
}
EXCLUDED_SUFFIXES = {
    ".lean": "Lean source is hashed by the export: edits force rebuilds, so comments are listed only",
}

# A `file://` prefix goes with the absolute path: `file://~/x` would be no link at all.
REPO_RE = re.compile(
    "(?:file://)?" + re.escape(REPO) + r"(?![\w-])"
    r"(?:/\.claude/worktrees/[^/\s`\"')>\]]+)?(?P<slash>/)?")
WORKTREE_RE = re.compile("(?:file://)?" + re.escape(WORKTREES) + r"/[^/\s`\"')>\]]+(?P<slash>/)?")
HOME_RE = re.compile("(?:file://)?" + re.escape(HOME) + r"(?![\w-])")


def _inside(match: re.Match[str]) -> str:
    return "" if match.group("slash") else "."


def rewrite(text: str) -> tuple[str, Counter]:
    """The rewritten text, and how many paths of each form were replaced."""
    forms: Counter = Counter()

    def inside(kind: str):
        def sub(match: re.Match[str]) -> str:
            forms[kind] += 1
            return _inside(match)
        return sub

    text = REPO_RE.sub(inside("repository"), text)
    text = WORKTREE_RE.sub(inside("worktree"), text)
    out, last = [], 0
    for match in HOME_RE.finditer(text):
        rest = text[match.end():match.end() + 10]
        forms["WorkLocal" if rest.startswith("/WorkLocal") else "other"] += 1
        out.append(text[last:match.start()])
        out.append("~")
        last = match.end()
    out.append(text[last:])
    return "".join(out), forms


def exclusion(path: str) -> str | None:
    for prefix, why in EXCLUDED_PREFIXES.items():
        if path.startswith(prefix):
            return why
    name = path.rsplit("/", 1)[-1]
    if name in EXCLUDED_NAMES:
        return EXCLUDED_NAMES[name]
    for suffix, why in EXCLUDED_SUFFIXES.items():
        if path.endswith(suffix):
            return why
    if path.startswith("Challenges/") and path.endswith(".json"):
        return "Challenge configuration hashed by the export"
    return None


def tracked(root: Path) -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z"], cwd=root, capture_output=True, check=True).stdout
    return [p for p in out.decode("utf-8").split("\0") if p]


def read_text(path: Path) -> str | None:
    """The file's text, or None for a binary file or one that isn't UTF-8."""
    try:
        data = path.read_bytes()
    except OSError:
        return None
    if b"\0" in data:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def run(root: Path, write: bool) -> dict:
    changed: dict[str, Counter] = {}
    excluded: dict[str, list[tuple[str, int]]] = {}
    for rel in tracked(root):
        path = root / rel
        if path.is_symlink() or not path.is_file():
            continue
        text = read_text(path)
        if text is None or HOME not in text:
            continue
        why = exclusion(rel)
        if why:
            excluded.setdefault(why, []).append((rel, text.count(HOME)))
            continue
        new, forms = rewrite(text)
        if new != text:
            changed[rel] = forms
            if write:
                path.write_text(new, encoding="utf-8", newline="")
    return {"changed": changed, "excluded": excluded}


def report(result: dict, write: bool) -> None:
    changed, excluded = result["changed"], result["excluded"]
    by_area: Counter = Counter()
    by_form: Counter = Counter()
    for rel, forms in changed.items():
        by_area[rel.split("/")[0] if "/" in rel else "(top level)"] += sum(forms.values())
        by_form.update(forms)
    verb = "Rewrote" if write else "Would rewrite"
    print(f"{verb} {sum(by_form.values())} paths in {len(changed)} files.")
    print("By form:", dict(sorted(by_form.items())))
    print("By area:", dict(sorted(by_area.items())))
    for rel, forms in sorted(changed.items()):
        print(f"  {rel}: {dict(sorted(forms.items()))}")
    print("Excluded (not touched):")
    for why, files in sorted(excluded.items()):
        print(f"  {why}: {len(files)} files, {sum(n for _, n in files)} home paths")
        for rel, n in sorted(files):
            print(f"    {rel} ({n})")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--check", action="store_true", help="report counts and write nothing")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args(argv)
    result = run(args.root, write=not args.check)
    report(result, write=not args.check)
    return 0


if __name__ == "__main__":
    sys.exit(main())
