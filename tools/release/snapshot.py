#!/usr/bin/env python3
"""Build a public-release snapshot of a commit of this repository, in a separate folder.

    python3 tools/release/snapshot.py --out <folder outside the repository> [--commit <rev>]

The tree is read from the commit with ``git archive`` (never from the working folder),
so untracked and uncommitted files cannot leak into it. Everything the scrub list
(`docs/release/SCRUB_LIST.md`) says to leave out is skipped, subject to the owner's
answers of 3 December 2026 (`docs/proposals/RELEASE_PLAN_DECEMBER_2026.md`): D4 keeps
`delegated/`, `comms/` and `reviews/` in the snapshot. The script then writes
`SNAPSHOT_REPORT.md` beside the tree listing every path left out and why, the counts,
and the findings it can detect but does not fix.

The output is `<out>/tree/` (the snapshot) and `<out>/SNAPSHOT_REPORT.md`. The script
never runs `git init`, commits, pushes or contacts a remote, only reads the repository
(`git rev-parse`, `git archive`), and refuses an output folder inside the repository or
one that is not empty. Publishing is the owner's alone.
"""

from __future__ import annotations

import argparse
import fnmatch
import io
import json
import re
import subprocess
import sys
import tarfile
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

# --- What to leave out -------------------------------------------------------------
# Each rule is (glob matched against the whole path with "/" aware prefix semantics,
# reason). A pattern ending in "/" removes a whole folder. Reasons cite the scrub list.
# The owner's D4 answer (3 December 2026) keeps delegated/, comms/ and reviews/, so no
# rule touches them except the scrub list's own worker report.
REMOVE_RULES: list[tuple[str, str]] = [
    ("docs/drafts/",
     "Working drafts and scratch scripts (scrub list: all tracked files under docs/drafts/)"),
    ("antigravity_comments.md",
     "Agent/owner working record (scrub list: remove from the public snapshot)"),
    ("codex_comments.md",
     "Agent/owner working record (scrub list: remove from the public snapshot)"),
    ("pending_decisions.md",
     "Agent/owner working record (scrub list: remove from the public snapshot)"),
    ("docs/antigravity_comments.md",
     "Agent/owner working record, moved by release/top-level (scrub list)"),
    ("docs/codex_comments.md",
     "Agent/owner working record, moved by release/top-level (scrub list)"),
    ("docs/pending_decisions.md",
     "Agent/owner working record, moved by release/top-level (scrub list)"),
    ("docs/history/antigravity_comments.md",
     "Agent/owner working record, now under docs/history/ (scrub list)"),
    ("docs/history/codex_comments.md",
     "Agent/owner working record, now under docs/history/ (scrub list)"),
    ("docs/audits/2026-12-15-author-questions.md",
     "Questions to the owner about the papers: left out by the owner's decision of "
     "24 December 2026"),
    ("docs/proposals/",
     "Internal planning records: left out by the owner's decision of 9 December 2026"),
    ("docs/audits/2026-11-01.md", "Internal working audit record (scrub list)"),
    ("docs/audits/2026-11-01-2.md", "Internal working audit record (scrub list)"),
    ("docs/audits/2026-11-02.md", "Internal working audit record (scrub list)"),
    ("docs/release/SCRUB_LIST.md",
     "Release working record: maps private sources and drafts (scrub list, last row)"),
    ("delegated/RELEASE-SCRUB-LIST/",
     "Release working record: the scrub list's worker report (scrub list, last row)"),
]

# Private exclusion globs, private text patterns (names of unpublished drafts) and private
# path patterns live in a file outside the repository, never here: one `remove: <glob>`,
# `text: <regex>` or `path: <regex>` per line, `#` starts a comment. A glob ending in "/"
# removes a folder. A `path:` match, such as a path into a private folder beside the
# repository, is replaced in the snapshot's text files by `PRIVATE_PATH_TEXT` (owner's
# decision of 24 December 2026).
DEFAULT_PRIVATE = Path.home() / "WorkLocal" / "lean4mfg" / "release" / "private-patterns.txt"

HOME_RE = re.compile(r"(/Users/[A-Za-z0-9._-]+|/home/[A-Za-z0-9._-]+)")
HOME_OK = {"/Users/Shared", "/home/runner", "/home/user", "/Users/you", "/Users/me",
           "/Users/name", "/Users/username", "/home/you", "/home/name", "/home/username"}
EMAIL_RE = re.compile(r"(?<![\w.+-])[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}(?![\w-])")
EMAIL_OK_SUFFIX = ("@users.noreply.github.com", "@anthropic.com", "@example.com",
                   "@example.org", "@noreply.github.com")
# The project's public contact address, kept by the owner's decision of 9 December 2026.
EMAIL_OK = {"noreply@anthropic.com", "noreply@openai.com", "diogo.gomes@kaust.edu.sa"}
BIB_FIELDS = ["abstract", "furthernotes", "local-url", "date-added", "date-modified",
              "added-at", "posted-at", "priority", "timestamp"]
MAX_SCAN_BYTES = 5_000_000
MAX_EXAMPLES = 40


@dataclass
class Removal:
    path: str
    reason: str


def run_git(repo: Path, *args: str, text: bool = True) -> subprocess.CompletedProcess:
    # Read-only git commands only.
    allowed = {"rev-parse", "archive", "ls-tree", "log"}
    if args[0] not in allowed:
        raise RuntimeError(f"git {args[0]} is not allowed in this script")
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True,
                          text=text, check=False)


PRIVATE_REASON = "Matches a private exclusion pattern (file outside the repository)"


def load_private(path: Path) -> tuple[list[str], list[str], list[str], bool]:
    """Return (remove globs, text regexes, path regexes, file found)."""
    if not path.is_file():
        return [], [], [], False
    remove: list[str] = []
    text: list[str] = []
    paths: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        kind, _, value = line.partition(":")
        value = value.strip()
        if kind.strip() == "remove" and value:
            remove.append(value)
        elif kind.strip() == "text" and value:
            text.append(value)
        elif kind.strip() == "path" and value:
            paths.append(value)
    return remove, text, paths, True


def matching_rule(path: str, private: list[str] = ()) -> str | None:
    for pattern in private:
        if (path.startswith(pattern) if pattern.endswith("/")
                else fnmatch.fnmatchcase(path, pattern)):
            return PRIVATE_REASON
    for pattern, reason in REMOVE_RULES:
        if pattern.endswith("/"):
            if path.startswith(pattern):
                return reason
        elif fnmatch.fnmatchcase(path, pattern):
            return reason
    return None


def check_output_folder(repo: Path, out: Path) -> Path:
    """Refuse an output folder in (or around) the repository, or a non-empty one."""
    out = out.expanduser().resolve()
    top = run_git(repo, "rev-parse", "--show-toplevel")
    common = run_git(repo, "rev-parse", "--git-common-dir")
    roots = {repo.resolve()}
    if top.returncode == 0:
        roots.add(Path(top.stdout.strip()).resolve())
    if common.returncode == 0:
        c = Path(common.stdout.strip())
        c = c if c.is_absolute() else (repo / c)
        roots.add(c.resolve())
        roots.add(c.resolve().parent)  # the main checkout when run from a worktree
    for root in roots:
        if out == root or root in out.parents or out in root.parents:
            raise SystemExit(f"refused: output folder {out} is inside or around the "
                             f"repository {root}")
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise SystemExit(f"refused: output folder {out} exists and is not an empty folder")
    return out


def safe_target(tree: Path, name: str) -> Path | None:
    p = (tree / name).resolve()
    if tree.resolve() == p or tree.resolve() in p.parents:
        return p
    return None


def export(repo: Path, commit: str, tree: Path, private: list[str] = ()) -> tuple[list[str], list[Removal]]:
    """Stream `git archive` into `tree`, skipping removed paths."""
    proc = subprocess.run(["git", "-C", str(repo), "archive", "--format=tar", commit],
                          capture_output=True, check=False)
    if proc.returncode != 0:
        raise SystemExit("git archive failed: " + proc.stderr.decode(errors="replace"))
    kept: list[str] = []
    removed: list[Removal] = []
    tree.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:") as tar:
        for m in tar:
            if m.name == "pax_global_header" or m.isdir():
                continue
            reason = matching_rule(m.name, private)
            if reason:
                removed.append(Removal(m.name, reason))
                continue
            dest = safe_target(tree, m.name)
            if dest is None:
                raise SystemExit(f"refused: archive member escapes the tree: {m.name}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            if m.issym():
                dest.symlink_to(m.linkname)
            elif m.isfile():
                f = tar.extractfile(m)
                assert f is not None
                dest.write_bytes(f.read())
                dest.chmod(0o755 if m.mode & 0o111 else 0o644)
            else:
                continue
            kept.append(m.name)
    return kept, removed


# Owner's decision of 9 December 2026: inside the snapshot, the owner's home paths become
# repository-relative or `~/...` (tools/release/relativize_paths.py), except in the code that
# names the patterns. A rewritten comparison no longer has the digest its review record stores,
# so the snapshot lists both digests in REWRITTEN_MANIFEST, which `mfg.py` reads before warning
# that a comparison has changed. The review records themselves are never edited.
PATHS_KEEP = ("tools/release/", "tools/macos/", "tests/test_relativize_paths.py")
PRIVATE_PATH_TEXT = "<private source>"
REWRITTEN_MANIFEST = "reviews/REWRITTEN_PATHS.json"
PROPOSALS_README = "docs/proposals/README.md"
PROPOSALS_TEXT = """# Design records (not published)

Files in the private repository refer to design records under `docs/proposals/`: plans,
proposals and working analyses written while the library was built. They are internal
working records and are not part of the public release, so the references lead here.
The mathematics they planned is in `lean/`, `Challenges/`, `vault/` and the paper packages,
and the rules of the project are in `plan.md`.
"""


def relativize_tree(tree: Path, kept: list[str],
                    private_paths: list[str] = ()) -> tuple[int, int, dict, int]:
    """Rewrite the owner's home paths in the snapshot's text files, and replace each match of a
    private path pattern by `PRIVATE_PATH_TEXT`. Returns the number of files and of paths
    rewritten, the manifest of rewritten comparisons, and the number of private paths replaced."""
    private_res = [re.compile(p) for p in private_paths]
    private = 0
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import hashlib
    import relativize_paths
    files = paths = 0
    manifest: dict[str, dict[str, str]] = {}
    for name in kept:
        if name.startswith(PATHS_KEEP):
            continue
        path = tree / name
        if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_SCAN_BYTES:
            continue
        data = path.read_bytes()
        if b"\0" in data[:8192]:
            continue
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            continue
        new, forms = relativize_paths.rewrite(text)
        for pattern in private_res:
            new, n = pattern.subn(PRIVATE_PATH_TEXT, new)
            private += n
        if new == text:
            continue
        path.write_text(new, encoding="utf-8")
        files += 1
        paths += sum(forms.values())
        if name.startswith("reviews/") and name.endswith(".md"):
            manifest[name] = {"original_sha256": hashlib.sha256(data).hexdigest(),
                              "published_sha256": hashlib.sha256(new.encode("utf-8")).hexdigest()}
    if manifest:
        (tree / REWRITTEN_MANIFEST).write_text(
            json.dumps(dict(sorted(manifest.items())), indent=1) + "\n", encoding="utf-8")
    return files, paths, manifest, private


def add_proposals_readme(tree: Path, removed: list["Removal"]) -> bool:
    if not any(r.path.startswith("docs/proposals/") for r in removed):
        return False
    target = tree / PROPOSALS_README
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(PROPOSALS_TEXT, encoding="utf-8")
    return True


def scan(tree: Path, kept: list[str], private_text: list[str] = ()) -> dict[str, list[tuple[str, int, str]]]:
    findings: dict[str, list[tuple[str, int, str]]] = defaultdict(list)
    draft_res = [re.compile(p) for p in private_text]
    for name in kept:
        p = tree / name
        if p.is_symlink() or not p.is_file() or p.stat().st_size > MAX_SCAN_BYTES:
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        for i, line in enumerate(text.splitlines(), 1):
            for m in HOME_RE.finditer(line):
                if m.group(1) not in HOME_OK:
                    findings["home path"].append((name, i, m.group(1)))
            for m in EMAIL_RE.finditer(line):
                e = m.group(0)
                if e in EMAIL_OK or e.endswith(EMAIL_OK_SUFFIX):
                    continue
                if name.startswith("bibliography/"):
                    continue  # publisher and author addresses in the bibliography
                findings["email address"].append((name, i, e))
            if any(r.search(line) for r in draft_res):
                findings["private pattern"].append((name, i, ""))
    return findings


def bibliography(tree: Path) -> tuple[str, Counter]:
    counts: Counter = Counter()
    script = tree / "tools" / "release" / "scrub_bibliography.py"
    bibs = sorted((tree / "bibliography").glob("*.bib"))
    note = ""
    if script.exists() and bibs:
        r = subprocess.run([sys.executable, str(script), *map(str, bibs)], cwd=tree,
                           capture_output=True, text=True, check=False)
        note = (f"Ran `tools/release/scrub_bibliography.py` from the exported tree on "
                f"{len(bibs)} `.bib` file(s): exit {r.returncode}. "
                + (r.stderr.strip()[:300] or r.stdout.strip()[:300]))
    elif not script.exists():
        note = ("`tools/release/scrub_bibliography.py` is not in the exported commit, so "
                "the exported `.bib` still has the fields below (decision D3 removes them).")
    for bib in bibs:
        text = bib.read_text(encoding="utf-8", errors="replace")
        for f in BIB_FIELDS:
            n = len(re.findall(rf"^\s*{re.escape(f)}\s*=", text, re.M | re.I))
            if n:
                counts[f] += n
    return note, counts


def write_report(out: Path, repo: Path, commit: str, sha: str, kept: list[str],
                 removed: list[Removal], findings, bib_note: str, bib_counts: Counter,
                 private_note: str = "", added_note: str = "") -> Path:
    L: list[str] = []
    L += ["# Snapshot report", "",
          f"- Commit: `{sha}` (requested `{commit}`)",
          f"- Source: `git archive` of that commit; the working folder was not read",
          f"- Tree: `{out / 'tree'}`",
          f"- Paths kept: {len(kept)}",
          f"- Paths removed: {len(removed)}", "",
          private_note, "",
          "Owner's answers applied (3 December 2026): D1 fresh snapshot; D3 remove the "
          "bibliography fields; D4 `delegated/`, `comms/` and `reviews/` ship.", "",
          added_note, "",
          "## Removed paths", ""]
    by_reason: dict[str, list[str]] = defaultdict(list)
    for r in removed:
        by_reason[r.reason].append(r.path)
    if not removed:
        L.append("Nothing matched a removal rule.")
    for reason, paths in by_reason.items():
        L += [f"### {reason}", "", f"{len(paths)} path(s).", ""]
        L += [f"- `{p}`" for p in sorted(paths)]
        L.append("")
    L += ["## Findings detected but not fixed", ""]
    L += ["### Bibliography", "", bib_note, ""]
    if bib_counts:
        L += ["| Field | Occurrences |", "|---|---|"]
        L += [f"| `{k}` | {v} |" for k, v in sorted(bib_counts.items())]
        L.append("")
    for kind in ("home path", "email address", "private pattern"):
        items = findings.get(kind, [])
        files = {i[0] for i in items}
        L += [f"### {kind.capitalize()}", "",
              f"{len(items)} match(es) in {len(files)} file(s)." if items else "None found.",
              ""]
        if kind == "private pattern":
            per_file = Counter(i[0] for i in items)
            for name, n in sorted(per_file.items())[:MAX_EXAMPLES]:
                L.append(f"- `{name}`: {n} line(s)")
            if len(per_file) > MAX_EXAMPLES:
                L.append(f"- ... and {len(per_file) - MAX_EXAMPLES} more file(s)")
            L.append("")
            continue
        for name, line, what in items[:MAX_EXAMPLES]:
            L.append(f"- `{name}`:{line}: `{what}`")
        if len(items) > MAX_EXAMPLES:
            L.append(f"- ... and {len(items) - MAX_EXAMPLES} more")
        L.append("")
    L += ["## Not checked", "",
          "Secret scanning (decision D6: gitleaks, over the snapshot), commit identity "
          "(D2), the publication fields of the paper records (D8) and whether the "
          "snapshot builds. Nothing was committed, pushed or published.", ""]
    path = out / "SNAPSHOT_REPORT.md"
    path.write_text("\n".join(L), encoding="utf-8")
    return path


def main(argv: list[str] | None = None, repo: Path = REPO) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", required=True, type=Path,
                    help="output folder, outside the repository, absent or empty")
    ap.add_argument("--private-patterns", type=Path, default=DEFAULT_PRIVATE,
                    help="file outside the repository with private exclusion globs and "
                         f"text patterns (default {DEFAULT_PRIVATE})")
    ap.add_argument("--commit", default="HEAD", help="commit of main to export (default HEAD)")
    args = ap.parse_args(argv)
    out = check_output_folder(repo, args.out)
    sha = run_git(repo, "rev-parse", "--verify", args.commit + "^{commit}")
    if sha.returncode != 0:
        raise SystemExit(f"unknown commit: {args.commit}")
    out.mkdir(parents=True, exist_ok=True)
    tree = out / "tree"
    pfile = args.private_patterns.expanduser().resolve()
    p_remove, p_text, p_paths, found = load_private(pfile)
    if found:
        private_note = (f"Private patterns file: `{pfile}` ({len(p_remove)} exclusion "
                        f"pattern(s), {len(p_text)} text pattern(s), {len(p_paths)} path "
                        "pattern(s)). Matches are reported as counts and file paths only.")
    else:
        private_note = (f"**Private patterns file not found** (`{pfile}`): no private "
                        "exclusions were applied and no private text scan was run.")
    kept, removed = export(repo, sha.stdout.strip(), tree, p_remove)
    n_files, n_paths, manifest, n_private = relativize_tree(tree, kept, p_paths)
    stub = add_proposals_readme(tree, removed)
    added_note = (f"Owner's decisions of 9 and 24 December 2026: {n_paths} home path(s) "
                  f"rewritten and {n_private} private path(s) replaced by "
                  f"`{PRIVATE_PATH_TEXT}`, in {n_files} file(s), {len(manifest)} of them "
                  f"comparisons listed with both digests in `{REWRITTEN_MANIFEST}`"
                  + (f"; `{PROPOSALS_README}` added in place of the removed design records."
                     if stub else "."))
    bib_note, bib_counts = bibliography(tree)
    findings = scan(tree, kept, p_text)
    report = write_report(out, repo, args.commit, sha.stdout.strip(), kept, removed,
                          findings, bib_note, bib_counts, private_note, added_note)
    print(f"kept {len(kept)}, removed {len(removed)}; report: {report}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
