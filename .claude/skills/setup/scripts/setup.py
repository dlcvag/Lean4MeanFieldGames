#!/usr/bin/env python3
"""Check a machine's prerequisites for Lean4MFG, and start a draft paper's package.

`check` only reads: it installs nothing and changes nothing. For each thing missing it prints the
command that fixes it. `new-draft` creates one package for a draft paper in a private repository
beside the library, from `docs/draft-template/`.

Standard library only, as all the project's Python tooling is.
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
STORE_ROOT = Path.home() / "WorkLocal" / "lean4mfg" / "mathlib-store"
EXTRA_PATH = [str(Path.home() / ".elan" / "bin"), "/Library/TeX/texbin", "/opt/homebrew/bin"]
MIN_PYTHON = (3, 11)
DISK_GB = 20
SLUG = re.compile(r"[A-Z][A-Za-z0-9]*")
ELAN = (
    "curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
    " | sh -s -- -y --default-toolchain none"
)


def system() -> str:
    name = platform.system()
    return {"Darwin": "macos", "Linux": "linux"}.get(name, "other")


def search_path() -> str:
    return os.pathsep.join(EXTRA_PATH + [os.environ.get("PATH", "")])


def which(tool: str) -> str | None:
    return shutil.which(tool, path=search_path())


def output(*args: str, cwd: Path | None = None) -> tuple[int, str]:
    env = dict(os.environ, PATH=search_path())
    try:
        result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as error:
        return 1, str(error)
    return result.returncode, (result.stdout + result.stderr).strip()


def fix(macos: str, linux: str) -> str:
    return {"macos": macos, "linux": linux}.get(system(), linux)


def store_key(root: Path) -> str | None:
    """The store's folder name, from the project's own pins, so it can't drift from `doctor`."""
    sys.path.insert(0, str(root / "tools"))
    try:
        import project  # type: ignore

        pin = project.pins(root)
        return f"{pin['lean'].split(':')[-1]}-{pin['mathlib'][:12]}"
    except Exception:  # A broken checkout is reported by the caller.
        return None
    finally:
        sys.path.pop(0)


def item(name: str, state: str, detail: str, fix_command: str = "", needs: str = "") -> dict:
    """`state` is ok, missing (required) or note (optional). `needs` says who must run the fix."""
    return {"name": name, "state": state, "detail": detail, "fix": fix_command, "needs": needs}


def checks(root: Path) -> list[dict]:
    found: list[dict] = []
    kind = system()
    if kind == "other":
        found.append(item("system", "missing", f"{platform.system()} isn't supported",
                          "Use macOS or Linux. On Windows, work inside WSL 2."))
    else:
        found.append(item("system", "ok", f"{platform.system()} {platform.machine()}"))

    version = sys.version_info
    if version >= MIN_PYTHON:
        found.append(item("python", "ok", platform.python_version()))
    else:
        found.append(item("python", "missing", f"{platform.python_version()}, and 3.11 is needed",
                          fix("brew install python@3.12", "sudo apt install python3"),
                          "administrator" if kind == "linux" else ""))

    if kind == "macos" and not which("brew"):
        found.append(item("homebrew", "note", "not found: the commands below for macOS use it",
                          "See https://brew.sh", "person"))

    if which("git"):
        name = output("git", "config", "user.name")[1]
        email = output("git", "config", "user.email")[1]
        if name and email:
            found.append(item("git", "ok", output("git", "--version")[1]))
        else:
            found.append(item("git identity", "missing", "user.name or user.email isn't set",
                              'git config --global user.name "Your Name" && '
                              'git config --global user.email "you@example.org"', "person"))
    else:
        found.append(item("git", "missing", "not found",
                          fix("xcode-select --install", "sudo apt install git"), "person"))

    if which("gh"):
        signed_in = output("gh", "auth", "status")[0] == 0
        found.append(item("gh", "ok" if signed_in else "note",
                          "signed in" if signed_in else "installed, but not signed in to GitHub",
                          "" if signed_in else "gh auth login", "" if signed_in else "person"))
    else:
        found.append(item("gh", "note", "not found: needed for pull requests, and the simplest sign-in",
                          fix("brew install gh", "sudo apt install gh"),
                          "administrator" if kind == "linux" else ""))

    toolchain = (root / "lean-toolchain").read_text().strip()
    if which("elan"):
        installed = toolchain.split(":")[-1] in output("elan", "toolchain", "list")[1]
        found.append(item("elan", "ok", output("elan", "--version")[1]))
        found.append(item("lean toolchain", "ok" if installed else "missing",
                          toolchain if installed else f"{toolchain} isn't installed",
                          "" if installed else f"elan toolchain install {toolchain}"))
    else:
        found.append(item("elan", "missing", "not found: it installs Lean and Lake",
                          fix("brew install elan-init", ELAN)))

    if which("latexmk"):
        found.append(item("latex", "ok", "latexmk found"))
    else:
        found.append(item("latex", "missing", "latexmk not found: `doctor` and the book need it",
                          fix("brew install --cask mactex-no-gui",
                              "sudo apt install latexmk texlive-full"), "administrator"))

    free = shutil.disk_usage(Path.home()).free / 1e9
    key = store_key(root)
    store = STORE_ROOT / key if key else None
    if key is None and version < MIN_PYTHON:
        found.append(item("mathlib store", "note", "not checked: it needs the newer Python",
                          "Run this again with Python 3.11 or later."))
    elif key is None:
        found.append(item("checkout", "missing", "can't read the pins from lakefile and manifest",
                          "Clone the repository again, and don't edit lake-manifest.json."))
    elif store.is_dir():
        found.append(item("mathlib store", "ok", str(store)))
        link = root / ".lake" / "packages"
        linked = link.is_symlink() and link.resolve() == store.resolve()
        found.append(item("store link", "ok" if linked else "missing",
                          "linked" if linked else ".lake/packages doesn't link to the store",
                          "" if linked else "python3 tools/mfg.py link-store"))
    else:
        found.append(item("mathlib store", "missing",
                          f"{store} doesn't exist. Creating it takes about half an hour and 13 GB",
                          "Follow 'Creating a store' in docs/SETUP.md, with the folder name "
                          f"{key}", "person"))
    if store is None or not store.is_dir():
        enough = free >= DISK_GB
        found.append(item("disk", "ok" if enough else "missing", f"{free:.0f} GB free in your home folder",
                          "" if enough else f"Free about {DISK_GB} GB for the store and the build."))

    if "Dropbox" in str(root) and kind == "macos":
        for name in (".git", ".lake"):
            path = root / name
            if not path.exists():
                continue
            code, value = output("xattr", "-p", "com.dropbox.ignored", str(path))
            excluded = code == 0 and value == "1"
            found.append(item(f"dropbox {name}", "ok" if excluded else "missing",
                              "excluded from Dropbox" if excluded else "syncing to Dropbox",
                              "" if excluded else f"xattr -w com.dropbox.ignored 1 {name}"))

    built = (root / ".lake" / "build" / "lib").is_dir()
    found.append(item("library build", "ok" if built else "note",
                      "built" if built else "not built yet",
                      "" if built else 'python3 tools/mfg.py with-slot --purpose "first build" -- lake build'))
    return found


def check(root: Path, as_json: bool) -> int:
    found = checks(root)
    missing = [entry for entry in found if entry["state"] == "missing"]
    if as_json:
        print(json.dumps(found, indent=2))
        return 1 if missing else 0
    marks = {"ok": "ok     ", "missing": "MISSING", "note": "note   "}
    for entry in found:
        print(f"{marks[entry['state']]} {entry['name']}: {entry['detail']}")
        if entry["fix"]:
            who = {"person": " (you run this)", "administrator": " (asks for your password)"}
            print(f"          fix{who.get(entry['needs'], '')}: {entry['fix']}")
    print()
    if missing:
        print(f"{len(missing)} required item(s) missing. Fix them in the order shown, then run this again.")
        return 1
    print("Every prerequisite is here. Finish with: python3 tools/mfg.py doctor")
    return 0


AGENTS = """# Working in this repository

This is a private repository of draft papers, formalized against the Lean4MFG library in
`{library}`. Each draft has one Lake package, in a folder named by its slug.

- The rules for Lean code are the library's: read `AGENTS.md` there.
- `docs/DRAFT_PAPERS.md` in the library says how a draft's package is laid out, how to sort what
  belongs in the library, and how to contribute it.
- **Nothing in the library may name a draft:** not its slug, title, authors' unpublished claims or
  results. Never push this repository anywhere public.
- One Lean build at a time on the machine: build with
  `python3 {library}/tools/mfg.py with-slot --purpose "..." -- lake build`.
- Never run `lake update`. `lean-toolchain` and `lake-manifest.json` are copies of the library's:
  copy them again when the library's pin changes, and never edit them.
"""


def new_draft(root: Path, slug: str, repo: Path) -> int:
    if not SLUG.fullmatch(slug):
        print(f"Refused: the slug must match [A-Z][A-Za-z0-9]*, such as AuthorOther2026, not {slug!r}.")
        return 1
    repo = repo.expanduser().resolve()
    if repo == root or root in repo.parents:
        print("Refused: a draft's repository must be outside the library's checkout.")
        return 1
    template = root / "docs" / "draft-template"
    package = repo / slug
    if package.exists():
        print(f"Refused: {package} already exists.")
        return 1
    new_repository = not (repo / ".git").exists()
    repo.mkdir(parents=True, exist_ok=True)
    if new_repository:
        code, text = output("git", "init", cwd=repo)
        if code != 0:
            print(f"Refused: `git init` failed in {repo}:\n{text}")
            return 1
        (repo / ".gitignore").write_text(".lake/\n.DS_Store\n")
        library = os.path.relpath(root, repo)
        (repo / "AGENTS.md").write_text(AGENTS.format(library=library))
        (repo / "README.md").write_text(
            "# Draft papers\n\nPrivate. One Lake package for each draft, built against the "
            f"Lean4MFG library in `{library}`. See `AGENTS.md`.\n")

    shutil.copytree(template, package)
    for parent in (package / "lean" / "Drafts", package / "Challenges" / "Drafts"):
        (parent / "Slug").rename(parent / slug)
    library = os.path.relpath(root, package)
    lakefile = package / "lakefile.toml"
    body = [line for line in lakefile.read_text().splitlines() if not line.startswith("# The package")
            and not line.startswith("# `lean-toolchain`")]
    text = "\n".join(body).replace("../../Lean4MFG", library) + "\n"
    header = "# The package of one draft. See docs/DRAFT_PAPERS.md in the library.\n"
    lakefile.write_text(header + re.sub(r"\bSlug", slug, text))
    for name in ("lean-toolchain", "lake-manifest.json"):
        shutil.copy2(root / name, package / name)
    if "Dropbox" in str(package) and system() == "macos":
        (package / ".lake").mkdir()
        output("xattr", "-w", "com.dropbox.ignored", "1", str(package / ".lake"))

    print(f"Created {package}")
    if new_repository:
        print(f"Created a new Git repository in {repo}. It has no remote.")
    print("\nNext:")
    print(f"  1. Put the draft's source in {package / 'paper'}, and fill in paper/VERSION.md.")
    print("  2. Write the statements under Challenges/Drafts/, then the proofs under lean/Drafts/.")
    print(f"  3. Build, from {package}:")
    print(f'       python3 "{root / "tools" / "mfg.py"}" with-slot --purpose "draft" -- lake build')
    if new_repository:
        print("  4. For a private remote, when you want one (you run this, from the new repository):")
        print(f"       gh repo create {repo.name} --private --source . --remote origin")
    print("\nRead docs/DRAFT_PAPERS.md before writing anything. Nothing in the library may name the draft.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    checker = commands.add_parser("check", help="report what this machine has and lacks; changes nothing")
    checker.add_argument("--json", action="store_true")
    draft = commands.add_parser("new-draft", help="create a draft paper's package beside the library")
    draft.add_argument("slug")
    draft.add_argument("--repo", required=True, type=Path,
                       help="the private drafts repository, created if it doesn't exist")
    args = parser.parse_args()
    if args.command == "check":
        return check(ROOT, args.json)
    return new_draft(ROOT, args.slug, args.repo)


if __name__ == "__main__":
    sys.exit(main())
