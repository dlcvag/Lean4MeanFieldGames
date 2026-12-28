"""A quick, read-only check of what a branch adds to the vault, the challenges and the Lean.

Landing compiles everything and takes half an hour, and refuses the whole batch if one note is
malformed. The mistakes that cost the most landings need no Lean to find, so a worker runs this
before it reports: it looks only at the notes, challenge configurations and Lean files the branch
changes, and reuses the project's own parsers and checks so that it can't drift from the gates. The
Lean files are read as text, for the conventions that need no compiler (`leanstyle`). It never builds,
writes or commits. What needs the compiled Lean (a declaration that doesn't exist, a statement's
dependencies, the solution's check) is left to `mfg.py check`.
"""
from __future__ import annotations

import json
import re
import subprocess
import tomllib
from pathlib import Path

import book
import leanstyle
import project

NOTE_TYPES = ("definition", "theorem")
LIST_FIELDS = ("lean", "sources", "tags", "aliases")
STRING_FIELDS = ("type", "title", "summary", "challenge", "task", "upstream", "restates_mathlib")
CONFIG_KEYS = ("challenge_module", "solution_module", "theorem_names", "permitted_axioms")
CONTROL = re.compile(r"[\x00-\x1f]")
# A backslash that JSON reads as a control character: `\t` in `\to`, `\b` in `\beta`, `\f` in
# `\frac`, `\n` in `\nu`, `\r` in `\rho`.
CONTROL_ESCAPE = re.compile(r"(?<!\\)\\[tbfnr]")


class PreflightError(RuntimeError):
    pass


def git(root: Path, *args: str) -> str:
    result = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise PreflightError(result.stderr.strip() or f"git {' '.join(args)} failed")
    return result.stdout


def merge_base(root: Path, base: str | None) -> str:
    """The commit the branch started from: the merge base with `main`, or with `base` if given."""
    candidates = [base] if base else ["main", "origin/main"]
    for ref in candidates:
        try:
            return git(root, "merge-base", ref, "HEAD").strip()
        except PreflightError:
            if base:  # An explicit commit that isn't an ancestor is compared with directly.
                try:
                    return git(root, "rev-parse", "--verify", f"{ref}^{{commit}}").strip()
                except PreflightError:
                    pass
    raise PreflightError("can't find the branch's base: pass `--base <ref>`")


def changed_files(root: Path, base: str | None) -> list[str]:
    """Files added or changed since the base, committed or not, and untracked ones."""
    start = merge_base(root, base)
    tracked = git(root, "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMRT", start)
    untracked = git(root, "ls-files", "-z", "--others", "--exclude-standard")
    names = {n for n in (tracked + "\0" + untracked).split("\0") if n}
    return sorted(n for n in names if (root / n).is_file())


def is_config(path: str) -> bool:
    parts = path.split("/")
    if parts[:1] == [project.PACKAGES] and len(parts) > 2:
        parts = parts[2:]
    return parts[:1] == ["Challenges"] and path.endswith(".json") and len(parts) > 1


def is_note(path: str) -> bool:
    return path.startswith("vault/") and path.endswith(".md")


def library_note(path: str) -> bool:
    """Whether a vault file is in a library's folder, where `load_notes` reads notes."""
    parts = path.split("/")
    return len(parts) > 1 and parts[1] in project.LIBRARIES


def parse_note(path: Path) -> tuple[dict, dict[str, str], list[str]]:
    """A note's front matter and sections, and what is wrong with its front matter, line by line."""
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    if not lines or lines[0] != "---" or "---" not in lines[1:]:
        return {}, {}, ["the note has no front matter: it must start with a `---` line and close "
                        "it with another"]
    end = lines.index("---", 1)
    errors = []
    for line in lines[1:end]:
        try:
            project.parse_front_matter([line])
        except project.NoteError as error:
            errors.append(f"{error}. {front_matter_hint(line)}")
    if errors:
        return {}, {}, errors
    front, sections = project.parse_note_text(text)
    return front, sections, []


def front_matter_hint(line: str) -> str:
    key, sep, value = line.partition(":")
    value = value.strip()
    if not re.fullmatch(r"[a-z_]+", key) or not sep:
        return "Each line is `key: <JSON value>`, with a lowercase key"
    if CONTROL_ESCAPE.search(value) or re.search(r"(?<!\\)\\(?![\\\"/bfnrtu])", value):
        return ("A backslash starts an escape in JSON: double every backslash, writing `\\\\` for "
                "each `\\` of the LaTeX")
    if value and value[0] not in '"[{0123456789-tfn':
        return "A string needs double quotes, and a list is `[\"a\", \"b\"]`"
    return "Write a JSON value: double-quoted strings, `[...]` lists, and `\\\\` for each backslash"


def strings_in(value) -> list[str]:
    if isinstance(value, str):
        return [value]
    if isinstance(value, list):
        return [s for v in value for s in strings_in(v)]
    return []


def is_string_list(value) -> bool:
    return isinstance(value, list) and all(isinstance(v, str) for v in value)


class Index:
    """What the whole tree has, read tolerantly: one malformed file must not hide the others."""

    def __init__(self, root: Path):
        self.root = root
        self.notes: dict[str, set[str]] = {}  # note id to the declarations it names
        self.lean_names: dict[str, set[str]] = {}
        for library in project.LIBRARIES:
            for path in sorted((root / "vault" / library).rglob("*.md")):
                try:
                    front, _, errors = parse_note(path)
                except (OSError, UnicodeDecodeError, project.NoteError):
                    continue
                lean = front.get("lean") if not errors else None
                names = set(lean) if is_string_list(lean) else set()
                self.notes[path.stem] = names
                for name in names:
                    self.lean_names.setdefault(name, set()).add(path.stem)
        self.configs: dict[str, dict] = {}
        for base in project.source_roots(root):
            for path in sorted((base / "Challenges").rglob("*.json")):
                try:
                    config = json.loads(path.read_text(encoding="utf-8"))
                except (OSError, ValueError):
                    continue
                if isinstance(config, dict) and isinstance(config.get("challenge_module"), str):
                    self.configs[config["challenge_module"]] = config
        self.keys = project.bibliography_keys(root)
        structure = tomllib.loads((root / "book" / "structure.toml").read_text(encoding="utf-8"))
        self.chapters = {p["library"]: {c["folder"] for c in p.get("chapter", [])}
                         for p in structure["part"]}
        self.tasks = {path.stem for path in (root / "tasks").glob("*.toml")
                      if not path.name.startswith("_")}


# pdfLaTeX sets ASCII and accented Latin letters, and these marks. Anything else in a title or a
# Statement stops the book: symbols, Greek, and sub- and superscript characters belong in maths.
PRINTABLE_MARKS = "\u2013\u2014\u2018\u2019\u201c\u201d\u2026"


def unprintable(text: str) -> list[str]:
    """The characters of `text` that pdfLaTeX can't set, each once, in order of appearance."""
    odd = [c for c in text if ord(c) >= 0x250 and c not in PRINTABLE_MARKS]
    return list(dict.fromkeys(odd))


def check_note(root: Path, rel: str, index: Index) -> list[str]:
    problems: list[str] = []
    path = root / rel
    parts = rel.split("/")

    def bad(message: str) -> None:
        problems.append(f"{rel}: {message}")

    if not library_note(rel) or len(parts) < 4:
        if library_note(rel):
            bad("a note must be in vault/<Library>/<Chapter>/, and this is directly in the library's "
                "folder")
        return problems  # Other vault files, such as templates and literature notes, aren't notes.
    library, chapter = parts[1], parts[2]
    try:
        front, sections, errors = parse_note(path)
    except (OSError, UnicodeDecodeError) as error:
        return [f"{rel}: can't read the note: {error}"]
    for error in errors:
        bad(error)
    if errors:
        return problems

    for key in STRING_FIELDS:
        if key in front and not isinstance(front[key], str):
            bad(f"`{key}` must be a JSON string, and is {json.dumps(front[key])}")
    for key in LIST_FIELDS:
        if key in front and not is_string_list(front[key]):
            bad(f"`{key}` must be a list of strings, such as `{key}: [{json.dumps('x')}]`, and is "
                f"{json.dumps(front[key])}")
    authors = front.get("authored_by", [])
    if not isinstance(authors, (str, list)):
        bad("`authored_by` must be a string or a list of strings")
    for key, value in front.items():
        if any(CONTROL.search(s) for s in strings_in(value)):
            bad(f"`{key}` has a control character, from a single backslash such as `\\t` in `\\to`: "
                f"double every backslash")

    if front.get("type") not in NOTE_TYPES:
        bad(f"unknown type {front.get('type', '')!r}: it must be \"definition\" or \"theorem\"")
    if not isinstance(front.get("title"), str) or not front.get("title", "").strip():
        bad("`title` is missing or empty")
    if "lean" not in front:
        bad("`lean` is missing: it lists the declaration names, as `lean: [\"Ns.name\"]`")
    if library != "Papers" and chapter not in index.chapters.get(library, set()):
        bad(f"chapter {chapter} isn't in book/structure.toml for {library}: put the note in a "
            f"listed chapter's folder")

    note = project.Note(path.stem, path, library, chapter, front, sections)
    if "Statement" not in sections:
        bad("the note has no `## Statement` section")
    for where, text in (("title", str(front.get("title", ""))), ("Statement", note.statement)):
        odd = unprintable(text)
        if odd:
            bad(f"the {where} has characters the book can't typeset: {' '.join(odd)}. Write them "
                f"in LaTeX, such as $\\infty$, $L^p$ or $\\mathbb{{R}}$ (with the backslashes "
                f"doubled in front matter)")
    for problem in book.check_statement(note.statement):
        bad(f"Statement {problem}")
    for key in (front.get("sources", []) if is_string_list(front.get("sources", [])) else []):
        if key not in index.keys:
            bad(f"source {key} isn't in the bibliography: leave it out, and say so in the report")
    for link in note.links:
        if link not in index.notes:
            bad(f"link to missing note {link}: write that note, or fix the link")
    task = front.get("task")
    if isinstance(task, str) and task and task not in index.tasks:
        bad(f"task {task} doesn't exist in tasks/: delete the `task` field")

    # The challenge, as `coherence.build` reads it.
    challenge = front.get("challenge")
    if (isinstance(challenge, str) and challenge and front.get("type") == "theorem"
            and not front.get("upstream")):
        config = index.configs.get(challenge)
        lean = front.get("lean") if is_string_list(front.get("lean")) else []
        if not config:
            bad(f"challenge {challenge} has no configuration: its `.json` must exist with "
                f"`challenge_module` equal to this name")
        else:
            targets = config.get("theorem_names")
            for name in lean:
                if not is_string_list(targets) or name not in targets:
                    bad(f"{name} isn't a target of {challenge}: list it in the configuration's "
                        f"`theorem_names`, or fix the note's `lean`")
            names = challenge.split(".")
            if len(names) < 3 or names[1] != library or names[2] != chapter:
                bad(f"challenge {challenge} isn't in this note's part and chapter")
    return problems


def expected_module(rel: str) -> str:
    parts = rel.split("/")
    if parts[:1] == [project.PACKAGES]:
        parts = parts[2:]
    return ".".join(parts).removesuffix(".json")


def check_config(root: Path, rel: str, index: Index) -> list[str]:
    problems: list[str] = []

    def bad(message: str) -> None:
        problems.append(f"{rel}: {message}")

    try:
        config = json.loads((root / rel).read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        return [f"{rel}: the configuration isn't valid JSON: {error}"]
    if not isinstance(config, dict):
        return [f"{rel}: the configuration must be a JSON object"]
    missing = [k for k in CONFIG_KEYS if k not in config]
    if missing:
        bad(f"missing {', '.join(missing)}; it has {', '.join(sorted(config)) or 'no keys'}. Every "
            f"configuration has exactly challenge_module, solution_module, theorem_names (a list) "
            f"and permitted_axioms: copy one from a neighbouring challenge")
        return problems
    for key in ("challenge_module", "solution_module"):
        if not isinstance(config[key], str):
            bad(f"`{key}` must be a string")
    for key in ("theorem_names", "permitted_axioms"):
        if not is_string_list(config[key]):
            bad(f"`{key}` must be a list of strings")
    if problems:
        return problems
    if not config["theorem_names"]:
        bad("`theorem_names` is empty")
    if config["challenge_module"] != expected_module(rel):
        bad(f"`challenge_module` is {config['challenge_module']}, but this file's path is "
            f"{expected_module(rel)}")
    if not (root / rel).with_suffix(".lean").is_file():
        bad(f"there is no {Path(rel).with_suffix('.lean').name} beside the configuration")
    parts = config["challenge_module"].split(".")
    solution = config["solution_module"].split(".")
    if len(parts) > 2 and solution[1:] != parts[2:] and solution[1:2] != parts[2:3]:
        bad("challenge and solution aren't in the same chapter")
    for name in config["theorem_names"]:
        if name not in index.lean_names:
            bad(f"target {name} has no note: write a note whose `lean` includes it, or remove the "
                f"target (a definition outside Spec and Interface blocks a challenge)")
    return problems


def report(root: Path, base: str | None = None,
           everything: bool = False) -> tuple[list[str], list[str]]:
    """The problems and the warnings in the notes, configurations and Lean files the branch
    changes, or in all of them. A Lean file is judged on what the branch adds to it, and with
    `everything` its findings are all warnings: they list the backlog (`leanstyle`)."""
    index = Index(root)
    if everything:
        files = sorted(
            [str(p.relative_to(root)) for lib in project.LIBRARIES
             for p in (root / "vault" / lib).rglob("*.md")]
            + [str(p.relative_to(root)) for b in project.source_roots(root)
               for p in (b / "Challenges").rglob("*.json")]
            + [str(p.relative_to(root)) for b in project.source_roots(root)
               for folder in ("lean", "Challenges") for p in (b / folder).rglob("*.lean")])
        start = None
    else:
        files = changed_files(root, base)
        start = merge_base(root, base)
    problems: list[str] = []
    for rel in files:
        if is_note(rel):
            problems += check_note(root, rel, index)
        elif is_config(rel):
            problems += check_config(root, rel, index)

    def base_text(rel: str) -> str | None:
        result = subprocess.run(["git", "-C", str(root), "show", f"{start}:{rel}"],
                                capture_output=True)
        try:
            return result.stdout.decode("utf-8") if result.returncode == 0 else None
        except UnicodeDecodeError:
            return None

    refusals, warnings = leanstyle.check(root, files, base_text, set(index.lean_names),
                                         backlog=everything)
    return problems + refusals, warnings


def preflight(root: Path, base: str | None = None, everything: bool = False) -> list[str]:
    """Every problem in what the branch changes, or in the whole tree: what `report` refuses."""
    return report(root, base, everything)[0]
