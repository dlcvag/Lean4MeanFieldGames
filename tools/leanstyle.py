"""Text checks of Lean files, made before anything is compiled.

The conventions of `AGENTS.md` that can be read off a file's text are checked here, in seconds and
with no build: the copyright header, the module docstring, the line and file lengths, the namespace,
docstrings, raised heartbeat limits, file-level universes, and a target theorem whose signature
isn't its challenge's. What needs elaboration (unused variables, deprecated names, bad `simp`
lemmas) is left to the build's own linters.

A finding is a refusal or a warning. Only what a branch adds is reported: a finding that the file
already had where the branch started is the backlog's, and touching the file doesn't make it the
branch's. The checks on declarations read text, so an unusual layout can mislead them, and they
are warnings for that reason.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path

import project

MAX_COLUMNS = 100
LONG_FILE = 1000  # "Keep files under about 1,000 lines": a warning here,
TOO_LONG_FILE = 1500  # and a refusal here.
HEADER = re.compile(r"\A/-\nCopyright \(c\) \d{4} [^\n]+\n(?:[^\n]*\n)*?"
                    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
                    r"Authors: [^\n]+\n-/\n")
MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|public|unsafe|partial)\s+)*"
ATTRIBUTES = r"(?:@\[[^\n]*\]\s*)*"
DECLARATION = re.compile(
    rf"^({ATTRIBUTES}{MODIFIERS})(theorem|lemma|def|abbrev|structure|class|inductive)\s+"
    r"([^\s:({\[⦃]+)", re.M)
DEFINITIONS = ("def", "abbrev", "structure", "class", "inductive")
SCOPE = re.compile(r"^(namespace|section|end)\b[ \t]*([^\s]*)", re.M)
HEARTBEATS = re.compile(r"set_option\s+(?:synthInstance\.)?maxHeartbeats\s+\d+")
UNIVERSE = re.compile(r"^universe\s+[^\n]+", re.M)


@dataclass(frozen=True)
class Finding:
    rule: str
    key: str  # What tells this finding from another of its rule, and from the backlog's.
    refuse: bool
    text: str
    line: int = 0

    def render(self, rel: str) -> str:
        place = f"{rel}:{self.line}" if self.line else rel
        return f"{place}: {self.text}"


def lean_file(root: Path, rel: str) -> tuple[Path, list[str]] | None:
    """The source folder a Lean file of the project is in, and its module path below that folder.
    None for any other file: the checkers of `tools/lean`, vendored code, a package's build."""
    if not rel.endswith(".lean"):
        return None
    parts = rel.split("/")
    base = root
    if parts[:1] == [project.PACKAGES] and len(parts) > 2:
        base, parts = root / parts[0] / parts[1], parts[2:]
    if parts[:1] == ["lean"] and len(parts) > 1:
        return base, parts[1:]
    if parts[:1] == ["Challenges"] and len(parts) > 1:
        return base, parts
    return None


def scan(text: str) -> tuple[list[tuple[int, int, bool]], list[tuple[int, int]]]:
    """Every comment of `text` as (start, end, is a docstring), and every string literal as
    (start, end). Block comments nest, and a comment mark inside a string isn't one."""
    found: list[tuple[int, int, bool]] = []
    strings: list[tuple[int, int]] = []
    i, n = 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "--":
            end = text.find("\n", i)
            end = n if end < 0 else end
            found.append((i, end, False))
            i = end
        elif two == "/-":
            depth, j = 1, i + 2
            while j < n and depth:
                if text[j:j + 2] == "/-":
                    depth, j = depth + 1, j + 2
                elif text[j:j + 2] == "-/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            found.append((i, j, text[i:i + 3] == "/--" and text[i:i + 4] != "/--/"))
            i = j
        elif text[i] == "'" and (text[i + 2:i + 3] == "'" or text[i + 1:i + 4:2] == "\\'"):
            i += 3 if text[i + 2:i + 3] == "'" else 4  # A character literal, such as '"'.
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            strings.append((i, min(j + 1, n)))
            i = j + 1
        else:
            i += 1
    return found, strings


def comments(text: str) -> list[tuple[int, int, bool]]:
    return scan(text)[0]


def code_of(text: str) -> tuple[str, list[tuple[int, int, bool]]]:
    """`text` with each comment and string literal replaced by spaces, so that positions and lines
    are unchanged, and its comments."""
    spans, strings = scan(text)
    chars = list(text)
    for start, end, *_ in spans + strings:
        for k in range(start, end):
            if chars[k] != "\n":
                chars[k] = " "
    return "".join(chars), spans


def line_of(text: str, position: int) -> int:
    return text.count("\n", 0, position) + 1


def declarations(code: str) -> list[tuple[int, str, str, str, str]]:
    """The declarations that start a line of `code`, which has no comments, each as (position,
    modifiers, keyword, the name as written, the full name by the open namespaces)."""
    scopes = [(m.start(), m.group(1), m.group(2)) for m in SCOPE.finditer(code)]
    found = []
    stack: list[tuple[str, str]] = []
    k = 0
    for m in DECLARATION.finditer(code):
        while k < len(scopes) and scopes[k][0] < m.start():
            _, word, name = scopes[k]
            if word == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((word, name))
            k += 1
        name = m.group(3)
        space = [n for word, n in stack if word == "namespace" and n]
        full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(space + [name])
        found.append((m.start(), m.group(1), m.group(2), name, full))
    return found


def has_docstring(code: str, spans: list[tuple[int, int, bool]], position: int) -> bool:
    """Whether a docstring ends just before the declaration at `position`."""
    before = [s for s in spans if s[1] <= position]
    return bool(before) and before[-1][2] and not code[before[-1][1]:position].strip()


def signature(code: str, name: str) -> str | None:
    """The statement of the theorem whose written name is `name`, from its name to the `:=` that
    starts its proof, with white space normalized. None if the file doesn't state it."""
    m = re.search(rf"^{ATTRIBUTES}{MODIFIERS}(?:theorem|lemma)\s+{re.escape(name)}(?![\w.'!?])",
                  code, re.M)
    if not m:
        return None
    end = re.search(r":=|^\s*\||\bwhere\b", code[m.end():], re.M)
    body = code[m.end():m.end() + end.start()] if end else code[m.end():]
    return " ".join(body.split())


def findings(module: list[str], text: str, main_names: set[str]) -> list[Finding]:
    """What is wrong in one Lean file. `module` is its path below `lean/` or from `Challenges/`,
    and `main_names` are the declarations the notes name, whose theorems need docstrings."""
    found: list[Finding] = []
    lines = text.split("\n")
    if not HEADER.match(text):
        found.append(Finding("header", "", True,
                             "the file doesn't start with the copyright header of AGENTS.md "
                             "(`Copyright (c) <year> …`, the Apache line, `Authors: …`)"))
    code, spans = code_of(text)
    if not any(text.startswith("/-!", s) for s, _, _ in spans):
        found.append(Finding("module-doc", "", True, "the file has no module docstring (`/-! … -/`)"))
    for number, line in enumerate(lines, 1):
        if len(line) > MAX_COLUMNS and "http" not in line:
            found.append(Finding("long-line", line.rstrip(), True,
                                 f"the line has {len(line)} columns, over {MAX_COLUMNS}", number))
    count = len(lines) - (1 if lines and not lines[-1] else 0)
    if count > TOO_LONG_FILE:
        found.append(Finding("too-long", "", True,
                             f"the file has {count} lines, over {TOO_LONG_FILE}: split it"))
    elif count > LONG_FILE:
        found.append(Finding("long", "", False,
                             f"the file has {count} lines, over about {LONG_FILE}: consider "
                             f"splitting it"))
    for m in HEARTBEATS.finditer(code):
        found.append(Finding("heartbeats", " ".join(m.group(0).split()), False,
                             f"`{' '.join(m.group(0).split())}` raises a limit: say why in a "
                             f"comment, or make the proof cheaper", line_of(code, m.start())))
    for m in UNIVERSE.finditer(code):
        found.append(Finding("universe", m.group(0).strip(), False,
                             "a file-level `universe`: use `Type*`, or bind the universe in the "
                             "statement", line_of(code, m.start())))
    path = [p for p in module if p not in ("Spec", "Interface")]
    if path[:1] == ["Challenges"]:
        path = path[1:]
    path[-1:] = [path[-1][:-len(".lean")]]
    first = next((m.group(2) for m in SCOPE.finditer(code) if m.group(1) == "namespace"), None)
    names = first.split(".") if first else []
    if len(path) > 1:  # A library's root module only imports the others.
        if first is None:
            found.append(Finding("namespace", "", False, "the file opens no namespace"))
        elif not (path[:len(names)] == names or names[:len(path) - 1] == path[:-1]):
            found.append(Finding("namespace", first, False,
                                 f"the namespace `{first}` is neither a prefix of the file's "
                                 f"module, `{'.'.join(path)}`, nor inside its chapter"))
    for position, modifiers, keyword, name, full in declarations(code):
        if "private" in modifiers.split() or has_docstring(code, spans, position):
            continue
        if keyword in DEFINITIONS:
            found.append(Finding("docstring", full, False,
                                 f"`{keyword} {name}` has no docstring", line_of(code, position)))
        elif full in main_names:
            found.append(Finding("docstring", full, False,
                                 f"`{keyword} {name}` is named by a note and has no docstring",
                                 line_of(code, position)))
    return found


def module_file(base: Path, module: str) -> Path:
    parts = module.split(".")
    folder = base if parts[0] == "Challenges" else base / "lean"
    return folder.joinpath(*parts).with_suffix(".lean")


def signature_findings(root: Path, changed: set[str]) -> list[tuple[str, Finding]]:
    """For each challenge configuration whose challenge or solution file is among `changed`, the
    targets that both files state, and state differently as text. The checker compares the
    elaborated statements after compiling; this catches the plain slip beforehand."""
    found: list[tuple[str, Finding]] = []
    for base in project.source_roots(root):
        for path in sorted((base / "Challenges").rglob("*.json")):
            try:
                config = json.loads(path.read_text(encoding="utf-8"))
                challenge = module_file(base, config["challenge_module"])
                solution = module_file(base, config["solution_module"])
                names = [n for n in config["theorem_names"] if isinstance(n, str)]
            except (OSError, ValueError, KeyError, TypeError, AttributeError):
                continue
            rels = {str(p.relative_to(root)) for p in (challenge, solution) if p.is_file()}
            if len(rels) < 2 or not rels & changed:
                continue
            codes = []
            for file in (challenge, solution):
                codes.append(code_of(file.read_text(encoding="utf-8"))[0])
            for name in names:
                short = name.rsplit(".", 1)[-1]
                stated = [signature(code, short) for code in codes]
                if None not in stated and stated[0] != stated[1]:
                    m = re.search(rf"(?:theorem|lemma)\s+{re.escape(short)}(?![\w.'!?])", codes[1])
                    found.append((str(solution.relative_to(root)), Finding(
                        "signature", name, False,
                        f"`{short}` isn't written as in its challenge, "
                        f"{challenge.relative_to(root)}: copy the challenge's signature",
                        line_of(codes[1], m.start()) if m else 0)))
    return found


def check(root: Path, files: list[str], base_text, main_names: set[str],
          backlog: bool = False) -> tuple[list[str], list[str]]:
    """The refusals and the warnings for the Lean files among `files`. `base_text(rel)` gives a
    file's text where the branch started, or None for a new file, and what the file already had
    there isn't reported. With `backlog`, everything is reported, as warnings: it is a list of what
    the tree has, not a verdict on a branch."""
    refusals: list[str] = []
    warnings: list[str] = []
    lean = [(rel, at) for rel in files if (at := lean_file(root, rel))]
    for rel, (_, module) in lean:
        try:
            text = (root / rel).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            refusals.append(f"{rel}: can't be read: {error}")
            continue
        old = None if backlog else base_text(rel)
        known = {(f.rule, f.key) for f in findings(module, old, main_names)} if old else set()
        for finding in findings(module, text, main_names):
            if (finding.rule, finding.key) in known:
                continue
            (refusals if finding.refuse and not backlog else warnings).append(finding.render(rel))
    for rel, finding in signature_findings(root, {rel for rel, _ in lean}):
        warnings.append(finding.render(rel))
    return refusals, warnings
