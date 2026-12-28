"""Read the project's files: notes, tasks, reviews, challenges and the bibliography.

Each note's front matter has lines of the form `key: <JSON value>`. This is valid YAML that Obsidian
reads, and the standard library can parse it, so anything else is rejected.
"""
from __future__ import annotations

import hashlib
import json
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

LIBRARIES = ("AnalysisBase", "PDEBase", "NumericsBase", "MFG", "Papers")
# The foundation libraries: Parts IA, IB and IC. Their theorems wait only for the agent audit, and
# the proof-first exception and the Mathlib exemption apply to them alone (plan.md, section 7).
FOUNDATIONS = ("AnalysisBase", "PDEBase", "NumericsBase")
SYSTEM_FAMILY = {"claude": "anthropic", "codex": "openai", "antigravity": "google"}
GENERATED_START = "<!-- generated:start -->"
GENERATED_END = "<!-- generated:end -->"


class NoteError(ValueError):
    pass


@dataclass
class Note:
    id: str
    path: Path
    library: str
    chapter: str
    front: dict
    sections: dict[str, str] = field(default_factory=dict)

    @property
    def type(self) -> str:
        return self.front.get("type", "")

    @property
    def title(self) -> str:
        return self.front.get("title", "")

    @property
    def lean(self) -> list[str]:
        return self.front.get("lean", [])

    @property
    def statement(self) -> str:
        return self.sections.get("Statement", "").strip()

    @property
    def links(self) -> list[str]:
        return re.findall(r"\[\[([^\]|]+)(?:\|[^\]]*)?\]\]", self.statement)


def parse_front_matter(lines: list[str]) -> dict:
    front = {}
    for line in lines:
        key, sep, value = line.partition(":")
        if not sep or not re.fullmatch(r"[a-z_]+", key):
            raise NoteError(f"front matter line isn't `key: <JSON value>`: {line!r}")
        try:
            front[key] = json.loads(value.strip())
        except json.JSONDecodeError as e:
            raise NoteError(f"front matter value isn't JSON: {line!r}") from e
    return front


def parse_note_text(text: str) -> tuple[dict, dict[str, str]]:
    lines = text.splitlines()
    if not lines or lines[0] != "---" or "---" not in lines[1:]:
        raise NoteError("note has no front matter")
    end = lines.index("---", 1)
    front = parse_front_matter(lines[1:end])
    body = "\n".join(lines[end + 1:]).split(GENERATED_START)[0]
    sections: dict[str, str] = {}
    current = None
    for line in body.splitlines():
        heading = re.fullmatch(r"## (.+)", line)
        if heading:
            current = heading.group(1)
            sections[current] = ""
        elif current:
            sections[current] += line + "\n"
    return front, sections


def load_notes(root: Path) -> dict[str, Note]:
    notes: dict[str, Note] = {}
    for library in LIBRARIES:
        for path in sorted((root / "vault" / library).rglob("*.md")):
            front, sections = parse_note_text(path.read_text(encoding="utf-8"))
            chapter = path.relative_to(root / "vault" / library).parts[0]
            notes[path.stem] = Note(path.stem, path, library, chapter, front, sections)
    return notes


def load_tasks(root: Path) -> dict[str, dict]:
    tasks = {}
    for path in sorted((root / "tasks").glob("*.toml")):
        if not path.name.startswith("_"):
            task = tomllib.loads(path.read_text(encoding="utf-8"))
            tasks[task["id"]] = task
    return tasks


# The project map. Parts, chapters and papers have one logical structure across Lean, challenges,
# notes and book, but not one physical layout: the library's Lean is in `lean/` and `Challenges/`,
# and each paper's is in its own package, `examples/<Slug>/`, with the same two folders inside
# (plan.md, section 2, "Paper packages"). Everything that turns a module into a file, or lists
# modules, goes through the functions below, so that this is the only place that knows where.
PACKAGES = "examples"


def paper_packages(root: Path) -> dict[str, Path]:
    """Each paper's package folder, by slug: the folders of `examples/`. `mfg.py check` requires
    each to be a Lake package for a registered paper."""
    folder = root / PACKAGES
    if not folder.is_dir():
        return {}
    return {p.name: p for p in sorted(folder.iterdir()) if p.is_dir() and not p.name.startswith(".")}


def package_of(module: str) -> str | None:
    """The slug of the paper a module belongs to, by its name alone: `Papers.<Slug>.…` or
    `Challenges.Papers.<Slug>.…`. None for the library's modules."""
    parts = module.split(".")
    if parts[:1] == ["Challenges"]:
        parts = parts[1:]
    return parts[1] if parts[:1] == ["Papers"] and len(parts) > 2 else None


def source_roots(root: Path) -> list[Path]:
    """The folders that hold a `lean/` and a `Challenges/` tree: the library, then each paper."""
    return [root, *paper_packages(root).values()]


def library_roots(root: Path) -> list[str]:
    """The libraries that have a root module, `lean/<Library>.lean`. `Papers` has none, since each
    paper is its own package."""
    return [library for library in LIBRARIES if (root / "lean" / f"{library}.lean").is_file()]


def load_challenges(root: Path) -> dict[str, dict]:
    """Challenge configurations, by challenge module, of the library and of every paper."""
    configs = {}
    for base in source_roots(root):
        for path in sorted((base / "Challenges").rglob("*.json")):
            config = json.loads(path.read_text(encoding="utf-8"))
            config["_path"] = path
            configs[config["challenge_module"]] = config
    return configs


def module_path(root: Path, module: str) -> Path:
    """Where a module's source is, or would be. A paper's modules are in its package."""
    slug = package_of(module)
    base = root / PACKAGES / slug if slug else root
    tree = base if module.startswith("Challenges") else base / "lean"
    return tree.joinpath(*module.split(".")).with_suffix(".lean")


def lean_modules(root: Path, tree: str) -> list[str]:
    """Every module under `lean/` or `Challenges/`, in the library and in every paper's package."""
    modules = []
    for base in source_roots(root):
        within = base / "lean" if tree == "lean" else base
        for path in sorted((base / tree).rglob("*.lean")):
            modules.append(".".join(path.relative_to(within).with_suffix("").parts))
    return sorted(modules)


def lean_files(root: Path) -> list[Path]:
    """Every Lean source file of the libraries, the papers and the challenges."""
    paths: list[Path] = []
    for base in source_roots(root):
        paths += sorted((base / "lean").rglob("*.lean")) + sorted((base / "Challenges").rglob("*.lean"))
    return paths


def package_manifest(root: Path, slug: str) -> dict:
    """The Lake manifest a paper's package must have: the library by path, and the library's own
    pinned packages, inherited. It's derived, so a paper can't drift from the library's pins."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    library = {"type": "path", "scope": "", "name": manifest["name"], "manifestFile": "lake-manifest.json",
               "inherited": False, "dir": "../..", "copy": False, "configFile": "lakefile.toml"}
    return {"version": manifest["version"], "packagesDir": "../../.lake/packages",
            "packages": [library, *({**p, "inherited": True} for p in manifest["packages"])],
            "name": slug, "lakeDir": ".lake", "fixedToolchain": False}


def package_manifest_text(root: Path, slug: str) -> str:
    return json.dumps(package_manifest(root, slug), indent=1) + "\n"


CHAR_LITERAL = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW_STRING = re.compile(r'r(#*)"')


def _continues_name(char: str) -> bool:
    """Whether a character can precede a quote inside a name, as in `f'`, or `∑'` in notation."""
    return char.isalnum() or char in "_'!?." or ord(char) > 0x7F


def mask_lean(text: str) -> str:
    """Lean source with comments, strings and character literals blanked, and the marks of `«»`
    names removed, keeping their text. Newlines stay, so offsets and line numbers don't change.

    Block comments nest, as in Lean, and a comment marker inside a string doesn't count, nor a
    string's quote inside a comment. Only a scan of what's left can be trusted to see code.
    """
    out = list(text)
    n = len(text)

    def blank(start: int, end: int) -> None:
        for k in range(start, min(end, n)):
            if out[k] != "\n":
                out[k] = " "

    i = 0
    while i < n:
        c = text[i]
        before = text[i - 1] if i else " "
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            blank(i, end)
            i = end
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif c == "r" and not _continues_name(before) and RAW_STRING.match(text, i):
            hashes = RAW_STRING.match(text, i).group(1)
            end = text.find('"' + hashes, i + 2 + len(hashes))
            end = n if end < 0 else end + 1 + len(hashes)
            blank(i, end)
            i = end
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            blank(i, j + 1)
            i = j + 1
        elif c == "'" and not _continues_name(before) and CHAR_LITERAL.match(text, i):
            end = CHAR_LITERAL.match(text, i).end()
            blank(i, end)
            i = end
        elif c == "«":
            end = text.find("»", i)
            end = n if end < 0 else end
            out[i] = " "
            if end < n:
                out[end] = " "
            i = end + 1
        else:
            i += 1
    return "".join(out)


def header_imports(text: str) -> list[str]:
    """The modules a Lean file imports. The header is read token by token after masking, so a
    comment can't hide an import, and two imports on one line are both found."""
    # A dotted name stays one token once the marks of `«Batteries».Data` are gone.
    tokens = re.sub(r"(?<=\S) +(?=\.)|(?<=\.) +(?=\S)", "", mask_lean(text)).split()
    imports = []
    i = 0
    if tokens[:1] == ["module"]:
        i = 1
    if tokens[i:i + 1] == ["prelude"]:
        i += 1
    while i < len(tokens):
        j = i
        while j < len(tokens) and tokens[j] in ("public", "meta", "private"):
            j += 1
        if j >= len(tokens) or tokens[j] != "import":
            break
        j += 1
        if j < len(tokens) and tokens[j] == "all":
            j += 1
        if j < len(tokens):
            imports.append(tokens[j])
        i = j + 1
    return imports


def bibliography_keys(root: Path, proposed: bool = False) -> set[str]:
    """Keys of the canonical bibliography, with those only proposed so far if asked for."""
    keys: set[str] = set()
    for path in (root / "bibliography").glob("*.bib"):
        if proposed or path.name != "proposed.bib":
            text = path.read_text(encoding="utf-8", errors="replace")
            keys |= set(re.findall(r"(?m)^@\w+\s*\{\s*([^,\s]+)\s*,", text))
    return keys


def bibliography_entry(root: Path, key: str) -> dict[str, str]:
    """The fields of one canonical bibliography entry, or nothing if it isn't there."""
    for path in sorted((root / "bibliography").glob("*.bib")):
        if path.name == "proposed.bib":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        match = re.search(r"(?m)^@\w+\s*\{\s*" + re.escape(key) + r"\s*,", text)
        if not match:
            continue
        fields, depth, start = {}, 1, match.end()
        end = start
        while end < len(text) and depth:
            depth += {"{": 1, "}": -1}.get(text[end], 0)
            end += 1
        for name, value in re.findall(r"(?m)^\s*(\w+)\s*=\s*(\{.*\}|\S+?),?\s*$", text[start:end - 1]):
            fields[name.lower()] = value[1:-1] if value.startswith("{") else value
        return fields
    return {}


def display_authors(field: str) -> str:
    """BibTeX's "Last, First and Last, First" as "First Last and First Last"."""
    names = [n.strip() for n in re.split(r"\s+and\s+", field) if n.strip()]
    shown = [" ".join(reversed([p.strip() for p in n.split(",", 1)])) if "," in n else n
             for n in names]
    if len(shown) > 2:
        return ", ".join(shown[:-1]) + " and " + shown[-1]
    return " and ".join(shown)


def pins(root: Path) -> dict[str, str]:
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    revs = {p["name"]: p["rev"] for p in manifest["packages"] if not p.get("inherited")}
    pin = {"lean": (root / "lean-toolchain").read_text(encoding="utf-8").strip(), "mathlib": revs["mathlib"]}
    # Other direct dependencies, such as TauCeti, are part of what a statement means.
    pin |= {name: rev for name, rev in sorted(revs.items()) if name != "mathlib"}
    return pin


def paper_source(root: Path, note: Note) -> dict | None:
    """For a paper's theorem, the source version and recorded correspondence, which its fingerprint
    covers (section 7 of plan.md). None for every other note, whose fingerprint has no such part."""
    if note.library != "Papers" or note.type != "theorem":
        return None
    path = root / "paper_registry" / f"{note.chapter}.toml"
    record = tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    entries = sorted([t.get("label", ""), t.get("correspondence", ""), t.get("derivation", "")]
                     for t in record.get("theorem", []) if t.get("note") == note.id)
    return {"paper": note.chapter, "arxiv": record.get("arxiv", ""),
            "source_sha256": record.get("source_sha256", ""), "correspondence": entries}


def fingerprint(note: Note, declarations: list[dict], pin: dict[str, str],
                paper: dict | None = None) -> str:
    """What an approval covers: exact formal meaning, the pins, and the note's Statement. For a
    paper's theorem it also covers `paper`, from `paper_source`: the source version and the
    recorded correspondence, so that a new source file or a changed claim about how the formal
    statement relates to the paper's needs a new review.

    The English wording of definitions a theorem uses isn't included, since those notes have their
    own approvals, and the book withholds a theorem until they're approved.
    """
    content = {
        "statement_text": note.statement,
        "pins": pin,
        # Waiving your review depends on this claim, so it's part of what's approved.
        "restates_mathlib": note.front.get("restates_mathlib", ""),
        "declarations": [
            {
                "kind": d["kind"],
                "level_params": d["level_params"],
                "statement": d["statement"],
                # Each body keeps its name. Otherwise, swapping two definitions' bodies goes unseen.
                "local_closure": sorted([x["name"], x["data"]] for x in d["local_closure"]),
                "boundary": sorted(d["boundary"]),
            }
            for d in declarations
        ],
    }
    if paper is not None:  # Absent otherwise, so that no other note's fingerprint changes.
        content["paper"] = paper
    blob = json.dumps(content, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def load_refutation(root: Path, note_id: str) -> dict | None:
    path = root / "refutations" / f"{note_id}.json"
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None


def input_hash(root: Path) -> str:
    """A hash of everything the compiled Lean and the checkers' results depend on."""
    paths = [root / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                                      "Challenges.lean")]
    for folder, pattern in (("lean", "*.lean"), ("Challenges", "*.lean"), ("Challenges", "*.json"),
                            ("tools/lean", "*.lean"), ("refutations", "*.json")):
        paths += (root / folder).rglob(pattern)
    for package in paper_packages(root).values():
        paths += [package / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
        for folder, pattern in (("lean", "*.lean"), ("Challenges", "*.lean"), ("Challenges", "*.json")):
            paths += (package / folder).rglob(pattern)
    digest = hashlib.sha256()
    for path in sorted(paths):
        if path.is_file():
            digest.update(str(path.relative_to(root)).encode("utf-8"))
            digest.update(path.read_bytes())
    # The export looks up the names the notes request, so a note naming a new declaration, such as
    # an upstream one, needs a new export even when no Lean changed.
    notes = load_notes(root).values()
    requested = {n for note in notes for n in note.lean}
    requested |= {str(note.front["restates_mathlib"]) for note in notes
                  if note.front.get("restates_mathlib")}
    digest.update("\n".join(sorted(requested)).encode("utf-8"))
    return digest.hexdigest()


def load_reviews(root: Path, note_id: str) -> list[dict]:
    path = root / "reviews" / f"{note_id}.json"
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else []


def save_review(root: Path, note_id: str, entry: dict) -> None:
    entries = load_reviews(root, note_id) + [entry]
    path = root / "reviews" / f"{note_id}.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(entries, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
