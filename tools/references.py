"""A note's references: where a human-written text states the result, and how the note differs.

A note's `## References` section, written by hand, has one entry for each text that states the
result, in this form:

    - [@brezisFunctionalAnalysisSobolev2010, Theorem 4.1, p. 90] restricted: what the note
      leaves out or changes. Anchor: "monotone convergence theorem, Beppo Levi".

The key is the bibliography key, and must be in the note's `sources` too. The locus says where in
the text the result is, in words with no math or TeX, since the book puts it in `\\cite[...]`,
and ends with its printed page, `p. 90`, or pages, `pp. 94-95`. The
relation says how the note's statement compares with the text's:

- `exact`: the same statement, up to notation;
- `restricted`: a special case of it, with stronger hypotheses or a weaker conclusion;
- `generalized`: it implies the text's, with weaker hypotheses or a stronger conclusion;
- `variant`: neither, such as a reformulation or a different but related statement.

After the colon come the deviations, which only `exact` may leave out. A misprint the note
corrects belongs there and in `paper_registry/misprints/`. The anchor, which is optional, is a
few words of the text, printed on that page, that identify the result, such as its name or the
first words of its statement. Where the text is held in `literature/` and listed in
`bibliography/holdings.toml`, `mfg.py references` finds the page and checks that the anchor is on
it, after normalizing ligatures, quotes, hyphenation, white space and case. A note with no printed
source has the tag `project-lemma`, and may cite a text it is based on only as `variant`.

Lines that continue an entry are indented. The section's other lines are free text, which is
allowed before the first entry.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import tomllib
import unicodedata
from pathlib import Path

RELATIONS = ("exact", "restricted", "generalized", "variant")
ENTRY = re.compile(r"- \[@([^,\]\s]+)(?:,\s*([^\]]*))?\]\s*(?:(\w[\w-]*)\s*:)?\s*(.*)", re.S)
ANCHOR = re.compile(r"\s*Anchor:\s*\"([^\"]+)\"\.?\s*$")
PAGES = re.compile(r"\bpp?\.\s*(\d+)(?:\s*[-–]\s*(\d+))?\s*$")
HOLDINGS = ("bibliography", "holdings.toml")


def entries(text: str) -> list[dict]:
    """The entries of a References section, each with its key, locus, pages, relation,
    deviations and anchor, and the problems with its form."""
    blocks: list[str] = []
    for line in text.splitlines():
        if line.startswith("- "):
            blocks.append(line)
        elif blocks and line.startswith((" ", "\t")) and line.strip():
            blocks[-1] += " " + line.strip()
        elif line.strip() and blocks:
            blocks.append(line)  # Free text after the entries: a problem, below.
    out = []
    for block in blocks:
        match = ENTRY.fullmatch(block.strip())
        if not match:
            out.append({"text": block.strip(), "problems": ["isn't an entry: `- [@key, locus] "
                                                            "relation: deviations`"]})
            continue
        key, locus, relation, rest = match.groups()
        locus = (locus or "").strip()
        anchor = None
        found = ANCHOR.search(rest)
        if found:
            anchor = found.group(1)
            rest = rest[:found.start()]
        pages = PAGES.search(locus)
        entry = {"key": key, "locus": locus, "relation": relation or "",
                 "deviations": rest.strip(), "anchor": anchor,
                 "pages": [int(pages.group(1)), int(pages.group(2) or pages.group(1))]
                 if pages else None,
                 "problems": []}
        problems = entry["problems"]
        if not locus:
            problems.append("has no locus, such as `Theorem 4.1, p. 90`")
        elif not pages:
            problems.append("has no printed page at the end of its locus, such as `p. 90`")
        if any(c in locus for c in "$\\"):
            # The locus is the optional argument of the book's `\cite[...]`, where math breaks
            # the LaTeX build: write `weak Lp`, not `weak $L^p$`.
            problems.append("has math or TeX in its locus, which the book's `\\cite[...]` can't "
                            "take: write it in words, such as `weak Lp`")
        if relation not in RELATIONS:
            problems.append(f"has the relation {relation!r}, not one of {', '.join(RELATIONS)}")
        elif relation != "exact" and not entry["deviations"]:
            problems.append(f"is {relation} but names no deviation")
        out.append(entry)
    return out


def problems(note, keys: set[str]) -> list[str]:
    """What is wrong with a note's References section, as text: nothing if it has none."""
    if "References" not in note.sections:
        return []
    out = []
    found = entries(note.sections["References"])
    sources = set(note.front.get("sources", []))
    if not found:
        out.append("References has no entry")
    for i, entry in enumerate(found, 1):
        name = f"reference {i}" + (f" ({entry['key']})" if entry.get("key") else "")
        out += [f"{name} {p}" for p in entry["problems"]]
        key = entry.get("key")
        if key and key not in keys:
            out.append(f"{name} isn't in the bibliography")
        elif key and key not in sources:
            out.append(f"{name} isn't in the note's sources")
    if "project-lemma" in note.front.get("tags", []):
        for entry in found:
            if entry.get("relation") in RELATIONS and entry["relation"] != "variant":
                out.append(f"is a project lemma, with no printed source, but is "
                           f"{entry['relation']} to {entry['key']}: only `variant` may be cited")
    return out


def short_name(entry: dict, bib: dict[str, str]) -> str:
    """How a reader names the text: its authors' surnames and its year, as in "Brezis (2011)"."""
    authors = [a.strip() for a in re.split(r"\s+and\s+", bib.get("author", "")) if a.strip()]
    names = [a.split(",")[0].strip("{} ") if "," in a else a.split()[-1].strip("{} ")
             for a in authors]
    who = (names[0] if len(names) == 1 else
           f"{names[0]} and {names[1]}" if len(names) == 2 else
           f"{names[0]} et al." if names else entry["key"])
    return f"{who} ({bib['year']})" if bib.get("year") else who


def citation_locus(note) -> dict[str, str]:
    """For each key the References section names, its loci, for `\\cite[...]`."""
    out: dict[str, list[str]] = {}
    for entry in entries(note.sections.get("References", "")):
        if entry.get("key") and entry.get("locus"):
            out.setdefault(entry["key"], []).append(entry["locus"])
    return {k: "; ".join(v) for k, v in out.items()}


# Checking anchors against the texts held in `literature/`.

def holdings(root: Path) -> dict:
    path = root.joinpath(*HOLDINGS)
    return tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}


def normalize(text: str) -> str:
    """Text as the anchor check compares it: ligatures and quotes made plain, words broken at a
    line's end joined, white space collapsed, and case folded."""
    text = unicodedata.normalize("NFKC", text)
    text = text.translate(str.maketrans({"‘": "'", "’": "'", "“": '"',
                                         "”": '"', "–": "-", "—": "-"}))
    text = re.sub(r"(\w)-\s*\n\s*(\w)", r"\1\2", text)
    return re.sub(r"\s+", " ", text).strip().casefold()


def page_text(literature: Path, held: dict, page: int) -> str | None:
    """The text of one PDF page of a held text: from its text file, where `text` names one with
    `=== PDF page N ===` markers (for a scan), or from the PDF with `pdftotext`. None if it can't
    be read here."""
    if held.get("text"):
        path = literature / held["text"]
        if not path.exists():
            return None
        pages = re.split(r"^=== PDF page (\d+) ===$", path.read_text(encoding="utf-8"),
                         flags=re.M)
        for number, body in zip(pages[1::2], pages[2::2]):
            if int(number) == page:
                return body
        return ""
    path = literature / held["file"]
    if not path.exists() or not shutil.which("pdftotext"):
        return None
    result = subprocess.run(["pdftotext", "-f", str(page), "-l", str(page), str(path), "-"],
                            capture_output=True, text=True)
    return result.stdout if result.returncode == 0 else None


def check_anchor(entry: dict, literature: Path, held_all: dict) -> tuple[str, str]:
    """Whether an entry's anchor is printed on its pages: `verified`, `not found`, or
    `unchecked` with the reason."""
    if not entry.get("anchor"):
        return "unchecked", "it has no anchor"
    held = held_all.get(entry["key"])
    if not held:
        return "unchecked", "the text isn't listed in bibliography/holdings.toml"
    if not entry.get("pages"):
        return "unchecked", "it has no page"
    if "volumes" in held:
        volume = re.match(r"Vol\. ([IVX]+|\d+),", entry.get("locus", ""))
        if not volume or volume.group(1) not in held["volumes"]:
            return "unchecked", ("the locus doesn't begin with one of its volumes, "
                                 + ", ".join(f"Vol. {v}," for v in held["volumes"]))
        held = held["volumes"][volume.group(1)]
    first, last = entry["pages"]
    wanted = normalize(entry["anchor"])
    texts = []
    for printed in range(first, last + 1):
        text = page_text(literature, held, printed + held.get("page_offset", 0))
        if text is None:
            return "unchecked", "the text isn't in literature/ here"
        texts.append(text)
    if wanted in normalize("\n".join(texts)):
        return "verified", ""
    return "not found", (f"the anchor isn't printed on p. {first}" if first == last
                         else f"the anchor isn't printed on pp. {first}-{last}")
