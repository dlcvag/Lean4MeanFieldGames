"""The front page of each paper's package, computed from the records: no build and no export.

A reader who opens `examples/<Slug>/` asks first what is proved there. The answer is in
`docs/ledger.csv` and `paper_registry/<Slug>.toml`, and a README written by hand went out of date
with every landing: on 7 December 2026 one still said "Nothing is proved in this package" of a
paper whose four main theorems were proved, checked against the challenge and approved.

`python3 tools/mfg.py papers` prints each package's status block, `--write` puts it between the
two marker comments of the package's `README.md` and writes `formalization.yaml` beside it, and
`--check` exits 1 if either is out of date. A landing writes them, as it does the state block of
`AGENTS.md`. Standard library only.
"""
from __future__ import annotations

import csv
import json
import re
import tomllib
from pathlib import Path

START = "<!-- paper-status:start -->"
END = "<!-- paper-status:end -->"
PACKAGES = "examples"
METADATA = "formalization.yaml"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
# What a registry record may say of a result, other than that it is the paper's.
DIVERGENT = ("restricted", "generalized", "mismatch")
WITNESS = re.compile(r"\b(counter-?example|example|witness)", re.IGNORECASE)
LINK = re.compile(r"\[\[([^\]|#]+)")
# A proof module that exhibits data: that the hypotheses can hold together, or that one is needed.
WITNESS_MODULE = re.compile(r"^(NonVacuity|Witness|Example|Counterexample)")


def packages(root: Path) -> dict[str, Path]:
    folder = root / PACKAGES
    if not folder.is_dir():
        return {}
    return {p.name: p for p in sorted(folder.iterdir()) if p.is_dir() and not p.name.startswith(".")}


def ledger(root: Path, slug: str) -> list[dict]:
    """The paper's rows of the ledger, in the ledger's order."""
    path = root / "docs" / "ledger.csv"
    if not path.is_file():
        return []
    with path.open(encoding="utf-8", newline="") as handle:
        return [row for row in csv.DictReader(handle)
                if row.get("part") == "Papers" and row.get("chapter") == slug]


def record(root: Path, slug: str) -> dict:
    path = root / "paper_registry" / f"{slug}.toml"
    return tomllib.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}


def note_text(root: Path, slug: str, note: str) -> str:
    path = root / "vault" / "Papers" / slug / f"{note}.md"
    return path.read_text(encoding="utf-8") if path.is_file() else ""


def summary_of(text: str) -> str:
    """A note's `summary`, which its front matter gives as a JSON string."""
    found = re.search(r"^summary:\s*(.+)$", text, re.MULTILINE)
    if not found:
        return ""
    try:
        return str(json.loads(found.group(1)))
    except json.JSONDecodeError:
        return found.group(1).strip().strip('"')


def witness_modules(root: Path, slug: str) -> list[dict]:
    """The package's proof modules named as witnesses, each with the title of its module docstring."""
    folder = root / PACKAGES / slug / "lean" / "Papers" / slug
    found = []
    for path in sorted(folder.rglob("*.lean")) if folder.is_dir() else []:
        if WITNESS_MODULE.match(path.stem):
            title = re.search(r"^# (.+)$", path.read_text(encoding="utf-8"), re.MULTILINE)
            found.append({"file": str(path.relative_to(root / PACKAGES / slug)),
                          "says": title.group(1).strip() if title else ""})
    return found


def pins(root: Path) -> dict[str, str]:
    """The Lean version and Mathlib's revision, as the library pins them."""
    out = {"toolchain": "", "mathlib": ""}
    toolchain, manifest = root / "lean-toolchain", root / "lake-manifest.json"
    if toolchain.is_file():
        out["toolchain"] = toolchain.read_text(encoding="utf-8").strip()
    if manifest.is_file():
        for package in json.loads(manifest.read_text(encoding="utf-8")).get("packages", []):
            if package.get("name") == "mathlib":
                out["mathlib"] = package.get("rev", "")
    return out


def proof_status(row: dict) -> str:
    """Whether the result is proved here, in the three words the project keeps apart: compiled,
    checked against the challenge, reviewed. This is the first of them and the second."""
    evidence = row.get("formal_evidence", "")
    if evidence == "proof checked":
        return "Proved"
    if evidence == "stated":
        return "Open: stated, not proved here"
    if evidence == "no statement":
        return "No challenge states it"
    return evidence or "unknown"


def facts(root: Path, slug: str) -> dict:
    """Everything the front page and the metadata say, as plain data."""
    rows, paper = ledger(root, slug), record(root, slug)
    by_note: dict[str, list[dict]] = {}
    for entry in paper.get("theorem", []):
        if entry.get("note"):
            by_note.setdefault(entry["note"], []).append(entry)
    theorems = [row for row in rows if row["type"] == "theorem"]
    theorem_ids = {row["id"] for row in theorems}
    titles = {row["id"]: row["title"] for row in rows}
    results, witnesses = [], []
    for row in theorems:
        entries = by_note.get(row["id"], [])
        kinds = sorted({e.get("correspondence", "") for e in entries} - {""})
        results.append({
            "note": row["id"], "title": row["title"], "declaration": row["lean_declaration"],
            "solution_module": row["lean_module"], "challenge_module": row["challenge"],
            "proof": row["formal_evidence"], "proof_words": proof_status(row),
            "challenge_check": row["check_result"] or "not run", "review": row["review"],
            "correspondence": kinds})
        if WITNESS.search(row["title"]) or WITNESS.search(row["id"].replace("-", " ")):
            text = note_text(root, slug, row["id"])
            linked = [n for n in dict.fromkeys(LINK.findall(text)) if n in theorem_ids and n != row["id"]]
            witnesses.append({"note": row["id"], "title": row["title"], "summary": summary_of(text),
                              "illustrates": linked, "proof_words": proof_status(row)})
    divergences = [
        {"label": e.get("label", ""), "note": e["note"], "title": titles[e["note"]],
         "correspondence": e["correspondence"], "derivation": " ".join(e.get("derivation", "").split())}
        for e in paper.get("theorem", [])
        if e.get("note") in titles and e.get("correspondence") in DIVERGENT]
    definitions = [row for row in rows if row["type"] == "definition"]
    configs = sorted(str(p.relative_to(root)) for p in
                     (root / PACKAGES / slug / "Challenges" / "Papers" / slug).glob("*.json"))
    return {
        "slug": slug, "paper": paper, "results": results, "witnesses": witnesses,
        "divergences": divergences, "configs": configs, "pins": pins(root),
        "witness_modules": witness_modules(root, slug),
        "definitions": {"total": len(definitions),
                        "approved": sum(1 for row in definitions if row["review"] == "approved")},
        "findings": [{"id": f.get("id", ""), "kind": f.get("kind", ""), "status": f.get("status", ""),
                      "where": " ".join(f.get("where", "").split())} for f in paper.get("finding", [])],
        "recorded": bool(by_note)}


def cell(text: str) -> str:
    """Text that is safe inside one cell of a Markdown table."""
    return " ".join(text.split()).replace("|", "\\|")


def note_link(slug: str, note: str, title: str) -> str:
    return f"[{cell(title)}](../../vault/Papers/{slug}/{note}.md)"


def render(root: Path, slug: str) -> str:
    f = facts(root, slug)
    out = [START, "## Status", ""]
    out.append(f"Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and "
               f"`paper_registry/{slug}.toml`: don't edit between the markers. The same facts are in "
               f"`{METADATA}`, for a program to read.")
    out.append("")
    results = f["results"]
    if not results:
        out.append("The ledger has no theorem of this paper yet.")
    else:
        proved = sum(1 for r in results if r["proof"] == "proof checked")
        passing = sum(1 for r in results if r["challenge_check"] == "pass")
        approved = sum(1 for r in results if r["review"] == "approved")
        out.append(f"Of the {len(results)} results tracked here, {proved} are proved, {passing} pass "
                   f"the comparison with the challenge, and {approved} have an approved statement.")
        out.append("")
        out.append("| Result | Lean declaration | Proof | Challenge comparison | Statement review "
                   "| Correspondence with the paper |")
        out.append("|---|---|---|---|---|---|")
        for r in results:
            kinds = ", ".join(r["correspondence"]) or "not recorded"
            out.append(f"| {note_link(slug, r['note'], r['title'])} | `{r['declaration']}` "
                       f"| {r['proof_words']} | {r['challenge_check']} | {r['review']} | {kinds} |")
        out.append("")
        out.append("**Proof** says whether a proof with the challenge's exact name and statement "
                   "compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. "
                   "**Challenge comparison** is `check_challenge`: the proved statement is the "
                   "challenge's, which states its own definitions and imports Mathlib only. "
                   "**Statement review** is the audit of the statement against the paper by model "
                   "families that didn't write it (section 7 of `plan.md`). **Correspondence** is the "
                   "registry's record: `exact`, `restricted`, `generalized` or `mismatch`.")
        if not f["recorded"]:
            out.append("")
            out.append(f"`paper_registry/{slug}.toml` doesn't yet name the note of any result, so "
                       f"no correspondence is recorded: each note's Fidelity section says how its "
                       f"statement differs from the paper's.")
    d = f["definitions"]
    if d["total"]:
        out.append("")
        out.append(f"The statements rest on {d['total']} definitions of this package, "
                   f"{d['approved']} of them approved: `vault/Papers/{slug}/`.")
    if f["divergences"]:
        out += ["", "### Where a statement differs from the paper", ""]
        for e in f["divergences"]:
            out.append(f"- **{cell(e['label'])}**, {note_link(slug, e['note'], e['title'])} "
                       f"({e['correspondence']}): {e['derivation']}")
    if f["witnesses"] or f["witness_modules"]:
        out += ["", "### Examples and witnesses", ""]
        for m in f["witness_modules"]:
            out.append(f"- [`{m['file']}`]({m['file']})" + (f": {m['says']}." if m["says"] else ""))
        for w in f["witnesses"]:
            line = f"- {note_link(slug, w['note'], w['title'])} ({w['proof_words'].lower()})"
            if w["summary"]:
                line += f": {w['summary']}"
            if w["illustrates"]:
                titles = {r["note"]: r["title"] for r in results}
                line += " It concerns " + ", ".join(
                    note_link(slug, n, titles[n]) for n in w["illustrates"]) + "."
            out.append(line)
    if f["findings"]:
        still = [x for x in f["findings"] if x["status"] == "open"]
        out += ["", "### Findings about the source", ""]
        out.append(f"`paper_registry/{slug}.toml` records {len(f['findings'])} findings about the "
                   f"paper, {len(still)} of them open. Misprints are in "
                   f"`paper_registry/misprints/{slug}.md`.")
        if still:
            out.append("")
            for x in still:
                out.append(f"- `{x['id']}` ({x['kind']}): {cell(x['where'])}")
    out += ["", "### Check it yourself", ""]
    out.append("From the top of the repository, once the pinned dependencies are in place "
               "(`docs/SETUP.md`):")
    out += ["", "```bash", f"python3 tools/mfg.py verify-paper {slug}", "```", ""]
    out.append("It builds this package against the library, compares each proved theorem with its "
               "challenge, and lists the axioms the proofs use. It changes no record.")
    out.append(END)
    return "\n".join(out)


def scalar(value) -> str:
    """A YAML scalar. A JSON string is one, and so are JSON's numbers and booleans."""
    return json.dumps(value, ensure_ascii=False)


def metadata(root: Path, slug: str) -> str:
    """`formalization.yaml`: the front page's facts, for a program."""
    f = facts(root, slug)
    paper = f["paper"]
    out = [f"# Written by `python3 tools/mfg.py papers --write` from docs/ledger.csv and "
           f"paper_registry/{slug}.toml.", "# Don't edit it by hand.",
           "schema: " + scalar("lean4mfg-formalization/1"), "paper:"]
    for key in ("slug", "title", "citekey", "arxiv", "source_file", "source_sha256"):
        out.append(f"  {key}: {scalar(paper.get(key, slug if key == 'slug' else ''))}")
    out += ["lean:", f"  toolchain: {scalar(f['pins']['toolchain'])}",
            f"  mathlib: {scalar(f['pins']['mathlib'])}",
            "  permitted_axioms: [" + ", ".join(scalar(a) for a in AXIOMS) + "]",
            f"package: {scalar(f'{PACKAGES}/{slug}')}",
            "challenge_configurations: [" + ", ".join(scalar(c) for c in f["configs"]) + "]",
            f"verify: {scalar(f'python3 tools/mfg.py verify-paper {slug}')}"]
    out.append("results:" if f["results"] else "results: []")
    for r in f["results"]:
        out.append(f"  - note: {scalar(r['note'])}")
        for key in ("title", "declaration", "solution_module", "challenge_module", "proof",
                    "challenge_check", "review"):
            out.append(f"    {key}: {scalar(r[key])}")
        out.append("    correspondence: [" + ", ".join(scalar(k) for k in r["correspondence"]) + "]")
    out.append("divergences:" if f["divergences"] else "divergences: []")
    for e in f["divergences"]:
        out.append(f"  - label: {scalar(e['label'])}")
        for key in ("note", "correspondence", "derivation"):
            out.append(f"    {key}: {scalar(e[key])}")
    out.append("witnesses:" if f["witnesses"] else "witnesses: []")
    for w in f["witnesses"]:
        out.append(f"  - note: {scalar(w['note'])}")
        out.append(f"    summary: {scalar(w['summary'])}")
        out.append("    illustrates: [" + ", ".join(scalar(n) for n in w["illustrates"]) + "]")
    out.append("witness_modules:" if f["witness_modules"] else "witness_modules: []")
    for m in f["witness_modules"]:
        out.append(f"  - file: {scalar(m['file'])}")
        out.append(f"    says: {scalar(m['says'])}")
    out += ["definitions:", f"  total: {f['definitions']['total']}",
            f"  approved: {f['definitions']['approved']}"]
    out.append("findings:" if f["findings"] else "findings: []")
    for x in f["findings"]:
        out.append(f"  - id: {scalar(x['id'])}")
        out.append(f"    kind: {scalar(x['kind'])}")
        out.append(f"    status: {scalar(x['status'])}")
    return "\n".join(out) + "\n"


def replace(text: str, block: str, where: str) -> str:
    """`text` with what lies between the markers (markers included) replaced by `block`."""
    if text.count(START) != 1 or text.count(END) != 1 or text.index(START) > text.index(END):
        raise ValueError(f"{where} needs exactly one {START} followed by one {END}")
    head, rest = text.split(START, 1)
    _, tail = rest.split(END, 1)
    return head + block + tail


def outdated(root: Path) -> tuple[dict[Path, str], list[str]]:
    """The files whose content should change, with what it should be, and what stops a page."""
    changes, problems = {}, []
    for slug, package in packages(root).items():
        readme = package / "README.md"
        if not readme.is_file():
            problems.append(f"{PACKAGES}/{slug}/ has no README.md")
            continue
        text = readme.read_text(encoding="utf-8")
        try:
            new = replace(text, render(root, slug), f"{PACKAGES}/{slug}/README.md")
        except ValueError as error:
            problems.append(str(error))
            continue
        if new != text:
            changes[readme] = new
        meta = package / METADATA
        wanted = metadata(root, slug)
        if not meta.is_file() or meta.read_text(encoding="utf-8") != wanted:
            changes[meta] = wanted
    return changes, problems


def run(root: Path, write: bool = False, check: bool = False) -> int:
    if not (write or check):
        print("\n\n".join(render(root, slug) for slug in packages(root)))
        return 0
    changes, problems = outdated(root)
    for problem in problems:
        print(f"papers: {problem}")
    if check:
        for path in changes:
            print(f"papers: {path.relative_to(root)} is out of date. "
                  f"Run `python3 tools/mfg.py papers --write`.")
        if not (changes or problems):
            print("papers: every package's front page is current.")
        return 1 if changes or problems else 0
    for path, text in changes.items():
        path.write_text(text, encoding="utf-8")
        print(f"papers: wrote {path.relative_to(root)}.")
    if not changes:
        print("papers: already current.")
    return 2 if problems else 0
