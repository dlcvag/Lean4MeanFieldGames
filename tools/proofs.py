"""Written proofs: a self-contained proof in prose of each theorem, which follows its Lean proof.

Each lives beside the vault's notes, in `vault/_proofs/<library>/<chapter>/<Note-ID>.proof.md`,
outside the folders whose files are notes. Its front matter names the note, the authors, and
`lean_digest`, the export's `proof_digest` of the Lean proof it was written from. Then come, in
order:

1. Prerequisites: the definitions and theorems the document uses, each restated from its note,
   split into those the statement needs and those only the proof needs;
2. the theorem;
3. the theorems of the book that the proof uses, restated;

which the tools write between the generated markers, and nobody edits; and then, written in prose,

4. `## Standard results used`, if any: the results of Mathlib and the other dependencies that the
   proof rests on, each stated and cited by its name;
5. `## Lemmas`: one `### <title>` for each lemma, whose first line is `Lean: ` and the Lean
   declarations with no note it covers, then its statement, then `*Proof.*` and its proof;
6. `## Proof`.

A written proof is out of date when the Lean proof's digest differs from `lean_digest`, and
incomplete while a helper the proof reaches is neither covered by a lemma, nor by a lemma page,
nor listed in the front matter's `routine`. A helper is routine when a reader sees at a glance
that its statement is true and its proof is one step, such as a rewrite, an unfolding, a
coercion or a `simp` lemma: anything that needs an argument is a lemma.

A helper that several proofs reach is better proved once, on a lemma page,
`vault/_proofs/_lemmas/<library>/<chapter>/<Id>.lemma.md`, in the chapter of its Lean module, which
`mfg.py proofs --new-lemma <helper>...` starts. Its front matter names the lemma, its `title`, the
helpers it covers (`lean`), `lean_digest`, the export's digest of their proofs, `authored_by` and
`routine`; the tools write its generated part, the Lean names and signatures; and it has two
written sections, `## Statement` and `## Proof`. A proof that reaches a helper a page covers cites
the page, `[[<Id>.lemma]]`, and need not cover that helper or what it reaches, which are the page's
to cover in turn, by other lemma pages or as routine. A page is checked as a proof is, against the
export's record of each helper (the exporter's `helper` lines), and its record,
`<Id>.lemma.json`, is written beside it. The book of proofs prints a chapter's lemma pages before
its proofs, each after the pages it rests on. `mfg.py proofs` writes the generated part,
checks each proof, and builds one PDF for each, which the book links to. A written proof isn't
evidence of anything: Lean's proof is. It is a reading aid, and its own audit compares it with the
Lean proof.

Beside each written proof, `<Note-ID>.proof.json` records, from the export and nobody's say-so,
what it rests on: the Lean declarations and their digests, the notes its statement and its proof
need, the theorems of the book it uses, the declarations outside the project that the proof and
its helpers use directly, which lemma covers each helper, and each citation in the prose, a Lean
name in backticks or a `[[note]]` link, with what it resolves to. The tools write it and nobody
edits it. A citation that resolves to nothing the proof uses is a problem, so that the prose can
name only what the Lean proof really rests on; the record also lists, as a warning and not a
problem, the theorems of Mathlib and TauCeti, other than instances, that the proof uses directly
and the prose doesn't name.
What the record can't check is the reasoning itself, which is the audit's.

Every other theorem whose Lean proof is checked has a proof record at the same path: a page with
no prose, which the tools write whole from the export (`record_page`), and which links its
prerequisites rather than restating them, so that it stays short. It has no `.proof.json`, is not
in the book of proofs, and is not an unfinished written proof, so no check reports it. `refresh`
writes, rewrites and deletes the records as the export changes, and `written` tells the two kinds
apart: a written proof has something after its generated part.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

import book
import graph
import project

PROOF_DIR = ("vault", "_proofs")
SECTIONS = ("Standard results used", "Lemmas", "Proof")
STATEMENT_KINDS = ("statement", "reads")


def proof_path(root: Path, note) -> Path:
    return root.joinpath(*PROOF_DIR, note.library, note.chapter, f"{note.id}.proof.md")


def link_name(note_id: str) -> str:
    """The name a vault link uses for a written proof."""
    return f"{note_id}.proof"


def parse(text: str) -> tuple[dict, dict[str, str]]:
    """A written proof's front matter, and its written sections by heading."""
    lines = text.splitlines()
    if not lines or lines[0] != "---" or "---" not in lines[1:]:
        raise project.NoteError("written proof has no front matter")
    end = lines.index("---", 1)
    front = project.parse_front_matter(lines[1:end])
    body = "\n".join(lines[end + 1:])
    if project.GENERATED_END in body:
        body = body.split(project.GENERATED_END, 1)[1]
    sections: dict[str, str] = {}
    current = None
    for line in body.splitlines():
        heading = re.fullmatch(r"## (.+)", line)
        if heading:
            current = heading.group(1).strip()
            sections[current] = ""
        elif current:
            sections[current] += line + "\n"
    return front, {k: v.strip() for k, v in sections.items()}


def lemmas(text: str) -> list[dict]:
    """The `### ` lemmas of a Lemmas section: title, Lean names, statement and proof."""
    out = []
    for block in re.split(r"(?m)^### ", text)[1:]:
        title, _, rest = block.partition("\n")
        rest = rest.strip()
        names: list[str] = []
        first, _, after = rest.partition("\n")
        if first.startswith("Lean:"):
            names = re.findall(r"`([^`]+)`", first)
            rest = after.strip()
        statement, _, proof = rest.partition("*Proof.*")
        out.append({"title": title.strip(), "lean": names, "statement": statement.strip(),
                    "proof": proof.strip()})
    return out


def digest(note, decls: dict) -> str:
    """The digest of the note's Lean proof, of all its declarations together."""
    found = [decls.get(name, {}).get("proof_digest", "") for name in note.lean]
    if len(found) == 1:
        return found[0]
    if not any(found):
        return ""
    return "sha256:" + hashlib.sha256("\n".join(found).encode("utf-8")).hexdigest()


def user_name(name: str) -> str:
    """A declaration's name as its source writes it: a private one without Lean's prefix."""
    return re.sub(r"^_private\.(?:[^.]+\.)*?\d+\.", "", name)


def reach(note, decls: dict, field: str) -> set[str]:
    """What the note's proofs reach, from the export, with names as their source writes them."""
    return {user_name(name) for decl in note.lean for name in decls.get(decl, {}).get(field, [])}


def index(notes: dict, edges: list[dict]) -> dict:
    """What `contents` reads of every note, computed once for many proofs."""
    reading: dict[str, set[str]] = {}
    for e in edges:
        if e["kind"] in STATEMENT_KINDS:
            reading.setdefault(e["from"], set()).add(e["to"])
    return {"by_decl": graph.declaration_notes(notes), "reading": reading}


def contents(note, notes: dict, decls: dict, edges: list[dict],
             cache: dict | None = None) -> dict:
    """What the generated part of a note's written proof holds: the prerequisites of the
    statement and of the proof, each in an order where a note follows what it uses, and the
    theorems of the book the proof uses. `cache`, from `index`, saves recomputing what every
    note shares."""
    cache = cache or index(notes, edges)
    by_decl, reading = cache["by_decl"], cache["reading"]
    reached = {by_decl[name] for name in reach(note, decls, "proof_reaches")
               if name in by_decl} - {note.id}
    used = sorted(n for n in reached if notes[n].type != "definition")

    def closure(starts: set[str]) -> set[str]:
        seen: set[str] = set()
        stack = list(starts)
        while stack:
            n = stack.pop()
            for m in reading.get(n, ()):
                if m not in seen and m != note.id:
                    seen.add(m)
                    stack.append(m)
        return seen

    for_statement = closure({note.id})
    for_proof = closure(set(used) | {n for n in reached if notes[n].type == "definition"})
    for_proof |= {n for n in reached if notes[n].type == "definition"}
    for_proof -= for_statement | set(used)

    def ordered(ids: set[str]) -> list[str]:
        return graph.graph_order(sorted(ids), notes, edges)

    return {"statement": ordered(for_statement), "proof": ordered(for_proof),
            "used": ordered(set(used))}


# What a written proof cites, and the record of what it rests on.

# A Lean name a written proof cites: in backticks, with a dot or an underscore, so that a variable
# such as `f` or a word in code font isn't read as one.
LEAN_NAME = re.compile(r"[A-Za-z_][\w'!?.]*")
LINK = re.compile(r"\[\[([^\]|#]+)")
CITED_UPSTREAM = ("Mathlib", "TauCeti")


def citations(sections: dict[str, str], headings: tuple = SECTIONS) -> list[dict]:
    """Each Lean name and `[[note]]` link the written sections cite, once for each place, in
    order. A lemma's `Lean:` line names the helpers it covers, which `problems` checks apart."""
    out: list[dict] = []
    seen: set[tuple] = set()

    def scan(place: str, text: str) -> None:
        text = "\n".join(line for line in text.splitlines() if not line.startswith("Lean:"))
        found = [("lean", s) for s in re.findall(r"`([^`\n]+)`", text)
                 if LEAN_NAME.fullmatch(s) and ("." in s or "_" in s)]
        found += [("note", s.strip()) for s in LINK.findall(text)]
        for kind, target in found:
            if (place, kind, target) not in seen:
                seen.add((place, kind, target))
                out.append({"place": place, "kind": kind, "target": target})

    for heading in headings:
        text = sections.get(heading, "")
        if heading == "Lemmas":
            for lemma in lemmas(text):
                scan(f"Lemmas: {lemma['title']}", lemma["statement"] + "\n" + lemma["proof"])
        else:
            scan(heading, text)
    return out


def known(note, decls: dict) -> dict[str, str]:
    """The declarations a written proof may cite, each with what it is to the proof: the note's
    own, one its statement uses, a theorem of the book it reaches, a helper, or a declaration
    outside the project that the proof or a helper uses directly."""
    out: dict[str, str] = {}
    for decl in note.lean:
        d = decls.get(decl, {})
        for item in d.get("proof_upstream", []):
            out.setdefault(item["name"], "upstream")
        for name in d.get("proof_helpers", []):
            out.setdefault(user_name(name), "helper")
        for name in d.get("proof_reaches", []):
            out.setdefault(name, "reached")
        for item in d.get("upstream", []):
            out.setdefault(item["name"], "statement")
        for name in d.get("statement_deps", []):
            out.setdefault(name, "statement")
    for decl in note.lean:
        out[decl] = "self"
    return out


def resolve(name: str, names: dict[str, str]) -> list[str]:
    """The declarations a cited name may be: itself, or those it ends, since prose may leave out a
    namespace that is open."""
    if name in names:
        return [name]
    return sorted(n for n in names if n.endswith("." + name))


def record(note, parts: dict, front: dict, sections: dict[str, str], decls: dict,
           lemma_ctx: dict | None = None) -> dict:
    """What a written proof rests on and what it cites, from the export: see the module's
    docstring."""
    names = known(note, decls)
    need = theorem_needs(note, decls, lemma_ctx)
    pages_used = sorted(need[1]) if need else []
    allowed = {note.id} | set(parts["statement"]) | set(parts["proof"]) | set(parts["used"])
    cites = []
    for c in citations(sections):
        if c["kind"] == "lean":
            found = resolve(c["target"], names)
            cites.append({**c, "resolves_to": [{"name": n, "as": names[n]} for n in found],
                          "verified": bool(found)})
        elif c["target"].endswith(LEMMA_SUFFIX):
            cites.append({**c, "verified": c["target"].removesuffix(LEMMA_SUFFIX) in pages_used})
        else:
            target = c["target"].removesuffix(".proof")
            cites.append({**c, "verified": target in allowed})
    covered = {n: lemma["title"] for lemma in lemmas(sections.get("Lemmas", ""))
               for n in lemma["lean"]}
    routine = set(front.get("routine", []))
    helpers = sorted(need[0] if need else reach(note, decls, "proof_helpers"))
    upstream = sorted({(i["name"], i.get("module", ""), i.get("kind", ""),
                        bool(i.get("instance")))
                       for decl in note.lean
                       for i in decls.get(decl, {}).get("proof_upstream", [])})
    named = {r["name"] for c in cites for r in c.get("resolves_to", [])}
    # Instances are found by Lean, not cited by the reader.
    unmentioned = [n for n, module, kind, instance in upstream
                   if kind == "theorem" and not instance
                   and module.split(".")[0] in CITED_UPSTREAM
                   and n not in named and n not in routine]
    return {
        "note": note.id,
        "lean": [{"name": n, "module": decls.get(n, {}).get("module", ""),
                  "statement": decls.get(n, {}).get("statement", ""),
                  "proof_digest": decls.get(n, {}).get("proof_digest", "")}
                 for n in note.lean],
        "lean_digest": digest(note, decls),
        "written_from": front.get("lean_digest", ""),
        "statement_needs": parts["statement"],
        "proof_needs": parts["proof"],
        "theorems_used": parts["used"],
        "references": [{k: r[k] for k in ("key", "locus", "pages", "relation", "deviations",
                                           "anchor")}
                       for r in parts.get("references", [])],
        "statement_upstream": sorted({i["name"] for decl in note.lean
                                      for i in decls.get(decl, {}).get("upstream", [])}),
        "helpers": [{"name": n, "covered_by": covered.get(n)
                     or ("routine" if n in routine else None)} for n in helpers],
        "lemma_pages": pages_used,
        "proof_upstream": [{"name": n, "module": m, "kind": k, "instance": i}
                           for n, m, k, i in upstream],
        "citations": cites,
        "unmentioned": unmentioned,
    }


def record_text(rec: dict) -> str:
    return json.dumps(rec, indent=2, ensure_ascii=False) + "\n"


def record_path(root: Path, note) -> Path:
    return proof_path(root, note).with_name(f"{note.id}.proof.json")


def citation_problems(rec: dict, decls: dict, note) -> list[str]:
    """The citations of a record that resolve to nothing the proof uses."""
    if any("proof_upstream" not in decls.get(n, {}) for n in note.lean):
        return ["the export predates `proof_upstream`: export again to check its citations"]
    out = []
    for c in rec["citations"]:
        if c["verified"]:
            continue
        if c["kind"] == "lean":
            out.append(f"cites `{c['target']}` in {c['place']}, which the proof doesn't use")
        elif c["target"].endswith(LEMMA_SUFFIX):
            out.append(f"cites [[{c['target']}]] in {c['place']}, a lemma page that covers no "
                       f"helper the proof needs")
        else:
            out.append(f"cites [[{c['target']}]] in {c['place']}, which the proof doesn't use "
                       f"and its prerequisites don't list")
    return out


def restated(note) -> list[str]:
    kind = "Definition" if note.type == "definition" else "Theorem"
    return [f"**{kind}** ({note.title}, [[{note.id}]]).", "", note.statement, ""]


def generated_block(note, notes: dict, parts: dict) -> str:
    lines = [project.GENERATED_START, "## Prerequisites", ""]
    for key, heading in (("statement", "Used in the statement"), ("proof", "Used in the proof")):
        lines += [f"### {heading}", ""]
        if not parts[key]:
            lines += ["None.", ""]
        for n in parts[key]:
            lines += restated(notes[n])
    lines += ["## Theorem", ""] + restated(note)
    if parts.get("references"):
        lines += ["## References", ""] + [reference_line(r) for r in parts["references"]] + [""]
    lines += ["## Theorems used in the proof", ""]
    if not parts["used"]:
        lines += ["None from the book.", ""]
    for n in parts["used"]:
        lines += restated(notes[n])
    lines.append(project.GENERATED_END)
    return "\n".join(lines) + "\n"


RELATION_WORDS = {"exact": "Stated there as here", "restricted": "This is a special case",
                  "generalized": "This generalizes it", "variant": "This is a variant"}


def reference_line(r: dict) -> str:
    """One reference of the note, as the written proof restates it."""
    line = f"- {r['name']}, {r['locus']}. {RELATION_WORDS.get(r['relation'], r['relation'])}"
    return line + (f": {r['deviations']}" if r["deviations"] else ".")


# Lemma pages: a lemma written once for a helper that many proofs reach, and cited by each.

LEMMA_DIR = ("vault", "_proofs", "_lemmas")
LEMMA_SUFFIX = ".lemma"
LEMMA_SECTIONS = ("Statement", "Proof")


def lemma_link(lemma_id: str) -> str:
    """The name a vault link uses for a lemma page: `[[<id>.lemma]]`."""
    return lemma_id + LEMMA_SUFFIX


def module_place(module: str) -> tuple[str, str]:
    """The library and chapter folders of a module, where a lemma page for its helpers goes:
    `AnalysisBase.Lp.Holder` and `AnalysisBase.Spec.Lp.Holder` are both in `AnalysisBase/Lp`."""
    parts = module.split(".")
    if len(parts) > 2 and parts[1] in ("Spec", "Interface"):
        return parts[0], parts[2]
    return parts[0], parts[1] if len(parts) > 1 else "Other"


def lemma_path(root: Path, lemma_id: str, module: str) -> Path:
    library, chapter = module_place(module)
    return root.joinpath(*LEMMA_DIR, library, chapter, f"{lemma_id}.lemma.md")


def by_user_name(helpers: dict) -> dict[str, str]:
    """Each helper's export name, by the name its source writes."""
    return {user_name(raw): raw for raw in helpers}


def lemma_context(root: Path, helpers: dict) -> dict:
    """Every lemma page under `vault/_proofs/_lemmas/`, read once: `pages`, by id, each with its
    path, front matter and written sections; `cover`, the page that covers each helper, by the name
    its source writes; `helpers`, the export's helper records; and `problems`, those of the pages
    together, such as two pages covering one helper."""
    folder = root.joinpath(*LEMMA_DIR)
    pages: dict[str, dict] = {}
    cover: dict[str, str] = {}
    found: list[str] = []
    for path in sorted(folder.rglob("*.lemma.md")) if folder.is_dir() else []:
        lemma_id = path.name.removesuffix(".lemma.md")
        where = str(path.relative_to(root))
        if lemma_id in pages:
            found.append(f"{where}: another lemma page is named {lemma_id}")
            continue
        try:
            front, sections = parse(path.read_text(encoding="utf-8"))
        except project.NoteError as error:
            found.append(f"{where}: {error}")
            continue
        pages[lemma_id] = {"path": path, "front": front, "sections": sections}
        for name in front.get("lean", []):
            if name in cover:
                found.append(f"{where}: covers {name}, which {cover[name]} covers too")
            else:
                cover[name] = lemma_id
    return {"pages": pages, "cover": cover, "helpers": helpers, "problems": found,
            "raw": by_user_name(helpers)}


def needs(starts: set[str], ctx: dict, own: set[str] = frozenset(),
          self_id: str = "") -> tuple[set[str], set[str]]:
    """What a proof whose bodies use the helpers `starts` (export names) must cover itself, by the
    names their sources write, and the lemma pages it rests on instead: the helpers it reaches,
    stopping at one a lemma page covers, which that page proves. `own`, a page's own helpers,
    are gone through and not counted."""
    helpers, cover = ctx["helpers"], ctx["cover"]
    needed: set[str] = set()
    pages: set[str] = set()
    seen: set[str] = set()
    stack = sorted(starts)
    while stack:
        raw = stack.pop()
        if raw in seen:
            continue
        seen.add(raw)
        name = user_name(raw)
        if name not in own:
            page = cover.get(name)
            if page and page != self_id:
                pages.add(page)
                continue
            needed.add(name)
        stack += helpers.get(raw, {}).get("helper_uses", [])
    return needed, pages


def theorem_needs(note, decls: dict, ctx: dict | None) -> tuple[set[str], set[str]] | None:
    """`needs` for a theorem's written proof, or None from an export with no helper records."""
    if not ctx or not ctx["helpers"] or any("helper_uses" not in decls.get(d, {})
                                             for d in note.lean):
        return None
    return needs({u for d in note.lean for u in decls[d]["helper_uses"]}, ctx)


def lemma_names(page: dict, ctx: dict) -> list[str]:
    """The export names of the helpers a page covers that the export knows."""
    return [ctx["raw"][n] for n in page["front"].get("lean", []) if n in ctx["raw"]]


def lemma_digest(raws: list[str], helpers: dict) -> str:
    """The digest of what a lemma page covers, as `digest` for a note's declarations."""
    found = [helpers.get(raw, {}).get("proof_digest", "") for raw in raws]
    if len(found) == 1:
        return found[0]
    if not any(found):
        return ""
    return "sha256:" + hashlib.sha256("\n".join(found).encode("utf-8")).hexdigest()


def lemma_needs(lemma_id: str, ctx: dict) -> tuple[set[str], set[str]]:
    page = ctx["pages"][lemma_id]
    raws = lemma_names(page, ctx)
    starts = {u for raw in raws for u in ctx["helpers"][raw].get("helper_uses", [])}
    return needs(starts, ctx, set(page["front"].get("lean", [])), lemma_id)


def lemma_reaches(lemma_id: str, ctx: dict, field: str) -> set[str]:
    """What the helpers of a page reach, from the export: `proof_helpers` or `proof_reaches`."""
    return {name for raw in lemma_names(ctx["pages"][lemma_id], ctx)
            for name in ctx["helpers"][raw].get(field, [])}


def lemma_block(lemma_id: str, ctx: dict) -> str:
    """The generated part of a lemma page: the Lean declarations it covers, with their
    signatures."""
    lines = [project.GENERATED_START, "## Lean", ""]
    for raw in lemma_names(ctx["pages"][lemma_id], ctx):
        h = ctx["helpers"][raw]
        lines += [f"- `{user_name(raw)}`, in `{h.get('module', '')}`", "", "```lean",
                  h.get("signature", ""), "```", ""]
    lines.append(project.GENERATED_END)
    return "\n".join(lines) + "\n"


def lemma_problems(lemma_id: str, ctx: dict) -> list[str]:
    """What is wrong with a lemma page, as it stands."""
    page = ctx["pages"][lemma_id]
    front, sections = page["front"], page["sections"]
    out = []
    if front.get("lemma") != lemma_id:
        out.append(f"names the lemma {front.get('lemma')!r}, not {lemma_id}")
    if not str(front.get("title", "")).strip():
        out.append("has no title")
    names = front.get("lean", [])
    if not names:
        out.append("covers no helper: list the Lean names it states in `lean`")
    for name in names:
        if name not in ctx["raw"]:
            out.append(f"covers {name}, which no proof of the export reaches as a helper")
    now = lemma_digest(lemma_names(page, ctx), ctx["helpers"])
    if names and not now:
        out.append("the export has no digest of its helpers")
    elif now and front.get("lean_digest") != now:
        out.append("is out of date: the Lean proof changed since it was written")
    for heading in LEMMA_SECTIONS:
        if not sections.get(heading, "").strip():
            out.append(f"has no ## {heading}, or an empty one")
    for heading in sections:
        if heading not in LEMMA_SECTIONS:
            out.append(f"has an unknown section ## {heading}")
    needed, _ = lemma_needs(lemma_id, ctx)
    routine = set(front.get("routine", []))
    reached = {user_name(n) for n in lemma_reaches(lemma_id, ctx, "proof_helpers")}
    for name in sorted(needed - routine):
        out.append(f"covers no helper {name}: give it a lemma page or list it as routine")
    for name in sorted(routine - reached):
        out.append(f"names {name}, which its proof doesn't reach")
    return out


def lemma_record(lemma_id: str, ctx: dict, notes: dict) -> dict:
    """What a lemma page rests on and what it cites, from the export, as `record` for a written
    proof."""
    page = ctx["pages"][lemma_id]
    front, sections = page["front"], page["sections"]
    raws = lemma_names(page, ctx)
    needed, pages_used = lemma_needs(lemma_id, ctx)
    routine = set(front.get("routine", []))
    by_decl = graph.declaration_notes(notes)
    reached = sorted({by_decl[n] for n in lemma_reaches(lemma_id, ctx, "proof_reaches")
                      if n in by_decl})
    upstream = sorted({(i["name"], i.get("module", ""), i.get("kind", ""),
                        bool(i.get("instance")))
                       for raw in raws for i in ctx["helpers"][raw].get("proof_upstream", [])})
    names: dict[str, str] = {}
    for n, *_ in upstream:
        names.setdefault(n, "upstream")
    for n in lemma_reaches(lemma_id, ctx, "proof_helpers"):
        names.setdefault(user_name(n), "helper")
    for n in lemma_reaches(lemma_id, ctx, "proof_reaches"):
        names.setdefault(n, "reached")
    for n in front.get("lean", []):
        names[n] = "self"
    cites = []
    for c in citations(sections, LEMMA_SECTIONS):
        if c["kind"] == "lean":
            found = resolve(c["target"], names)
            cites.append({**c, "resolves_to": [{"name": n, "as": names[n]} for n in found],
                          "verified": bool(found)})
        elif c["target"].endswith(LEMMA_SUFFIX):
            cites.append({**c, "verified": c["target"].removesuffix(LEMMA_SUFFIX) in pages_used})
        else:
            # A definition may appear in a statement, whose uses the export doesn't list for a
            # helper, so any definition's note may be linked; a theorem only if the proof uses it.
            target = c["target"]
            cites.append({**c, "verified": target in reached or (
                target in notes and notes[target].type == "definition")})
    named = {r["name"] for c in cites for r in c.get("resolves_to", [])}
    return {
        "lemma": lemma_id,
        "title": front.get("title", ""),
        "lean": [{"name": user_name(raw), "module": ctx["helpers"][raw].get("module", ""),
                  "signature": ctx["helpers"][raw].get("signature", ""),
                  "proof_digest": ctx["helpers"][raw].get("proof_digest", "")} for raw in raws],
        "lean_digest": lemma_digest(raws, ctx["helpers"]),
        "written_from": front.get("lean_digest", ""),
        "helpers": [{"name": n, "covered_by": "routine" if n in routine else None}
                    for n in sorted(needed)],
        "lemma_pages": sorted(pages_used),
        "theorems_used": [n for n in reached if notes[n].type != "definition"],
        "proof_upstream": [{"name": n, "module": m, "kind": k, "instance": i}
                           for n, m, k, i in upstream],
        "citations": cites,
        "unmentioned": [n for n, module, kind, instance in upstream
                        if kind == "theorem" and not instance
                        and module.split(".")[0] in CITED_UPSTREAM
                        and n not in named and n not in routine],
    }


def lemma_record_path(page: dict) -> Path:
    return page["path"].with_name(page["path"].name.removesuffix(".md") + ".json")


def lemma_citation_problems(rec: dict) -> list[str]:
    out = []
    for c in rec["citations"]:
        if not c["verified"]:
            what = f"`{c['target']}`" if c["kind"] == "lean" else f"[[{c['target']}]]"
            out.append(f"cites {what} in {c['place']}, which its proof doesn't use")
    return out


def lemma_order(ids: list[str], ctx: dict) -> list[str]:
    """Lemma pages in an order where each comes after the pages it rests on."""
    uses = {i: sorted(lemma_needs(i, ctx)[1] & set(ids)) for i in ids}
    out: list[str] = []
    done: set[str] = set()

    def visit(i: str, path: set[str]) -> None:
        if i in done or i in path:
            return
        for j in uses[i]:
            visit(j, path | {i})
        done.add(i)
        out.append(i)

    for i in sorted(ids):
        visit(i, set())
    return out


def new_lemma_text(lemma_id: str, names: list[str], ctx: dict) -> str:
    """A lemma page with its front matter and empty written sections, to be filled in."""
    raws = [ctx["raw"][n] for n in names]
    lines = ["---", f'lemma: "{lemma_id}"', 'title: ""',
             "lean: [" + ", ".join(f'"{n}"' for n in names) + "]",
             f'lean_digest: "{lemma_digest(raws, ctx["helpers"])}"', "authored_by: []",
             "routine: []", "---", ""]
    return "\n".join(lines) + "\n## Statement\n\n## Proof\n"



# Proof records: the page of a proof with no prose, which the tools write whole.

def written(text: str, beside_json: bool = False) -> bool:
    """Whether a proof page is a written proof, which a person or an agent writes, and not a proof
    record, which the tools write whole: it has a `.proof.json` beside it (`beside_json`), or
    `authored_by` in its front matter, or any text outside its front matter and its generated
    part, above or below it. `tools/workqueue.py` and `tools/dashboard/history.py` keep copies
    of this test, which the tests compare with this one."""
    if beside_json:
        return True
    lines = text.splitlines()
    body = text
    if lines and lines[0] == "---" and "---" in lines[1:]:
        end = lines.index("---", 1)
        if any(re.match(r"authored_by\s*:", line) for line in lines[1:end]):
            return True
        body = "\n".join(lines[end + 1:])
    if project.GENERATED_START in body:
        before, _, rest = body.partition(project.GENERATED_START)
        body = before + rest.partition(project.GENERATED_END)[2]
    return bool(body.strip())


def page_written(path: Path) -> bool:
    """Whether the proof page at `path` is a written proof, by `written`."""
    return written(path.read_text(encoding="utf-8"),
                   path.with_name(path.name.removesuffix(".md") + ".json").exists())


def wants_record(record: dict, note, decls: dict) -> bool:
    """Whether a note has a proof page: a theorem of the project whose Lean proof is checked,
    with every one of its declarations in the export. A theorem of Mathlib or another dependency
    is left out: its proof is that project's."""
    return (note.type != "definition" and record.get("formal_evidence") == "proof checked"
            and record.get("origin") == "local"
            and bool(note.lean) and all(name in decls for name in note.lean))


def upstream_used(note, decls: dict) -> tuple[dict[str, list[str]], int]:
    """The theorems of Mathlib and TauCeti that the proof and its helpers use directly, which a
    reader would cite, by area (the first two parts of the module's name, such as
    `Mathlib.Analysis`), and the number of the other declarations outside the project they use:
    definitions, instances, Lean's core, and the lemmas that tactics such as `ring` and
    `linarith` put into a proof term, which nobody cites and would fill the page."""
    found = {(i["name"], i.get("module", ""), i.get("kind", ""), bool(i.get("instance")))
             for decl in note.lean for i in decls.get(decl, {}).get("proof_upstream", [])}
    cited: dict[str, set[str]] = {}
    for n, module, kind, instance in found:
        if (kind == "theorem" and not instance and module.split(".")[0] in CITED_UPSTREAM
                and not module.startswith("Mathlib.Tactic.")):
            cited.setdefault(".".join(module.split(".")[:2]), set()).add(n)
    count = sum(len(v) for v in cited.values())
    return {k: sorted(v) for k, v in sorted(cited.items())}, len({n for n, *_ in found}) - count


def record_page(note, parts: dict, decls: dict) -> str:
    """The whole text of a proof record: the Lean declarations, the notes the statement and the
    proof need and the theorems of the book the proof uses, as links, and the theorems of Mathlib
    and TauCeti the proof uses directly, all from the export. It links prerequisites rather
    than restating them, which only a written proof does, so that a record stays short."""
    lines = ["---", f'note: "{note.id}"', f'lean_digest: "{digest(note, decls)}"', "---", "",
             project.GENERATED_START, f"# Proof of {note.title}", "",
             f"The record of the Lean proof of [[{note.id}]], which the tools generate from the "
             f"export. It has no prose: Lean's proof is the evidence.", "", "## Lean", ""]
    lines += [f"- `{name}`, in `{decls.get(name, {}).get('module', '')}`" for name in note.lean]
    lines += ["", "## Prerequisites", ""]
    for key, heading in (("statement", "Used in the statement"),
                         ("proof", "Used only in the proof")):
        lines += [f"### {heading}", ""]
        lines += [f"- [[{n}]]" for n in parts[key]] or ["None."]
        lines.append("")
    lines += ["## Theorems used in the proof", ""]
    lines += [f"- [[{n}]]" for n in parts["used"]] or ["None from the book."]
    areas, others = upstream_used(note, decls)
    lines += ["", "## Theorems of Mathlib and TauCeti used directly", ""]
    lines += [f"- {area} ({len(names)}): " + ", ".join(f"`{n}`" for n in names)
              for area, names in areas.items()] or ["None."]
    if others:
        lines += ["", f"The proof also uses {others} other declaration{'s' if others != 1 else ''} "
                      f"outside the project directly: definitions, instances, Lean's core, and "
                      f"the lemmas of tactics."]
    lines.append(project.GENERATED_END)
    return "\n".join(lines) + "\n"


def refresh(path: Path, block: str) -> str:
    """The written proof's text with its generated part replaced."""
    text = path.read_text(encoding="utf-8")
    end = text.index("---", 4) + 3
    head, rest = text[:end], text[end:]
    if project.GENERATED_START in rest:
        before, _, after = rest.partition(project.GENERATED_START)
        written = after.partition(project.GENERATED_END)[2].strip("\n")
        rest = before.rstrip("\n") + "\n\n" + block + ("\n" + written + "\n" if written else "")
    else:
        rest = "\n\n" + block + ("\n" + rest.strip("\n") + "\n" if rest.strip() else "")
    return head + rest


def problems(note, front: dict, sections: dict[str, str], decls: dict,
             lemma_ctx: dict | None = None) -> list[str]:
    """What is wrong with a written proof, as it stands. With `lemma_ctx`, from `lemma_context`,
    a helper that a lemma page covers is the page's to prove, and not this proof's."""
    out = []
    if front.get("note") != note.id:
        out.append(f"names the note {front.get('note')!r}, not {note.id}")
    now = digest(note, decls)
    if not now:
        out.append("the export has no digest of this proof")
    elif front.get("lean_digest") != now:
        out.append("is out of date: the Lean proof changed since it was written")
    for heading in ("Lemmas", "Proof"):
        if heading not in sections:
            out.append(f"has no ## {heading} section")
    if not sections.get("Proof", "").strip():
        out.append("has an empty proof")
    reached = reach(note, decls, "proof_helpers")
    need = theorem_needs(note, decls, lemma_ctx)
    helpers = need[0] if need else reached
    covered = {n for lemma in lemmas(sections.get("Lemmas", "")) for n in lemma["lean"]}
    routine = set(front.get("routine", []))
    for name in sorted(helpers - covered - routine):
        out.append(f"covers no helper {name}: state it as a lemma, give it a lemma page "
                   f"(`mfg.py proofs --new-lemma`), or list it as routine")
    for name in sorted((covered | routine) - reached):
        out.append(f"names {name}, which the proof doesn't reach")
    for heading in sections:
        if heading not in SECTIONS:
            out.append(f"has an unknown section ## {heading}")
    return out


# The PDF of one written proof.

PREAMBLE = r"""\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[utf8]{inputenc}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{mathrsfs}
\usepackage{xcolor}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=blue!50!black,urlcolor=blue!50!black}
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}
\newtheorem{lemma}{Lemma}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem*{standard}{Standard result}
\providecommand{\lt}{<}\providecommand{\gt}{>}
\usepackage{adjustbox}
% Mathlib's sign for an infimum over a family, which amssymb lacks: \bigsqcup turned over.
\newcommand{\mfgbigsqcap}[2]{\vphantom{#1\bigsqcup}\rotatebox[origin=c]{180}{$#1\bigsqcup$}}
\providecommand{\bigsqcap}{\mathop{\mathpalette\mfgbigsqcap\relax}}
\setlength{\emergencystretch}{10em}
\newcommand{\lean}[1]{\par\noindent{\footnotesize Lean: \texttt{#1}}\par\smallskip}
% The part titles of amsbook put \enspace and \noindent into the bookmarks.
\pdfstringdefDisableCommands{\let\enspace\space\def\noindent{}}
% Inline maths wider than the line is scaled down to it (see `inline_math` in tools/book.py), and a
% formula over half a line starts a line of its own: TeX would rather overrun the margin than
% leave a line short.
\newsavebox{\mfgfitbox}
\newcommand{\fitmath}[1]{\savebox{\mfgfitbox}{$#1$}%
  \ifdim\wd\mfgfitbox>\dimexpr\linewidth-2em\relax
    \sbox{\mfgfitbox}{\adjustbox{max width=\dimexpr\linewidth-2em\relax}{\usebox{\mfgfitbox}}}\fi
  \ifdim\wd\mfgfitbox>0.5\linewidth\ifdim\lastskip>0pt\unskip\hfil\break\fi\fi
  \usebox{\mfgfitbox}}
\newcommand{\notelink}[2]{\ifcsname r@#1\endcsname\hyperref[#1]{#2}\else#2\fi}
"""


def prose(text: str, titles: dict[str, str], present: set[str]) -> str:
    """Written Markdown as LaTeX: what a Statement may hold, and inline code. A link to a note
    this document restates points at the restatement; any other names the note's title."""
    code: list[str] = []

    def keep(match: re.Match) -> str:
        code.append(match.group(1))
        return f"\x01{len(code) - 1}\x01"

    def unlink(match: re.Match) -> str:
        target, _, alias = match.group(1).partition("|")
        if target in present:
            return match.group(0)
        return alias or titles.get(target, target)

    text = re.sub(r"`([^`]+)`", keep, text)
    text = re.sub(r"\[\[([^\]]+)\]\]", unlink, text)
    out = book.statement_to_latex(text, titles)
    return re.sub(r"\x01(\d+)\x01",
                  lambda m: r"\texttt{" + book.escape_text(code[int(m.group(1))]) + "}", out)


def environment(note, titles: dict[str, str], present: set[str], book_pdf: str) -> str:
    env = "definition" if note.type == "definition" else "theorem"
    title = book.inline(note.title, titles)
    back = rf"\href{{{book_pdf}\#res:{note.id}}}{{in the book}}"
    return (f"\\begin{{{env}}}[{{{title}; {back}}}]\\label{{res:{note.id}}}\n"
            f"{prose(note.statement, titles, present)}\n\\end{{{env}}}\n")


def lemma_titles(ctx: dict | None) -> dict[str, str]:
    """What a link to each lemma page prints: `Lemma (<title>)`."""
    if not ctx:
        return {}
    return {lemma_link(i): f"Lemma ({p['front'].get('title') or i})"
            for i, p in ctx["pages"].items()}


def body(note, notes: dict, parts: dict, front: dict, sections: dict[str, str],
         issues: list[str], book_pdf: str, top: str = "section",
         extra_titles: dict[str, str] | None = None) -> list[str]:
    """The parts of a written proof, from its prerequisites to its proof, with headings at the
    level `top` (`section` alone, `subsection` in the book of proofs). `extra_titles`, such as
    `lemma_titles`, says what other links print."""
    sub = "subsubsection" if top == "subsection" else "subsection"
    titles = {n.id: n.title for n in notes.values()} | (extra_titles or {})
    present = {note.id} | set(parts["statement"]) | set(parts["proof"]) | set(parts["used"])
    out: list[str] = []
    if issues:
        out += [r"\medskip\noindent\textbf{Not current:} " + book.escape_text("; ".join(issues))
                + ".", ""]
    out += [rf"\{top}{{Prerequisites}}"]
    for key, heading in (("statement", "Used in the statement"), ("proof", "Used in the proof")):
        out.append(rf"\{sub}*{{{heading}}}")
        out += [environment(notes[n], titles, present, book_pdf) for n in parts[key]] or ["None."]
    out += [rf"\{top}{{Theorem}}", environment(note, titles, present, book_pdf)]
    if parts.get("references"):
        out += [rf"\{sub}*{{Where it is in the literature}}", r"\begin{itemize}"]
        out += [r"\item " + prose(reference_line(r)[2:], titles, present)
                for r in parts["references"]]
        out.append(r"\end{itemize}")
    out.append(rf"\{top}{{Theorems used in the proof}}")
    out += ([environment(notes[n], titles, present, book_pdf) for n in parts["used"]]
            or ["None from the book."])
    if sections.get("Standard results used"):
        out += [rf"\{top}{{Standard results used}}",
                prose(sections["Standard results used"], titles, present)]
    out.append(rf"\{top}{{Lemmas}}")
    found = lemmas(sections.get("Lemmas", ""))
    if not found:
        out.append("None." if not sections.get("Lemmas") else
                   prose(sections["Lemmas"], titles, present))
    for i, lemma in enumerate(found, 1):
        out += [rf"\begin{{lemma}}[{{{book.inline(lemma['title'], titles)}}}]\label{{lemma:{i}}}",
                prose(lemma["statement"], titles, present), r"\end{lemma}"]
        if lemma["lean"]:
            out.append(r"\lean{" + book.escape_text(", ".join(lemma["lean"])) + "}")
        if lemma["proof"]:
            out += [r"\begin{proof}", prose(lemma["proof"], titles, present), r"\end{proof}"]
    out += [rf"\{top}{{Proof}}", r"\begin{proof}[Proof of the theorem]",
            prose(sections.get("Proof", ""), titles, present), r"\end{proof}"]
    return out


def introduction(note, book_pdf: str) -> str:
    lean = ", ".join(note.lean)
    return (rf"A proof in prose of a theorem of the \href{{{book_pdf}}}{{book of results}}, which "
            rf"follows the Lean proof of \texttt{{{book.escape_text(lean)}}}. Lean's proof is the "
            r"evidence; this is a reading aid.")


def latex(note, notes: dict, parts: dict, front: dict, sections: dict[str, str],
          issues: list[str], book_pdf: str = "../book_of_results.pdf",
          extra_titles: dict[str, str] | None = None) -> str:
    titles = {n.id: n.title for n in notes.values()}
    heading = "Proof of " + book.title_inline(note.title, titles)
    short = book.mark_title(heading)  # amsart sets the title in the running head too
    out = [PREAMBLE, rf"\title[{short}]{{{heading}}}" if short else rf"\title{{{heading}}}",
           r"\begin{document}", r"\maketitle", r"\noindent", introduction(note, book_pdf), ""]
    out += body(note, notes, parts, front, sections, issues, book_pdf,
                extra_titles=extra_titles)
    out += [r"\end{document}", ""]
    return "\n".join(out)


# The book of proofs: every written proof, one section each, by chapter in the book's order.

BOOK_PREAMBLE = PREAMBLE.replace(r"\documentclass[11pt]{amsart}", r"\documentclass[11pt]{amsbook}"
                                 ).replace(r"\newtheorem{theorem}{Theorem}",
                                           r"\newtheorem{theorem}{Theorem}[section]"
                                 ).replace(r"\newtheorem{lemma}{Lemma}",
                                           r"\newtheorem{lemma}{Lemma}[section]")


def localize(lines: list[str], prefix: str) -> list[str]:
    """One proof's labels and the links to them, made unique in the book of proofs: each proof
    restates what it uses, so the same note appears in several proofs. Links to the book of
    results, which go to another file, are left as they are."""
    out = []
    for line in lines:
        line = line.replace(r"\label{res:", rf"\label{{{prefix}:res:").replace(
            r"\hyperref[res:", rf"\hyperref[{prefix}:res:").replace(
            r"\notelink{res:", rf"\notelink{{{prefix}:res:").replace(
            r"\label{lemma:", rf"\label{{{prefix}:lemma:")
        out.append(line)
    return out


def lemma_section(lemma_id: str, ctx: dict, titles: dict[str, str],
                  issues: list[str]) -> list[str]:
    """One lemma page in the book of proofs: its title, statement, Lean names and proof."""
    page = ctx["pages"][lemma_id]
    front, sections = page["front"], page["sections"]
    out = [rf"\section{{Lemma: {book.inline(front.get('title') or lemma_id, titles)}}}",
           rf"\hypertarget{{lem:{lemma_id}}}{{}}"]
    if issues:
        out += [r"\medskip\noindent\textbf{Not current:} " + book.escape_text("; ".join(issues))
                + ".", ""]
    out += [r"\begin{lemma}", prose(sections.get("Statement", ""), titles, set()), r"\end{lemma}",
            r"\lean{" + book.escape_text(", ".join(front.get("lean", []))) + "}",
            r"\begin{proof}", prose(sections.get("Proof", ""), titles, set()), r"\end{proof}", ""]
    return out


def book_latex(chapters: list[tuple], notes: dict, context: dict,
               book_pdf: str = "book_of_results.pdf", lemma_ctx: dict | None = None,
               lemma_issues: dict[str, list[str]] | None = None) -> str:
    """`chapters` is a list of (part title, chapter title, [(note, parts, front, sections,
    issues), ...]), in order, each with, as a fourth item, the ids of its lemma pages, which come
    first, from `lemma_ctx`."""
    titles = {n.id: n.title for n in notes.values()} | lemma_titles(lemma_ctx)
    out = [BOOK_PREAMBLE, r"\title{Book of proofs}",
           rf"\date{{{book.escape_text(context.get('time', ''))}}}", r"\begin{document}",
           r"\frontmatter", r"\maketitle", r"\chapter*{About this book}",
           rf"Each section is a proof in prose of a theorem of the \href{{{book_pdf}}}{{book of "
           r"results}, following its Lean proof, and restates what it uses so that it can be "
           r"read alone. Lean's proofs are the evidence; these are reading aids. Each proof is "
           r"also a separate PDF. A lemma that several proofs use is proved once, at the start "
           r"of its chapter, and cited.", r"\tableofcontents", r"\mainmatter"]
    part = None
    for k, item in enumerate(chapters):
        part_title, chapter, entries = item[:3]
        lemma_ids = item[3] if len(item) > 3 else []
        if part_title != part:
            out.append(rf"\part{{{book.title_inline(part_title, titles)}}}")
            part = part_title
        out.append(book.marked("chapter", book.title_inline(chapter, titles)))
        for lemma_id in lemma_ids:
            out += lemma_section(lemma_id, lemma_ctx, titles,
                                 (lemma_issues or {}).get(lemma_id, []))
        for j, (note, parts, front, sections, issues) in enumerate(entries):
            out += [book.marked("section", "Proof of " + book.title_inline(note.title, titles)),
                    rf"\hypertarget{{proof:{note.id}}}{{}}", r"\noindent",
                    introduction(note, book_pdf), ""]
            out += localize(body(note, notes, parts, front, sections, issues, book_pdf,
                                 "subsection", lemma_titles(lemma_ctx)), f"p{k}-{j}")
    out += [r"\end{document}", ""]
    return "\n".join(out)
