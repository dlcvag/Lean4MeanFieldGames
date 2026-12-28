"""The dependency graph of the notes, and an order of each chapter that follows it.

A finding aid, read from the notes and the last export, that changes no record. Each edge runs from
a note to a note it uses, of one of four kinds:

- `statement`: the statement's Lean type uses the other note's declaration, or stops at an
  upstream declaration with a note of its own outside the notation chapter;
- `reads`: reading the statement needs the other note, through declarations with no note of their
  own (the export's `local_closure`), and it isn't already a `statement` edge;
- `proof`: the proof uses the other note's declaration, directly or through helper lemmas with
  no note of their own (the export's `proof_reaches`);
- `link`: the Statement links to the other note in prose, and no edge above joins them.

`statement`, `reads` and `proof` edges order a chapter; `link` edges are shown but don't. A proof
edge doesn't go past a note: what a noted result's own proof uses is that note's edge, not this one.

The proposed order of a chapter is built around its anchors: the theorems no other note of the
chapter uses. What only one anchor needs comes in a section just before it, each note right before
the first note that needs it. What several anchors need, or only definitions that the chapter
doesn't use, comes first, in a section of preliminaries.

A chapter's sections are curated: `book/<library>/<folder>/sections.toml` lists them in order, each
a title and the Lean files whose notes it holds, named from the chapter's folder (`Clarkson` for
`AnalysisBase.Lp.Clarkson`, `Spec.Approximate` for `AnalysisBase.Spec.Lp.Approximate`, `Interface`
for `AnalysisBase.Interface.Lp`). A section may also name single notes, under `notes`, which it
takes from whatever file they are in. The graph orders the notes inside each section, and a note whose
file no section lists goes into a last section, "Other results". A chapter with no list is printed
in the graph's order, with no sections. A note on a declaration of Mathlib or TauCeti has no Lean
file in the chapter: unless a section names it, it goes into the first section that uses it.
"""
from __future__ import annotations

import json
import tomllib
from pathlib import Path

import book

# The front chapter whose one note lists the everyday upstream notation.
NOTATION = "Notation"

ORDER_KINDS = ("statement", "reads", "proof")
KINDS = ORDER_KINDS + ("link",)


def chapter_sequence(root: Path, notes: dict) -> list[tuple[str, str, str, str]]:
    """Every chapter that has a note, in book order: (library, folder, title, part)."""
    structure = tomllib.loads((root / "book" / "structure.toml").read_text(encoding="utf-8"))
    used = {(n.library, n.chapter) for n in notes.values()}
    front: list[tuple[str, str, str, str]] = []
    body: list[tuple[str, str, str, str]] = []
    listed = set()
    for part in structure["part"]:
        library = part["library"]
        for chapter in part.get("chapter", []):
            key = (library, chapter["folder"])
            listed.add(key)
            if key in used:
                entry = (library, chapter["folder"], chapter["title"], part["title"])
                (front if chapter.get("front") else body).append(entry)
        extra = sorted(c for lib, c in used if lib == library and (lib, c) not in listed)
        body += [(library, c, c, part["title"]) for c in extra]
        listed.update((library, c) for c in extra)
    return front + body


def file_key(module: str, library: str, chapter: str) -> str:
    """The name of a module's file in its chapter's section list, or the module itself if it lies
    outside the chapter."""
    for prefix, shown in ((f"{library}.{chapter}.", ""), (f"{library}.Spec.{chapter}.", "Spec."),
                          (f"{library}.Interface.{chapter}.", "Interface.")):
        if module.startswith(prefix):
            return shown + module[len(prefix):]
    if module == f"{library}.Interface.{chapter}":
        return "Interface"
    return module


def module_of(key: str, library: str, chapter: str) -> str:
    """The module a section list's file names: the inverse of `file_key`."""
    if key == "Interface":
        return f"{library}.Interface.{chapter}"
    for shown, prefix in (("Spec.", f"{library}.Spec.{chapter}."),
                          ("Interface.", f"{library}.Interface.{chapter}.")):
        if key.startswith(shown):
            return prefix + key[len(shown):]
    return f"{library}.{chapter}.{key}"


def sections_path(root: Path, library: str, folder: str) -> Path:
    return root / "book" / library / folder / "sections.toml"


def read_sections(root: Path, library: str, folder: str) -> list[dict] | None:
    """A chapter's curated sections, each a title and its files, or None if it has no list."""
    path = sections_path(root, library, folder)
    if not path.exists():
        return None
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    return [{"title": s["title"], "files": list(s.get("files", [])),
             "notes": list(s.get("notes", []))} for s in data["section"]]


def declaration_notes(notes: dict) -> dict[str, str]:
    """The note of each declaration: its Lean declarations, and the Mathlib theorem a restatement
    names, since a proof that uses the original uses the fact the note states."""
    found = {n.front["restates_mathlib"]: n.id for n in notes.values()
             if isinstance(n.front.get("restates_mathlib"), str)}
    found.update({name: n.id for n in notes.values() for name in n.lean})
    return found


def edges_of(notes: dict, decls: dict, deps: dict[str, set[str]]) -> list[dict]:
    """The edges between notes, each once, of the strongest kind that joins them."""
    by_decl = declaration_notes(notes)
    found: dict[tuple[str, str], str] = {}

    def add(source: str, target: str, kind: str) -> None:
        if source != target and target in notes and (source, target) not in found:
            found[(source, target)] = kind

    for note in notes.values():
        for dep in sorted(deps.get(note.id, set())):
            add(note.id, dep, "statement")
    for note in notes.values():
        for name in note.lean:
            for item in decls.get(name, {}).get("local_closure", []):
                if item["name"] in by_decl:
                    add(note.id, by_decl[item["name"]], "reads")
    # The upstream constants a statement stops at, which have notes of their own. The notation
    # chapter is left out both ways: every statement uses it, and the book prints it first.
    for note in notes.values():
        if note.chapter == NOTATION:
            continue
        for name in note.lean:
            for item in decls.get(name, {}).get("upstream", []):
                target = by_decl.get(item["name"])
                if target and notes[target].chapter != NOTATION:
                    add(note.id, target, "statement")
    for note in notes.values():
        for name in note.lean:
            # What the proof uses directly, and what it reaches through helpers with no note.
            for field in ("proof_uses", "proof_reaches"):
                for used in decls.get(name, {}).get(field, []):
                    if used in by_decl:
                        add(note.id, by_decl[used], "proof")
    for note in notes.values():
        for link in note.links:
            add(note.id, link, "link")
    return [{"from": s, "to": t, "kind": k} for (s, t), k in sorted(found.items())]


def _post_order(start: str, uses: dict[str, list[str]], allowed: set[str], seen: set[str],
                out: list[str]) -> None:
    """Append, depth first, each note `start` reaches inside `allowed` before the notes that use
    it. A cycle, which only notes naming several declarations can make, is broken where met."""
    stack: list[tuple[str, int]] = [(start, 0)]
    on_stack = {start}
    seen.add(start)
    while stack:
        node, index = stack[-1]
        children = uses.get(node, [])
        if index < len(children):
            stack[-1] = (node, index + 1)
            child = children[index]
            if child in allowed and child not in seen:
                seen.add(child)
                on_stack.add(child)
                stack.append((child, 0))
        else:
            stack.pop()
            on_stack.discard(node)
            out.append(node)


def propose_chapter(ids: list[str], notes: dict, edges: list[dict],
                    modules: dict[str, str] | None = None) -> list[dict]:
    """The chapter in sections, each a title, its anchor or None, and its notes in order. Results
    that no other result of the chapter needs, and that need none but preliminaries, are grouped
    by the Lean module of their declaration, from `modules`."""
    modules = modules or {}
    members = set(ids)
    kind_rank = {"definition": 0}

    def key(n: str) -> tuple[int, str]:
        return (kind_rank.get(notes[n].type, 1), n)

    uses: dict[str, list[str]] = {n: [] for n in ids}
    used_by: dict[str, set[str]] = {n: set() for n in ids}
    for edge in edges:
        if edge["kind"] in ORDER_KINDS and edge["from"] in members and edge["to"] in members:
            uses[edge["from"]].append(edge["to"])
            used_by[edge["to"]].add(edge["from"])
    for n in uses:
        uses[n] = sorted(set(uses[n]), key=key)

    def reach(start: str) -> set[str]:
        out: list[str] = []
        _post_order(start, uses, members, set(), out)
        return set(out)

    anchors = [n for n in ids if not used_by[n] and notes[n].type != "definition"]
    reaches = {a: reach(a) for a in anchors}
    anchors.sort(key=lambda a: (len(reaches[a]), a))
    count = {n: 0 for n in ids}
    for a in anchors:
        for n in reaches[a]:
            count[n] += 1
    # Preliminaries: what several anchors share, what no anchor needs, and all that those use.
    seeds = [n for n in ids if count[n] != 1]
    prelim: set[str] = set()
    for n in seeds:
        prelim |= reach(n)

    sections: list[dict] = []
    seen: set[str] = set()
    order: list[str] = []
    # Anchors have no users in the chapter, so none is a preliminary. Preliminaries come in the
    # order the anchors first need them.
    for a in anchors:
        walk: list[str] = []
        _post_order(a, uses, reaches[a], set(), walk)
        for n in walk:
            if n in prelim and n not in seen:
                seen.add(n)
                order.append(n)
    for n in sorted(prelim, key=key):
        if n not in seen:
            _post_order(n, uses, prelim, seen, order)
    if order:
        sections.append({"title": "Preliminaries", "anchor": None, "notes": order})
    others: list[str] = []
    for a in anchors:
        group: list[str] = []
        _post_order(a, uses, reaches[a] - prelim, seen, group)
        if len(group) < 2:
            others += group
        else:
            sections.append({"title": notes[a].title, "anchor": a, "notes": group})
    by_module: dict[str, list[str]] = {}
    for n in others:
        by_module.setdefault(modules.get(n, ""), []).append(n)
    rest: list[str] = []
    for module in sorted(by_module):
        group = sorted(by_module[module], key=key)
        if module and len(group) >= 2:
            sections.append({"title": f"Further results: {module.rsplit('.', 1)[-1]}",
                             "anchor": None, "module": module, "notes": group})
        else:
            rest += group
    if rest:
        sections.append({"title": "Other results", "anchor": None,
                         "notes": sorted(rest, key=lambda n: (modules.get(n, ""), n))})
    placed = [n for s in sections for n in s["notes"]]
    assert sorted(placed) == sorted(ids), "every note of the chapter is placed once"
    return sections


def graph_order(ids: list[str], notes: dict, edges: list[dict],
                modules: dict[str, str] | None = None) -> list[str]:
    """The notes `ids` in the order `propose_chapter` gives them, without its sections."""
    return [n for s in propose_chapter(ids, notes, edges, modules) for n in s["notes"]]


def curated_sections(root: Path, library: str, folder: str, ids: list[str], notes: dict,
                     edges: list[dict], modules: dict[str, str]) -> tuple[list[dict], list[str]]:
    """The chapter's sections from its list, each ordered by the graph, and what is wrong with the
    list: a file that doesn't exist or is listed twice, a note named twice or not in the chapter,
    and a file with notes that isn't listed. A chapter with no list is one section with no
    title."""
    listed = read_sections(root, library, folder)
    if listed is None:
        order = graph_order(ids, notes, edges, modules)
        return [{"title": None, "anchor": None, "notes": order}], []
    problems: list[str] = []
    where: dict[str, int] = {}
    for i, section in enumerate(listed):
        for key in section["files"]:
            if key in where:
                problems.append(f"{key} is listed in two sections")
            where.setdefault(key, i)
            path = root / "lean" / (module_of(key, library, folder).replace(".", "/") + ".lean")
            if not path.exists():
                problems.append(f"{key} names no Lean file ({path.relative_to(root)})")
    named: dict[str, int] = {}
    members = set(ids)
    for i, section in enumerate(listed):
        for n in section["notes"]:
            if n in named:
                problems.append(f"note {n} is named in two sections")
            elif n not in members:
                problems.append(f"note {n} isn't in the chapter")
            else:
                named[n] = i
    groups: list[list[str]] = [[] for _ in listed]
    rest: list[str] = []
    unlisted: set[str] = set()
    imported: list[str] = []
    for n in ids:
        key = file_key(modules.get(n, ""), library, folder)
        if n in named:
            groups[named[n]].append(n)
        elif notes[n].front.get("upstream"):
            imported.append(n)
        elif key in where:
            groups[where[key]].append(n)
        else:
            rest.append(n)
            unlisted.add(key or "(no Lean)")
    # A note on an upstream declaration has no Lean file here. It goes into the first section
    # that uses it, directly or through other upstream notes, or, if none does, the first.
    users: dict[str, set[str]] = {}
    for e in edges:
        if e["kind"] in ORDER_KINDS:
            users.setdefault(e["to"], set()).add(e["from"])
    place = {n: i for i, g in enumerate(groups) for n in g}
    pending = list(imported)
    while pending:
        progress = False
        for n in list(pending):
            found = [place[u] for u in users.get(n, ()) if u in place]
            if found:
                place[n] = min(found)
                pending.remove(n)
                progress = True
        if not progress:
            break
    first = next((i for i, g in enumerate(groups) if g), 0)
    for n in imported:
        groups[place.get(n, first)].append(n)
    problems += [f"{key} has notes and no section" for key in sorted(unlisted)]
    sections = [{"title": s["title"], "anchor": None, "files": s["files"] + s["notes"],
                 "notes": graph_order(g, notes, edges, modules)}
                for s, g in zip(listed, groups) if g]
    if rest:
        sections.append({"title": "Other results", "anchor": None, "files": sorted(unlisted),
                         "notes": graph_order(rest, notes, edges, modules)})
    return sections, problems


def section_uses(sections: list[dict], edges: list[dict]) -> list[dict]:
    """The edges from a note to a note of a later section of the same chapter."""
    place = {n: i for i, s in enumerate(sections) for n in s["notes"]}
    return [e for e in edges if e["kind"] in ORDER_KINDS and e["from"] in place
            and e["to"] in place and place[e["to"]] > place[e["from"]]]


def violations(order: list[str], edges: list[dict], kinds=ORDER_KINDS) -> int:
    """How many edges of these kinds, inside the order, point to a note printed later."""
    place = {n: i for i, n in enumerate(order)}
    return sum(1 for e in edges if e["kind"] in kinds and e["from"] in place and e["to"] in place
               and place[e["to"]] > place[e["from"]])


def build(root: Path, notes: dict, records: dict, decls: dict, deps: dict[str, set[str]]) -> dict:
    """The graph, each chapter's current and proposed order, and the edges against book order."""
    edges = edges_of(notes, decls, deps)
    modules = {n.id: decls.get(n.lean[0], {}).get("module", "") if n.lean else ""
               for n in notes.values()}
    sequence = chapter_sequence(root, notes)
    position = {(lib, folder): i for i, (lib, folder, _, _) in enumerate(sequence)}
    chapters = []
    for lib, folder, title, part in sequence:
        ids = sorted(n.id for n in notes.values() if (n.library, n.chapter) == (lib, folder))
        paper = book.paper_record(root, folder) if lib == "Papers" else {}
        try:
            if paper:
                current = book.paper_order(ids, deps, notes, paper, records)
            else:
                current = book.order_notes(ids, deps)
        except ValueError:
            current = ids
        if paper:
            sections, problems = propose_chapter(ids, notes, edges, modules), []
        else:
            sections, problems = curated_sections(root, lib, folder, ids, notes, edges, modules)
        proposed = [n for s in sections for n in s["notes"]]
        chapters.append({
            "library": lib, "folder": folder, "title": title, "part": part,
            "current": current, "sections": sections, "source_order": bool(paper),
            "curated": sections_path(root, lib, folder).exists(), "problems": problems,
            "section_uses": [] if paper else section_uses(sections, edges),
            "current_violations": violations(current, edges),
            "proposed_violations": violations(proposed, edges),
        })
    backward = []
    for e in edges:
        a, b = notes[e["from"]], notes[e["to"]]
        if e["kind"] in ORDER_KINDS and position[(b.library, b.chapter)] > position[
                (a.library, a.chapter)]:
            backward.append(e)
    nodes = []
    for n in sorted(notes.values(), key=lambda n: n.id):
        record = records.get(n.id, {})
        nodes.append({
            "id": n.id, "title": n.title, "summary": n.front.get("summary", ""),
            "type": n.type, "library": n.library, "chapter": n.chapter,
            "lean": n.lean[0] if n.lean else "", "module": modules[n.id],
            "label": record.get("label", ""), "review": record.get("review", ""),
            "in_book": bool(record.get("in_book")),
        })
    return {"nodes": nodes, "edges": edges, "chapters": chapters, "backward": backward}


def summary(data: dict) -> list[str]:
    """A few lines on the graph, for the terminal."""
    counts = {k: sum(1 for e in data["edges"] if e["kind"] == k) for k in KINDS}
    lines = [f"{len(data['nodes'])} notes, {len(data['edges'])} edges: "
             + ", ".join(f"{counts[k]} {k}" for k in KINDS) + "."]
    before = sum(c["current_violations"] for c in data["chapters"])
    after = sum(c["proposed_violations"] for c in data["chapters"])
    lines.append(f"Inside chapters, {before} uses come before what they use in the current order, "
                 f"and {after} in the proposed one.")
    lines.append(f"{len(data['backward'])} uses reach a later chapter.")
    curated = [c for c in data["chapters"] if c.get("curated")]
    lines.append(f"{len(curated)} chapters have a section list: "
                 f"{sum(len(c['problems']) for c in curated)} problems with the lists, and "
                 f"{sum(len(c['section_uses']) for c in curated)} uses of a later section.")
    return lines


def chapter_report(data: dict, notes: dict, library: str, folder: str) -> list[str]:
    """One chapter's proposed order, by section, with each note's place in the current order."""
    for chapter in data["chapters"]:
        if (chapter["library"], chapter["folder"]) == (library, folder):
            break
    else:
        raise SystemExit(f"no chapter {library}/{folder} has notes")
    place = {n: i + 1 for i, n in enumerate(chapter["current"])}
    lines = [f"{chapter['title']} ({library}/{folder}): {len(place)} notes. Uses printed before "
             f"what they use: {chapter['current_violations']} now, "
             f"{chapter['proposed_violations']} proposed.", ""]
    number = 0
    lines += [f"Section list: {p}" for p in chapter.get("problems", [])]
    if chapter.get("problems"):
        lines.append("")
    for section in chapter["sections"]:
        lines.append(f"## {section['title'] or '(no sections)'}")
        for n in section["notes"]:
            number += 1
            kind = "def" if notes[n].type == "definition" else "thm"
            lines.append(f"{number:4}  (now {place[n]:3})  {kind}  {n}")
        lines.append("")
    if chapter.get("section_uses"):
        lines.append("Uses of a later section:")
        lines += [f"  {e['from']} -> {e['to']} ({e['kind']})" for e in chapter["section_uses"]]
        lines.append("")
    later = [e for e in data["backward"] if (notes[e["from"]].library, notes[e["from"]].chapter)
             == (library, folder)]
    if later:
        lines.append("Uses of later chapters:")
        lines += [f"  {e['from']} -> {e['to']} ({notes[e['to']].library}/{notes[e['to']].chapter},"
                  f" {e['kind']})" for e in later]
    return lines


def write(data: dict, out: Path) -> list[Path]:
    """Write graph.json and the interactive graph.html into `out`."""
    out.mkdir(parents=True, exist_ok=True)
    as_json = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    (out / "graph.json").write_text(as_json + "\n", encoding="utf-8")
    template = (Path(__file__).resolve().parent / "graph_view.html").read_text(encoding="utf-8")
    page = template.replace("/*GRAPH_DATA*/null", as_json.replace("</", "<\\/"))
    (out / "graph.html").write_text(page, encoding="utf-8")
    return [out / "graph.json", out / "graph.html"]
