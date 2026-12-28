"""Turn notes' Statement sections into LaTeX, and assemble the two editions of the book."""
from __future__ import annotations

import os
import re
import subprocess
import tomllib
import unicodedata
from pathlib import Path

import project
import references


class StatementError(ValueError):
    pass


FORBIDDEN = [
    (re.compile(r"(?m)^#"), "headings"),
    (re.compile(r"`"), "code or Lean"),
    (re.compile(r"(?m)^\s*\|"), "tables"),
    (re.compile(r"(?m)^[ \t]+[-*] "), "nested lists"),
    (re.compile(r"<[a-zA-Z/!]"), "HTML"),
]
ESCAPES = {"%": r"\%", "&": r"\&", "#": r"\#", "_": r"\_", "~": r"\textasciitilde{}", "^": r"\^{}"}


def check_statement(text: str) -> list[str]:
    """Why a Statement falls outside the permitted Markdown, or an empty list."""
    problems = [f"contains {name}" for pattern, name in FORBIDDEN if pattern.search(text)]
    if not text.strip():
        problems.append("is empty")
    for char in sorted(set(text)):
        if ord(char) > 0xFF and char not in "–—‘’“”":
            problems.append(f"has the character {char}, which pdfLaTeX can't print: use maths")
    for alias in re.findall(r"\[\[[^\]|]+\|([^\]]*)\]\]", text):
        if "|" in alias:
            problems.append("has a vertical bar in a link's display text")
    without_display = re.sub(r"\$\$.*?\$\$", "", text, flags=re.S)
    if without_display.count("$") % 2:
        problems.append("has an unmatched $")
    if text.count("$$") % 2:
        problems.append("has an unmatched $$")
    unescaped = re.sub(r"\\[{}]", "", text)
    for maths in re.findall(r"\$\$.*?\$\$|\$[^$]*\$", unescaped, flags=re.S):
        if maths.count("{") != maths.count("}"):
            problems.append(f"has unbalanced braces in the maths {maths[:40]!r}")
            break
    return problems


def escape_text(text: str) -> str:
    """Prose as LaTeX. A line may break after a slash, an underscore, or a dot before a letter, so
    that a path or a Lean name, which has no space to break at, doesn't run into the margin."""
    out = "".join(ESCAPES.get(c, c) for c in text)
    return re.sub(r"(/|\\_|\.(?=[A-Za-z]))(?=[^\s\\])", r"\1\\allowbreak{}", out)


def mark_title(latex: str, limit: int = 48) -> str | None:
    """A shorter form of a heading's LaTeX for the running head, or None if it fits: the words that
    fit in `limit` characters, and an ellipsis. A running head is set in capitals on one line, and
    a long title would run into the margin."""
    if len(re.sub(r"\\[A-Za-z]+|[{}$]", "", latex)) <= limit:
        return None
    kept: list[str] = []
    for word in latex.split(" "):
        if len(re.sub(r"\\[A-Za-z]+|[{}$]", "", " ".join(kept + [word]))) > limit:
            break
        kept.append(word)
    short = " ".join(kept)
    while short.count("$") % 2 or short.count("{") != short.count("}"):
        kept.pop()
        short = " ".join(kept)
    return short + r"\ldots"


def pdf_safe(latex: str) -> str:
    """A title for a heading: each piece of maths in it is given a plain text for the PDF's
    bookmarks, which can't hold maths (`hyperref` warns "Token not allowed in a PDF string")."""
    def plain(match: re.Match) -> str:
        text = re.sub(r"\\([A-Za-z]+)", r"\1", match.group(1))
        return rf"\texorpdfstring{{{match.group(0)}}}{{{re.sub(r'[\\^_{}$]', '', text)}}}"

    return re.sub(r"\$([^$]*)\$", plain, latex)


def title_inline(text: str, titles: dict[str, str]) -> str:
    """`inline`, for a title that goes into a heading and so into the bookmarks."""
    return pdf_safe(inline(text, titles))


def marked(command: str, latex: str) -> str:
    """A heading command, with a shorter running head after it if the title is long."""
    short = mark_title(latex)
    mark = "chaptermark" if command == "chapter" else "sectionmark"
    return rf"\{command}{{{latex}}}" + (rf"\{mark}{{{short}}}" if short else "")


def heading(text: str) -> str:
    """A part or chapter title. `amsbook` sets running heads in capitals, and with `pdflatex` that
    breaks a UTF-8 dash into invalid bytes when the page is shipped out, so dashes are written as
    TeX ligatures here."""
    return title_inline(text, {}).replace("\u2013", "--").replace("\u2014", "---")


SUPERSCRIPTS = {"\u00b9": "1", "\u00b2": "2", "\u00b3": "3", "\u2070": "0", "\u2074": "4",
                "\u2075": "5", "\u2076": "6", "\u2077": "7", "\u2078": "8", "\u2079": "9"}
ACCENTS = {"\u0301": "'", "\u0300": "`", "\u0302": "^", "\u0308": '"', "\u030c": "v",
           "\u0303": "~", "\u0327": "c"}


def section_heading(text: str) -> str:
    """A section title made from a note's title. Titles are not held to the Statement grammar, and
    running heads break on letters that aren't ASCII, so superscript digits and accented letters
    are written as TeX commands."""
    out = []
    for c in heading(text):
        if c in SUPERSCRIPTS:
            out.append(rf"\textsuperscript{{{SUPERSCRIPTS[c]}}}")
            continue
        parts = unicodedata.normalize("NFD", c)
        if ord(c) > 127 and len(parts) == 2 and parts[1] in ACCENTS and ord(parts[0]) < 128:
            out.append(rf"\{ACCENTS[parts[1]]}{{{parts[0]}}}")
        else:
            out.append(c)
    return "".join(out)


BREAKS = re.compile(r"\\(?:le|leq|ge|geq|in|notin|to|ne|neq|subset|subseteq|supset|supseteq|cup|cap|"
                    r"times|cdot|approx|equiv|lt|gt|pm|mp|mid|ll|gg|sim|setminus|rightarrow|"
                    r"leftarrow|Rightarrow|Longrightarrow|mapsto|wedge|vee)(?![A-Za-z])|[=<>+\-]")


def longest_unbreakable(math: str) -> int:
    """About how many characters of an inline formula TeX can't break between: the longest stretch
    without a relation or a binary operator outside braces."""
    flat = math
    while True:
        reduced = re.sub(r"\{[^{}]*\}", "", flat)
        if reduced == flat:
            break
        flat = reduced
    return max((len(re.sub(r"\\[A-Za-z]+", "x", part)) for part in BREAKS.split(flat)), default=0)


def inline_math(piece: str) -> str:
    """An inline formula. One with a stretch too long to break is scaled down if it overruns the
    line, by `\\fitmath` of the preamble, so that it doesn't run into the margin."""
    if longest_unbreakable(piece[1:-1]) > 25:
        return rf"\fitmath{{{piece[1:-1]}}}"
    return piece


def inline(text: str, titles: dict[str, str]) -> str:
    """Convert prose with inline maths, emphasis and links. Maths passes through unchanged.

    Maths and links are set aside first, so that emphasis can span them, and so that `*` or `_`
    inside maths isn't touched.
    """
    kept: list[str] = []

    def keep(match: re.Match) -> str:
        piece = match.group(0)
        if piece.startswith("[["):
            target, _, alias = piece[2:-2].partition("|")
            shown = inline(alias or titles.get(target, target), titles)
            piece = rf"\notelink{{res:{target}}}{{{shown}}}"
        else:
            piece = inline_math(piece)
        kept.append(piece)
        return f"\x00{len(kept) - 1}\x00"

    protected = re.sub(r"\[\[[^\]]+\]\]|\$[^$]*\$", keep, text)
    converted = escape_text(protected)
    converted = re.sub(r"\*\*([^*]+)\*\*", r"\\textbf{\1}", converted)
    converted = re.sub(r"\*([^*]+)\*", r"\\emph{\1}", converted)
    return re.sub(r"\x00(\d+)\x00", lambda m: kept[int(m.group(1))], converted)


def outside_environments(math: str) -> str:
    """The maths without what is inside its `\\begin ... \\end` environments, where `&` and `\\\\` belong
    to the environment."""
    inner = re.compile(r"\\begin\{([A-Za-z*]+)\}(?:(?!\\begin\{).)*?\\end\{\1\}", re.S)
    while True:
        reduced = inner.sub("", math)
        if reduced == math:
            return math
        math = reduced


def statement_to_latex(text: str, titles: dict[str, str]) -> str:
    out = []
    for block in re.split(r"(\$\$.*?\$\$)", text.strip(), flags=re.S):
        if block.startswith("$$"):
            math = block[2:-2].strip()
            # A display wider than the page is scaled down to fit. One that sets its own line
            # breaks or alignment is left as written.
            if not re.search(r"\\\\|&|\\tag|\\label", outside_environments(math)):
                math = r"\adjustbox{max width=\linewidth}{$\displaystyle " + math + "$}"
            out.append("\\[\n" + math + "\n\\]")
        elif block.strip():
            # Consecutive prose lines are converted together, so that inline maths or emphasis
            # wrapped across a line break is still recognised.
            items: list[str] = []
            prose: list[str] = []
            lines = []
            for line in block.strip("\n").splitlines():
                if line.startswith("- "):
                    if prose:
                        lines.append(inline("\n".join(prose), titles))
                        prose = []
                    items.append(r"\item " + inline(line[2:], titles))
                else:
                    if items:
                        lines.append("\\begin{itemize}\n" + "\n".join(items) + "\n\\end{itemize}")
                        items = []
                    prose.append(line)
            if prose:
                lines.append(inline("\n".join(prose), titles))
            if items:
                lines.append("\\begin{itemize}\n" + "\n".join(items) + "\n\\end{itemize}")
            out.append("\n".join(lines))
    return "\n".join(out)


def fragment(note, titles: dict[str, str]) -> str:
    """The LaTeX for one note. A theorem reads the same in every edition and at every level."""
    env = "definition" if note.type == "definition" else "theorem"
    title = inline(note.title, titles)
    # An upstream result says where it comes from, as in "Rellich–Kondrachov; TauCeti".
    if note.front.get("upstream"):
        title = f"{title}; {inline(str(note.front['upstream']), titles)}"
    sources = note.front.get("sources", [])
    # Where a References section says where the text states it, the citation says so too.
    loci = references.citation_locus(note) if hasattr(note, "sections") else {}
    cite = "".join(rf"~\cite[{escape_text(loci[key])}]{{{key}}}" if key in loci
                   else rf"~\cite{{{key}}}" for key in sources)
    return (
        # The named destination is what a written proof's PDF links back to.
        f"\\begin{{{env}}}[{{{title}{cite}}}]\\label{{res:{note.id}}}"
        f"\\hypertarget{{res:{note.id}}}{{}}\n"
        f"{statement_to_latex(note.statement, titles)}\n"
        f"\\end{{{env}}}\n"
    )


def order_notes(ids: list[str], deps: dict[str, set[str]], rank=None) -> list[str]:
    """Order so that each note follows the notes its statement depends on. Ties go by `rank`, if
    given, and then by name."""
    remaining = sorted(ids, key=lambda n: (rank(n), n)) if rank else sorted(ids)
    done: list[str] = []
    while remaining:
        ready = [n for n in remaining if not (deps.get(n, set()) & set(remaining))]
        if not ready:
            raise ValueError(f"circular statement dependencies among {remaining}")
        done.append(ready[0])
        remaining.remove(ready[0])
    return done


def sectioned(ids: list[str], sections: list[dict]) -> tuple[list[str], dict[str, str]]:
    """The notes `ids` in the order of `sections`, leaving out the others, and the title of each
    section that still has a note and a title, keyed by its first note. A note no section names
    comes last."""
    wanted = set(ids)
    ordered: list[str] = []
    starts: dict[str, str] = {}
    for section in sections:
        kept = [n for n in section["notes"] if n in wanted]
        if kept:
            if section["title"]:
                starts[kept[0]] = section["title"]
            ordered += kept
    ordered += sorted(wanted - set(ordered))
    return ordered, starts


def paper_record(root: Path, slug: str) -> dict:
    """A paper's registry record, or nothing. `mfg.py check` requires one for each paper chapter."""
    path = root / "paper_registry" / f"{slug}.toml"
    return tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}


def paper_order(ids: list[str], deps: dict[str, set[str]], notes: dict, paper: dict,
                records: dict[str, dict]) -> list[str]:
    """The paper's definitions, and then its results in its inventory's order, which is the paper's.

    A note still follows what it uses. Direct statement dependencies don't see inside a definition's
    body, so this adds the notes its Lean closure reaches, and those its Statement links to. A link
    may be an explanatory forward reference, so links give way if they form a cycle.
    """
    position = {t.get("note"): i for i, t in enumerate(paper.get("theorem", []))}

    def rank(note_id: str) -> tuple[int, int]:
        if notes[note_id].type == "definition":
            return (0, 0)
        return (1, position.get(note_id, len(position)))

    used = {n: deps.get(n, set()) | set(records[n].get("needs", [])) for n in ids}
    try:
        return order_notes(ids, {n: used[n] | set(notes[n].links) for n in ids}, rank)
    except ValueError:
        return order_notes(ids, used, rank)


def covers(theorem: dict, records: dict[str, dict]) -> bool:
    """Whether an inventory entry counts, by section 10 of plan.md: an admitted result that's the
    paper's statement, or differs from it with a checked derivation. A restricted case never counts.

    A derivation is a Lean declaration. It counts only if it's the declaration of a note that's
    itself admitted to the book, so that its proof is checked and its statement reviewed. A name
    that resolves to no such note counts for nothing, however plausible it reads."""
    record = records.get(theorem.get("note", ""))
    if not record or not record["in_book"]:
        return False
    kind = theorem.get("correspondence")
    if kind == "exact":
        return True
    derivation = theorem.get("derivation")
    return (kind in ("generalized", "mismatch") and bool(derivation)
            and any(r.get("in_book") and r.get("lean_declaration") == derivation
                    for r in records.values()))


def inventory_reviewed(paper: dict) -> bool:
    """Whether the inventory was reviewed against the source the record now names. A review of an
    earlier source file, or one with no source hash to compare, doesn't count."""
    reviewed = paper.get("inventory_reviewed_at_sha")
    return bool(reviewed) and reviewed == paper.get("source_sha256")


def paper_volume(slug: str, records: dict[str, dict], notes: dict) -> set[str]:
    """The notes of a paper's own volume: the paper's, and every shared definition and result they
    use or link to, however far, so that the volume reads on its own. Each shared note stays in
    its own part and chapter, and has one canonical text, printed here as in the main book."""
    wanted = {n for n, note in notes.items() if note.library == "Papers" and note.chapter == slug}
    stack = list(wanted)
    while stack:
        note_id = stack.pop()
        for other in set(records[note_id].get("needs", [])) | set(notes[note_id].links):
            if other in notes and other not in wanted:
                wanted.add(other)
                stack.append(other)
    return wanted


def coverage_line(paper: dict, records: dict[str, dict]) -> str:
    """The line in section 11 of plan.md, which shows readers what the chapter leaves out."""
    required = [t for t in paper.get("theorem", []) if t.get("required", True)]
    if not required:
        return "Coverage: no inventory of this paper's results has been written yet."
    noun = "main theorem" if len(required) == 1 else "main theorems"
    done = sum(covers(t, records) for t in required)
    caveat = "" if inventory_reviewed(paper) else ", in an inventory not yet reviewed"
    return f"Coverage: {done} of {len(required)} {noun}{caveat}."


def paper_header(paper: dict, records: dict[str, dict], entry: dict | None = None) -> list[str]:
    """What a paper chapter prints before its results: title and authors, citation, source version
    and coverage. The title and authors come from the bibliography entry, when there is one."""
    version = []
    if paper.get("arxiv"):
        version.append(f"arXiv:{paper['arxiv']}")
    if paper.get("source_sha256"):
        version.append(f"source file with SHA-256 beginning {paper['source_sha256'][:12]}")
    source = ", ".join(version) or "not recorded"
    cite = rf"Formalized from~\cite{{{paper['citekey']}}}. " if paper.get("citekey") else ""
    byline = []
    entry = entry or {}
    if entry.get("title") and entry.get("author"):
        title = re.sub(r"\\textbrace(left|right)(\{\})?", "", entry["title"])
        year = f" ({entry['year']})" if entry.get("year") else ""
        byline = [rf"\noindent\emph{{{title}}}, by {project.display_authors(entry['author'])}{year}.\par"]
    return byline + [rf"\noindent {cite}Source version: {escape_text(source)}.",
            rf"\par\medskip\noindent {inline(coverage_line(paper, records), {})}\par\medskip"]


FINDING_KINDS = {"source-error": "Possible error in the source",
                 "deviation": "Deviation in this formalization",
                 "own-repair": "Repair made in this formalization"}
FINDING_STATUSES = {"open": "open, awaiting the author's judgement",
                    "confirmed-by-author": "confirmed by the author",
                    "rejected": "rejected", "resolved": "resolved"}


def papers_with_findings(root: Path) -> list[str]:
    """Slugs of registry records with at least one `[[finding]]`."""
    folder = root / "paper_registry"
    paths = sorted(folder.glob("*.toml")) if folder.is_dir() else []
    return [p.stem for p in paths if not p.name.startswith("_")
            and tomllib.loads(p.read_text(encoding="utf-8")).get("finding")]


def findings_page(paper: dict) -> list[str]:
    """A paper's errata and deviations. By the owner's decision, only the status edition prints it,
    and the book of results never does (section 11 of plan.md)."""
    findings = paper.get("finding", [])
    if not findings:
        return []
    out = [r"\section*{Errata and deviations}",
           r"\noindent Where this formalization departs from the source, and points in the source that "
           r"may need correction. A possible error is only a question for the author until it's marked "
           r"as confirmed by the author."]
    for finding in findings:
        kind = FINDING_KINDS.get(finding.get("kind", ""), finding.get("kind", ""))
        status = FINDING_STATUSES.get(finding.get("status", ""), finding.get("status", ""))
        where = inline(finding.get("where", ""), {})
        out += [rf"\par\medskip\noindent\textbf{{{escape_text(finding.get('id', ''))}.}} "
                rf"{escape_text(kind)}, {escape_text(status)}. Where: {where}.",
                rf"\par\noindent {inline(finding.get('summary', ''), {})}",
                rf"\par\noindent\textit{{Evidence.}} {inline(finding.get('evidence', ''), {})}"]
        if finding.get("convention_check"):
            out.append(rf"\par\noindent\textit{{Conventions checked.}} "
                       rf"{inline(finding['convention_check'], {})}")
    out.append(r"\par\medskip")
    return out


def document(
    root: Path,
    records: dict[str, dict],
    notes: dict,
    deps: dict[str, set[str]],
    edition: str,
    context: dict[str, str],
    only: set[str] | None = None,
    errata: bool = True,
    title: str | None = None,
    sections: dict[tuple[str, str], list[dict]] | None = None,
    written: set[str] | None = None,
) -> tuple[str, list[str]]:
    """Assemble a document. Returns its LaTeX and the notes it includes, in order.

    With `sections`, from `graph.build`, a chapter that has them, other than a paper's, is printed in
    their order and under their headings, and not by `order_notes`. A paper's chapter keeps the
    paper's order. Each note in `written` is followed by a link to the PDF of its written proof, in
    `proofs/` beside the book's.

    The status edition prints each paper chapter's errata and deviations, unless `errata` is false,
    as for a single result. Built whole, it also prints a chapter for a paper with findings and no
    results yet. The book of results never prints them.
    """
    structure = tomllib.loads((root / "book" / "structure.toml").read_text(encoding="utf-8"))
    status_edition = edition == "status"
    included = {
        n for n, r in records.items() if (r["in_status_edition"] if status_edition else r["in_book"])
    }
    if only is not None:
        included &= only
    preamble = (root / "book" / "_template" / "preamble.tex").read_text(encoding="utf-8")
    out = [preamble]
    if status_edition:
        out.append(r"\usepackage{draftwatermark}\DraftwatermarkOptions{text={STATUS EDITION},scale=0.5}")
    volume = title
    title = "Lean4MFG: status edition" if status_edition else "Lean4MFG: book of results"
    if volume:  # A paper's own volume, which is still an edition of this project's book.
        title = rf"{inline(volume, {})}\\[1ex]\large {title.replace('Lean4MFG: ', 'Lean4MFG, ')}"
    out += [rf"\title{{{title}}}", r"\author{Diogo Gomes}", r"\begin{document}", r"\maketitle"]
    out.append(
        r"\noindent Definitions and theorems are stated in natural language. Their formal "
        r"counterparts are checked by Lean, and these descriptions have had a fidelity review. "
        r"Lean doesn't check English or typesetting."
        if not status_edition
        else r"\noindent This edition includes results that aren't proved. Each theorem carries a "
        r"status label, and neither the labels nor the descriptions are checked by Lean."
    )
    out.append(
        rf"\medskip\noindent Library commit {context['commit']}. Mathlib revision "
        rf"{context['mathlib']}. Status evaluated at {context['time']}."
    )
    if status_edition:
        counts = {}
        for n in included:
            label = records[n]["label"]
            if label:
                counts[label] = counts.get(label, 0) + 1
        rows = " \\\\ ".join(f"{k} & {counts.get(k, 0)}" for k in
                             ("Proved", "Imported", "In progress", "Queued", "False"))
        out.append(rf"\medskip\begin{{center}}\begin{{tabular}}{{lr}}{rows}\end{{tabular}}\end{{center}}")
    # The opening page, the message that started the project: in the whole book only, not in a
    # paper's own volume or a build of a few results.
    if not volume and only is None:
        out.append(r"\input{_template/how-it-started}")
    order: list[str] = []
    printed_part = False
    cited = False
    # Front chapters, such as notation and conventions, come before Part I.
    front = {(p["library"], c["folder"]): c["title"]
             for p in structure["part"] for c in p.get("chapter", []) if c.get("front")}
    for (library, folder), chapter_title in front.items():
        ids = [n for n in included if (notes[n].library, notes[n].chapter) == (library, folder)]
        if not ids:
            continue
        printed_part = True
        out.append(rf"\chapter*{{{inline(chapter_title, {})}}}")
        out.append(rf"\addcontentsline{{toc}}{{chapter}}{{{inline(chapter_title, {})}}}")
        for note_id in order_notes(ids, deps):
            order.append(note_id)
            out.append(rf"\input{{{Path(library) / folder / note_id}}}")
    for part in structure["part"]:
        chapters = [c for c in part.get("chapter", []) if not c.get("front")]
        names = [c["folder"] for c in chapters]
        members = {n for n in included if notes[n].library == part["library"]
                   and (part["library"], notes[n].chapter) not in front}
        names += sorted({notes[n].chapter for n in members} - set(names))
        titles = {c["folder"]: c["title"] for c in chapters}
        with_errata = status_edition and errata and part["library"] == "Papers"
        only_errata: list[str] = []
        if with_errata and only is None:
            chapters_used = {notes[n].chapter for n in members}
            only_errata = [s for s in papers_with_findings(root) if s not in chapters_used]
            names += [s for s in only_errata if s not in names]
        if not members and not only_errata:
            continue
        printed_part = True
        out.append(rf"\bookpart{{{part['id']}}}{{{heading(part['title'])}}}")
        for chapter in names:
            ids = [n for n in members if notes[n].chapter == chapter]
            if not ids and chapter not in only_errata:
                continue
            if part["library"] == "Papers":
                paper = paper_record(root, chapter)
                title = titles.get(chapter) or paper.get("title") or chapter
                out.append(marked("chapter", heading(title)))
                entry = project.bibliography_entry(root, paper.get("citekey", "")) if paper.get(
                    "citekey") else {}
                out += paper_header(paper, records, entry)
                cited = cited or bool(paper.get("citekey"))
                ordered = paper_order(ids, deps, notes, paper, records)
            else:
                out.append(marked("chapter", heading(titles.get(chapter, chapter))))
                ordered = order_notes(ids, deps)
            starts: dict[str, str] = {}
            if sections and part["library"] != "Papers" and (part["library"], chapter) in sections:
                ordered, starts = sectioned(ids, sections[(part["library"], chapter)])
            for note_id in ordered:
                if note_id in starts:
                    out.append(marked("section", section_heading(starts[note_id])))
                order.append(note_id)
                if status_edition and records[note_id]["label"]:
                    extra = records[note_id]["label_detail"]
                    label = records[note_id]["label"] + (f" ({extra})" if extra else "")
                    out.append(rf"\statuslabel{{{label}}}")
                path = Path(notes[note_id].library) / notes[note_id].chapter / note_id
                out.append(rf"\input{{{path}}}")
                if note_id in (written or set()):
                    out.append(rf"\writtenproof{{{note_id}}}")
                refutation = records[note_id].get("refutation")
                if status_edition and refutation:
                    names = {n.id: n.title for n in notes.values()}
                    cause = ("It is false mathematically." if refutation["cause"] == "mathematical"
                             else "It is false only as formalized.")
                    out.append(rf"\par\noindent\textsc{{Counterexample.}} "
                               rf"{inline(refutation['counterexample'], names)} {cause}")
                    if refutation.get("corrected"):
                        link = inline(f"[[{refutation['corrected']}]]", names)
                        out.append(rf"See the corrected statement, {link}.")
                    out.append(r"\par\medskip")
            if with_errata:
                out += findings_page(paper)
    if not printed_part:
        out.append(r"\bigskip\noindent No results are included yet.")
    if cited or any(notes[n].front.get("sources") for n in order):
        out += [r"\bibliographystyle{amsplain}", r"\bibliography{mfgv10_nn,proposed}"]
    out.append(r"\end{document}")
    return "\n".join(out) + "\n", order


def compile_pdf(root: Path, name: str, tex: str, folder: str = "") -> Path:
    build = root / "book" / "_build" / folder
    build.mkdir(parents=True, exist_ok=True)
    (build / f"{name}.tex").write_text(tex, encoding="utf-8")
    env = dict(os.environ)
    env["PATH"] = "/Library/TeX/texbin:" + env.get("PATH", "")
    env["TEXINPUTS"] = f"{root / 'book'}{os.pathsep}"
    env["BIBINPUTS"] = f"{root / 'bibliography'}{os.pathsep}"
    result = subprocess.run(
        ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", f"{name}.tex"],
        cwd=build, env=env, capture_output=True, text=True, errors="replace",
    )
    if result.returncode != 0:
        tail = "\n".join(result.stdout.splitlines()[-30:])
        raise RuntimeError(f"LaTeX failed for {name}:\n{tail}")
    return build / f"{name}.pdf"
