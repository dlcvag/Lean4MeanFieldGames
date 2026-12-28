#!/usr/bin/env python3
"""Build and validate a deformalization of a standalone Lean challenge.

A deformalization is a reading copy of a challenge file: every declaration, with its exact Lean
code, a human reading, and links to verbatim passages of the paper it formalizes, followed by the
passages themselves and the whole challenge as one listing.

    deformalize.py scan     <dir>   list the declarations the challenge has
    deformalize.py build    <dir>   write sources/, deformalization.tex and manifest.json
    deformalize.py validate <dir>   check the document against the frozen and the live sources

`<dir>` holds `paper_map.json`, the editorial input: titles, human readings and passage ranges.
`build` freezes the sources and writes the document from it. `validate` reads only the document,
the manifest and the sources: it never trusts `paper_map.json`, and never changes a file.

Standard library only. The declaration scanner handles the syntax of a challenge file (top-level
declarations at column 0, bodies indented), and is not a general Lean parser.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

SCHEMA = 1
KEYWORDS = ("abbrev", "def", "structure", "class", "inductive", "theorem", "lemma", "instance",
            "opaque", "axiom", "notation", "infix", "infixl", "infixr", "prefix", "postfix")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|scoped|local|"
                  r"unsafe|partial)\s+)*(" + "|".join(KEYWORDS) + r")\b\s*([^\s(:{\[]*)")
# Modifier letters that text fonts often lack, set as superscripts in listings.
SUPERSCRIPTS = {"ᵐ": "m", "ᵗ": "t", "ˢ": "s", "ˣ": "x", "ᵖ": "p", "ᵛ": "v", "ᶜ": "c", "ᵒ": "o",
                "ᵈ": "d", "ᵃ": "a", "ᵉ": "e", "ⁿ": "n", "ⁱ": "i", "ᵏ": "k", "ᵘ": "u", "ᵣ": "r"}
# Combining marks, which a monospaced font with a fallback often can't place: drawn over the
# character before them.
COMBINING = {"\u0304": r"\llap{\raisebox{0.42ex}{\textasciimacron}}",
             "\u0303": r"\llap{\raisebox{0.42ex}{\textasciitilde}}",
             "\u0302": r"\llap{\raisebox{0.42ex}{\textasciicircum}}"}
THEOREM_ENVS = {"theorem": "Theorem", "lemma": "Lemma", "corollary": "Corollary",
                "proposition": "Proposition", "definition": "Definition", "remark": "Remark",
                "example": "Example", "problem": "Problem", "assumption": "Assumption",
                "hyp": "Assumption", "conjecture": "Conjecture"}


def key_of(declared: dict) -> str:
    """The key of a scanned declaration: its name, or `line N` for an unnamed one, such as an
    instance or a notation, which `paper_map.json` and the manifest use."""
    return declared["declaration"] or f"line {declared['start_line']}"


class Failure(Exception):
    pass


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_lines(path: Path) -> list[str]:
    return path.read_bytes().decode("utf-8").split("\n")


def excerpt(lines: list[str], start: int, end: int) -> str:
    """Lines `start` to `end`, one-based and inclusive, each ending in a newline."""
    return "".join(line + "\n" for line in lines[start - 1:end])


# --------------------------------------------------------------------------------------------
# Scanning a challenge


def scan(lines: list[str]) -> list[dict]:
    """The top-level declarations of a challenge, each with its docstring and its line range."""
    found, namespaces, in_comment = [], [], False
    comment_start = 0
    doc_start = None  # First line of a docstring that ends just above the current line.
    index = 0
    while index < len(lines):
        line = lines[index]
        number = index + 1
        if in_comment:
            if "-/" in line:
                in_comment = False
                doc_start = comment_start if is_doc else None
            index += 1
            continue
        if line.startswith("/-"):
            is_doc = line.startswith("/--")
            comment_start = number
            if "-/" in line[2:]:
                doc_start = number if is_doc else None
            else:
                in_comment = True
            index += 1
            continue
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces and line.split()[1:] == namespaces[-1:]:
            namespaces.pop()
        match = DECL.match(line)
        if match and not line.startswith((" ", "\t")):
            last = index
            probe = index + 1
            while probe < len(lines) and (not lines[probe].strip()
                                          or lines[probe].startswith((" ", "\t"))):
                if lines[probe].strip():
                    last = probe
                probe += 1
            name = match.group(2)
            found.append({
                "kind": match.group(1),
                "name": name,
                "declaration": ".".join(namespaces + [name]) if name else "",
                "start_line": doc_start or number,
                "end_line": last + 1,
                "holes": sum(bool(re.search(r"\bsorry\b", text))
                             for text in lines[index:last + 1]),
            })
            index = last + 1
            doc_start = None
            continue
        if line.strip() and not line.startswith("@["):
            doc_start = None
        index += 1
    return found


# --------------------------------------------------------------------------------------------
# Building


def tex_path(text: str) -> str:
    return text.replace("\\", "/")


def escape(text: str) -> str:
    out = []
    for char in text:
        out.append({"\\": r"\textbackslash{}", "_": r"\_", "&": r"\&", "%": r"\%", "#": r"\#",
                    "$": r"\$", "{": r"\{", "}": r"\}", "^": r"\^{}", "~": r"\~{}"}.get(char,
                                                                                      char))
    return "".join(out)


def labels_from_aux(text: str) -> dict[str, str]:
    """`\\newlabel{name}{{number}{page}...}` lines of a LaTeX auxiliary file."""
    labels = {}
    for match in re.finditer(r"^\\newlabel\{((?:[^{}]|\{[^{}]*\})*)\}\{\{((?:[^{}]|\{[^{}]*\})*)\}", text, re.M):
        labels.setdefault(match.group(1), match.group(2))
    return labels


def preamble(spec: dict, labels: dict[str, str], paper_name: str, supers: str) -> list[str]:
    out = [
        r"\documentclass[10pt,a4paper]{article}",
        r"\usepackage[margin=22mm,headheight=14pt]{geometry}",
        r"\usepackage{fontspec}",
        r"\usepackage{unicode-math}",
        r"\setmainfont{TeX Gyre Pagella}",
        r"\setsansfont{TeX Gyre Heros}",
        r"\setmathfont{STIXTwoMath-Regular.otf}",
        r'\directlua{luaotfload.add_fallback("leanfallback", '
        r'{"file:STIXTwoMath-Regular.otf:mode=harf;"})}',
        r"\setmonofont{TeX Gyre Cursor}[RawFeature={fallback=leanfallback},Scale=0.91]",
        r"\usepackage{amsmath}",
        r"\usepackage{fvextra,newunicodechar}",
        r"\usepackage{xcolor,needspace,enumitem,booktabs}",
        r"\usepackage[unicode,colorlinks=true,linkcolor=blue!45!black,"
        r"urlcolor=blue!45!black]{hyperref}",
        r"\usepackage{bookmark}",
        r"\usepackage{fancyhdr}",
        r"\pagestyle{fancy}",
        r"\fancyhf{}",
        rf"\fancyhead[L]{{\small {spec['header']}}}",
        rf"\fancyhead[R]{{\small {spec['date']}}}",
        r"\fancyfoot[C]{\thepage}",
        r"\setlength{\parindent}{0pt}",
        r"\setlength{\parskip}{5pt}",
        r"\setlength{\emergencystretch}{2em}",
    ]
    for char in supers:
        shown = (rf"\textsuperscript{{{SUPERSCRIPTS[char]}}}" if char in SUPERSCRIPTS
                 else COMBINING[char])
        out.append(rf"\newunicodechar{{{char}}}{{{shown}}}")
    codes = "".join(rf"\catcode`{char}=\active" for char in supers)
    out += [
        r"\DefineVerbatimEnvironment{LeanCode}{Verbatim}{fontsize=\small,breaklines=true,"
        r"breakanywhere=true,numbers=left,numbersep=7pt,xleftmargin=24pt,frame=single,"
        r"rulecolor=\color{black!20},framesep=5pt" + (rf",codes*={{{codes}}}" if codes else "")
        + "}",
        r"\renewcommand{\theFancyVerbLine}{\scriptsize\color{black!50}\arabic{FancyVerbLine}}",
        r"\newcommand{\LeanSource}[2]{\href{sources/Challenge.lean}{\texttt{Challenge.lean}}, "
        r"lines #1--#2 (inclusive).}",
        r"\newcommand{\PaperSource}[2]{\noindent\textbf{Source:} \href{sources/" + paper_name
        + r"}{\texttt{" + escape(paper_name) + r"}}, lines #1--#2 (inclusive).}",
        r"\newcommand{\PaperLink}[1]{\hyperref[paper:#1]{passage \ref*{paper:#1}}}",
        r"\newcommand{\PaperLabelValue}[2]{\expandafter\def\csname PaperRef@#1\endcsname{#2}}",
        r"\newcommand{\OriginalRef}[1]{\ifcsname PaperRef@#1\endcsname\csname PaperRef@#1"
        r"\endcsname\else\textbf{[unresolved: \detokenize{#1}]}\fi}",
        r"\newcommand{\OriginalLabel}[1]{\ifmmode\tag{\OriginalRef{#1}}\fi}",
        r"\newcommand{\QuotedCite}[2][]{[\texttt{\detokenize{#2}}]}",
        # `align` and `gather` become their starred forms inside a quotation. Saved at the start
        # of the document, after `lineno` has wrapped them: the wrapped `\endalign*` calls
        # `\endalign`, so redefining `align` as `align*` by name would call itself forever.
        r"\AtBeginDocument{\expandafter\let\expandafter\PaperAlignStar\csname align*\endcsname"
        r"\let\PaperEndAlign\endalign"
        r"\expandafter\let\expandafter\PaperGatherStar\csname gather*\endcsname"
        r"\let\PaperEndGather\endgather}",
        # Inside a quotation, references print the paper's own numbers, labelled equations carry
        # the paper's tags, and unlabelled ones carry none.
        r"\newenvironment{PaperQuotation}{\begingroup\setlength{\parskip}{5pt}"
        r"\let\ref\OriginalRef\renewcommand{\eqref}[1]{\textup{(\OriginalRef{##1})}}"
        r"\let\label\OriginalLabel\expandafter\let\csname label@in@display\endcsname"
        r"\OriginalLabel\let\cite\QuotedCite"
        r"\renewenvironment{equation}{\csname equation*\endcsname}{\csname endequation*\endcsname}"
        r"\renewenvironment{align}{\let\endalign\PaperEndAlign\PaperAlignStar}{}"
        r"\renewenvironment{gather}{\let\endgather\PaperEndGather\PaperGatherStar}{}"
        r"\color{black!90}\hrule\medskip}{\par\medskip\hrule\endgroup}",
    ]
    for env, word in THEOREM_ENVS.items():
        style = r"\itshape" if env in ("theorem", "lemma", "corollary", "proposition") else ""
        out.append(rf"\newenvironment{{{env}}}[1][]{{\par\noindent\textbf{{{word}"
                   r"\if\relax\detokenize{#1}\relax\else\ (#1)\fi.}\ " + style + r"}{\par}")
    out.append(r"\newenvironment{proof}[1][]{\par\noindent\textit{Proof.}\ }{\par}")
    out += spec.get("paper_macros", [])
    out.append("")
    for label, value in labels.items():
        out.append(rf"\PaperLabelValue{{{label}}}{{{value}}}")
    return out


def build(folder: Path) -> None:
    spec = json.loads((folder / "paper_map.json").read_text(encoding="utf-8"))
    sources = folder / "sources"
    sources.mkdir(exist_ok=True)
    live = {key: (folder / spec["sources"][key]).resolve() for key in spec["sources"]}
    names = {"challenge": "Challenge.lean", "paper": live["paper"].name,
             "paper_labels": "paper-labels.aux"}
    frozen = {}
    for key, path in live.items():
        data = path.read_bytes()
        (sources / names[key]).write_bytes(data)
        frozen[key] = data
    challenge = frozen["challenge"].decode("utf-8").split("\n")
    paper = frozen["paper"].decode("utf-8").split("\n")
    labels = labels_from_aux(frozen["paper_labels"].decode("utf-8", errors="replace"))
    declarations = {key_of(d): d for d in scan(challenge)}

    quotes = {q["id"]: q for q in spec["quotes"]}
    entries, problems = [], []
    for section in spec["sections"]:
        for entry in section["entries"]:
            key = entry["declaration"]
            if key not in declarations:
                problems.append(f"paper_map.json names {key}, which the challenge doesn't declare")
                continue
            entries.append({**declarations.pop(key), **entry, "section": section["title"]})
            for quote in entry.get("quotes", []):
                if quote not in quotes:
                    problems.append(f"{key} links to a passage {quote} that isn't defined")
    problems += [f"the challenge declares {key}, which paper_map.json doesn't describe"
                 for key in declarations]
    if problems:
        raise Failure("\n".join(problems))
    entries.sort(key=lambda e: e["start_line"])
    width = max(2, len(str(len(entries))))
    for number, entry in enumerate(entries, 1):
        entry["id"] = f"D{number:0{width}d}"
    order = {e["declaration"]: e["id"] for e in entries}
    supers = "".join(sorted({c for c in frozen["challenge"].decode("utf-8") if c in SUPERSCRIPTS or c in COMBINING}))

    out = preamble(spec, labels, names["paper"], supers)
    out += [r"\begin{document}", r"\begin{center}",
            rf"{{\LARGE\bfseries {spec['title']}\par}}", r"\medskip",
            rf"{{\large {spec['subtitle']}\par}}", r"\medskip",
            rf"{spec['paper']}\par", r"\smallskip",
            rf"Prepared from the local sources on {spec['date']}", r"\end{center}", ""]
    for heading in ("Scope and how to read this document",
                    "Conventions that matter for a human check",
                    "What is checked automatically"):
        out.append(rf"\{'section' if heading.startswith('Scope') else 'subsection'}*{{{heading}}}")
        out += [paragraph + "\n" for paragraph in spec["front"][heading]]
    out.append(r"\subsection*{Frozen source fingerprints}")
    for key in ("challenge", "paper", "paper_labels"):
        out.append(rf"\noindent\textbf{{{escape(key)}:}} \path{{sources/{names[key]}}}\par"
                   rf"\noindent{{\scriptsize\texttt{{{sha(frozen[key])}}}}}\par\medskip")
    out.append(r"\clearpage{\fontsize{8.5}{9.5}\selectfont\setlength{\parskip}{0pt}"
               r"\tableofcontents}\clearpage")

    manifest_entries = []
    current = None
    for entry in entries:
        if entry["section"] != current:
            current = entry["section"]
            out.append(rf"\section{{{current}}}")
        code = excerpt(challenge, entry["start_line"], entry["end_line"])
        span = entry["end_line"] - entry["start_line"] + 1
        links = "; ".join(rf"\PaperLink{{{q}}}" for q in entry.get("quotes", []))
        out += [
            rf"\Needspace{{{min(span + 8, 30)}\baselineskip}}",
            f"% ENTRY {entry['id']}",
            rf"\subsection{{{entry['id']}: {entry['title']}}}",
            rf"\label{{entry:{entry['id']}}}",
            rf"\noindent\textbf{{Declaration:}} {{\small\path{{{entry['declaration']}}}}}\par",
            rf"\paragraph{{(a) Exact Lean code.}} \LeanSource{{{entry['start_line']}}}"
            rf"{{{entry['end_line']}}}",
            f"% BEGIN-LEAN {entry['id']}",
            rf"\begin{{LeanCode}}[firstnumber={entry['start_line']}]",
            code.rstrip("\n"),
            r"\end{LeanCode}",
            f"% END-LEAN {entry['id']}",
            rf"\paragraph{{(b) Human reading.}} {entry['reading']}",
            rf"\paragraph{{(c) Verbatim paper text.}} {entry['paper_note']}"
            + (f" See {links}." if links else ""),
            f"% END-ENTRY {entry['id']}", "",
        ]
        manifest_entries.append({
            "id": entry["id"], "declaration": entry["declaration"], "kind": entry["kind"],
            "start_line": entry["start_line"], "end_line": entry["end_line"],
            "sha256": sha(code.encode("utf-8")), "paper_quotes": entry.get("quotes", []),
            "relation": entry["relation"], "holes": entry["holes"]})

    out.append(r"\clearpage\section{Quotation register: verbatim passages of the paper}")
    manifest_quotes = []
    for number, quote in enumerate(spec["quotes"], 1):
        text = excerpt(paper, quote["start_line"], quote["end_line"])
        value = labels.get(quote["label"], "") if quote.get("label") else ""
        if quote.get("label") and not value:
            raise Failure(f"passage {quote['id']} names the label {quote['label']}, which the "
                          "paper's auxiliary file doesn't have")
        back = "; ".join(rf"\hyperref[entry:{e['id']}]{{{e['id']} (lines {e['start_line']}--"
                         rf"{e['end_line']})}}" for e in entries if quote["id"] in e.get("quotes", []))
        if not back:
            raise Failure(f"no entry links to the passage {quote['id']}")
        out += [
            r"\Needspace{12\baselineskip}",
            rf"\subsection{{P{number}: {quote['title']}" + (f" [{value}]" if value else "") + "}",
            rf"\label{{paper:{quote['id']}}}",
            rf"\PaperSource{{{quote['start_line']}}}{{{quote['end_line']}}}",
            rf"\par\noindent\textbf{{Lean correspondence:}} {back}.",
        ]
        if quote.get("note"):
            out.append(rf"\par\noindent\textbf{{Note:}} {quote['note']}")
        out += [r"\begin{PaperQuotation}", f"% BEGIN-PAPER {quote['id']}", text.rstrip("\n"),
                f"% END-PAPER {quote['id']}", r"\end{PaperQuotation}", ""]
        manifest_quotes.append({
            "id": quote["id"], "start_line": quote["start_line"], "end_line": quote["end_line"],
            "sha256": sha(text.encode("utf-8")), "label": quote.get("label", ""),
            "number": value})

    total = len(challenge) - 1 if challenge[-1] == "" else len(challenge)
    holes = sum(e["holes"] for e in manifest_entries)
    out += [
        r"\clearpage\section{Complete standalone Lean challenge}",
        r"\label{appendix:full-challenge}",
        "This is the complete frozen challenge, including its imports, options, namespaces, "
        "comments, definitions and theorem statements. The source is reproduced verbatim; the "
        rf"{holes} \texttt{{sorry}} terms are the intentional challenge proof holes. Line numbers "
        "are those of the original file.", "",
        rf"\noindent\textbf{{Source:}} \LeanSource{{1}}{{{total}}}", "",
        "% BEGIN-CHALLENGE full-challenge", r"\begin{LeanCode}[firstnumber=1]",
        excerpt(challenge, 1, total).rstrip("\n"), r"\end{LeanCode}",
        "% END-CHALLENGE full-challenge", "", r"\end{document}", "",
    ]
    (folder / "deformalization.tex").write_text("\n".join(out), encoding="utf-8")
    manifest = {
        "schema_version": SCHEMA, "document": "deformalization.tex",
        "sources": {key: {"snapshot": f"sources/{names[key]}", "live": spec["sources"][key],
                          "sha256": sha(frozen[key])} for key in frozen},
        "entries": manifest_entries, "quotes": manifest_quotes,
        "theorem_names": [e["declaration"] for e in manifest_entries
                          if e["kind"] in ("theorem", "lemma")],
        "full_challenge": {"start_line": 1, "end_line": total,
                           "sha256": sha(excerpt(challenge, 1, total).encode("utf-8"))},
    }
    (folder / "manifest.json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False) + "\n",
                                          encoding="utf-8")
    print(f"Wrote deformalization.tex: {len(entries)} declarations, {len(spec['quotes'])} passages, "
          f"a {total}-line challenge with {holes} proof holes.")


# --------------------------------------------------------------------------------------------
# Validating


def block(document: str, begin: str, end: str, wrapped: bool) -> str | None:
    """The text between two marker lines; inside a `LeanCode` environment if `wrapped`."""
    start = document.find(begin + "\n")
    stop = document.find("\n" + end + "\n")
    if start < 0 or stop < 0 or stop < start:
        return None
    body = document[start + len(begin) + 1:stop] + "\n"
    if wrapped:
        lines = body.split("\n")
        if (not re.fullmatch(r"\\begin\{LeanCode\}\[firstnumber=\d+\]", lines[0])
                or lines[-2] != r"\end{LeanCode}"):
            return None
        body = "\n".join(lines[1:-2]) + "\n"
    return body


def validate(folder: Path, snapshot_only: bool) -> list[str]:
    """Every discrepancy found. An empty list is a pass."""
    problems: list[str] = []
    manifest = json.loads((folder / "manifest.json").read_text(encoding="utf-8"))
    if manifest.get("schema_version") != SCHEMA:
        return [f"manifest.json has schema version {manifest.get('schema_version')}, not {SCHEMA}"]
    document = (folder / manifest["document"]).read_text(encoding="utf-8")
    frozen = {}
    for key, source in manifest["sources"].items():
        path = folder / source["snapshot"]
        if not path.exists():
            problems.append(f"the frozen {key} source {source['snapshot']} is missing")
            continue
        frozen[key] = path.read_bytes()
        if sha(frozen[key]) != source["sha256"]:
            problems.append(f"the frozen {key} source doesn't have the hash in the manifest")
        if source["sha256"] not in document:
            problems.append(f"the document doesn't print the fingerprint of the {key} source")
        if not snapshot_only:
            live = (folder / source["live"])
            if not live.exists():
                problems.append(f"the live {key} source {source['live']} is missing "
                                "(use --snapshot-only for a portable copy)")
            elif live.read_bytes() != frozen[key]:
                problems.append(f"the live {key} source has changed since it was frozen")
    if set(frozen) != {"challenge", "paper", "paper_labels"}:
        return problems
    challenge = frozen["challenge"].decode("utf-8").split("\n")
    paper = frozen["paper"].decode("utf-8").split("\n")
    labels = labels_from_aux(frozen["paper_labels"].decode("utf-8", errors="replace"))

    scanned = scan(challenge)
    by_range = {(d["start_line"], d["end_line"]): d for d in scanned}
    seen_ranges, linked = set(), set()
    quote_ids = {q["id"] for q in manifest["quotes"]}
    for entry in manifest["entries"]:
        name, span = entry["id"], (entry["start_line"], entry["end_line"])
        truth = excerpt(challenge, *span)
        if sha(truth.encode("utf-8")) != entry["sha256"]:
            problems.append(f"{name}: the manifest's hash isn't that of lines {span[0]}-{span[1]}")
        printed = block(document, f"% BEGIN-LEAN {name}", f"% END-LEAN {name}", True)
        if printed != truth:
            problems.append(f"{name}: the Lean code printed isn't lines {span[0]}-{span[1]} of the "
                            "challenge, byte for byte")
        if f"\\LeanSource{{{span[0]}}}{{{span[1]}}}" not in document:
            problems.append(f"{name}: the document doesn't show the line range {span[0]}-{span[1]}")
        if f"\\begin{{LeanCode}}[firstnumber={span[0]}]" not in document:
            problems.append(f"{name}: the listing isn't numbered from line {span[0]}")
        declared = by_range.get(span)
        if declared is None:
            problems.append(f"{name}: lines {span[0]}-{span[1]} aren't one whole declaration")
        elif (key_of(declared) != entry["declaration"] or declared["kind"] != entry["kind"]):
            problems.append(f"{name}: the manifest says {entry['kind']} {entry['declaration']}, "
                            f"and the challenge has {declared['kind']} {key_of(declared)}")
        seen_ranges.add(span)
        for quote in entry["paper_quotes"]:
            linked.add(quote)
            if quote not in quote_ids:
                problems.append(f"{name}: links to a passage {quote} that the manifest lacks")
            if f"\\PaperLink{{{quote}}}" not in document:
                problems.append(f"{name}: the document doesn't link to the passage {quote}")
        if f"\\label{{entry:{name}}}" not in document:
            problems.append(f"{name}: the document has no entry of that number")
    for span, declared in by_range.items():
        if span not in seen_ranges:
            problems.append(f"the declaration {declared['declaration'] or declared['kind']} at "
                            f"lines {span[0]}-{span[1]} has no entry")
    if len(re.findall(r"^% ENTRY ", document, re.M)) != len(manifest["entries"]):
        problems.append("the document and the manifest have different numbers of entries")

    for quote in manifest["quotes"]:
        name, span = quote["id"], (quote["start_line"], quote["end_line"])
        truth = excerpt(paper, *span)
        if sha(truth.encode("utf-8")) != quote["sha256"]:
            problems.append(f"passage {name}: the manifest's hash isn't that of lines "
                            f"{span[0]}-{span[1]} of the paper")
        if block(document, f"% BEGIN-PAPER {name}", f"% END-PAPER {name}", False) != truth:
            problems.append(f"passage {name}: the text printed isn't lines {span[0]}-{span[1]} of "
                            "the paper, byte for byte")
        if f"\\PaperSource{{{span[0]}}}{{{span[1]}}}" not in document:
            problems.append(f"passage {name}: the document doesn't show its line range")
        if name not in linked:
            problems.append(f"passage {name}: no entry links to it")
        if quote["label"] and labels.get(quote["label"]) != quote["number"]:
            problems.append(f"passage {name}: its number {quote['number']} isn't the paper's for "
                            f"the label {quote['label']}")
    if len(re.findall(r"^% BEGIN-PAPER ", document, re.M)) != len(manifest["quotes"]):
        problems.append("the document and the manifest have different numbers of passages")
    for label, value in re.findall(r"^\\PaperLabelValue\{((?:[^{}]|\{[^{}]*\})*)\}\{(.*)\}$", document, re.M):
        if labels.get(label) != value:
            problems.append(f"the document gives the label {label} the number {value}, and the "
                            f"paper's auxiliary file gives {labels.get(label)}")

    full = manifest["full_challenge"]
    total = len(challenge) - 1 if challenge[-1] == "" else len(challenge)
    truth = excerpt(challenge, 1, total)
    if (full["start_line"], full["end_line"]) != (1, total):
        problems.append("the manifest's range for the whole challenge isn't the whole file")
    if sha(truth.encode("utf-8")) != full["sha256"]:
        problems.append("the manifest's hash for the whole challenge is wrong")
    if block(document, "% BEGIN-CHALLENGE full-challenge", "% END-CHALLENGE full-challenge",
             True) != truth:
        problems.append("the complete listing isn't the challenge, byte for byte")

    theorems = [d for d in scanned if d["kind"] in ("theorem", "lemma")]
    if [d["declaration"] for d in theorems] != manifest["theorem_names"]:
        problems.append("the manifest's theorem names aren't the challenge's theorems, in order")
    holes = len(re.findall(r"\bsorry\b", "\n".join(
        line for line in challenge if not line.lstrip().startswith("--"))))
    if holes != len(theorems) or any(d["holes"] != 1 for d in theorems):
        problems.append(f"the challenge has {holes} `sorry` terms for {len(theorems)} theorems: "
                        "each theorem should have exactly one, and nothing else any")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("scan", "build", "validate"):
        command = commands.add_parser(name)
        command.add_argument("folder", type=Path)
        if name == "validate":
            command.add_argument("--snapshot-only", action="store_true",
                                 help="don't compare the frozen sources with the live ones")
            command.add_argument("--report", type=Path, help="write the result as JSON")
    args = parser.parse_args()
    folder = args.folder.resolve()
    try:
        if args.command == "scan":
            spec = json.loads((folder / "paper_map.json").read_text(encoding="utf-8"))
            for found in scan(read_lines((folder / spec["sources"]["challenge"]).resolve())):
                print(f"{found['start_line']:4d}-{found['end_line']:<4d} {found['kind']:10s} "
                      f"{found['declaration']}" + ("  (proof hole)" if found["holes"] else ""))
            return 0
        if args.command == "build":
            build(folder)
            return 0
        problems = validate(folder, args.snapshot_only)
    except Failure as failure:
        print(failure, file=sys.stderr)
        return 1
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps({"passed": not problems, "problems": problems,
                                           "snapshot_only": args.snapshot_only}, indent=1) + "\n")
    for problem in problems:
        print("FAIL:", problem)
    print("Validation passed." if not problems else f"{len(problems)} problems.")
    if not problems and args.snapshot_only:
        print("The live sources were not compared (--snapshot-only).")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
