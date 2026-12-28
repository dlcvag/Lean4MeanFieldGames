"""Check that the book, the vault, the challenges and the Lean code agree, and record it.

Requirements depend on the kind of item and its stage (section 4 of plan.md), so a correct statement
that's waiting for its proof passes. Everything here is computed from the compiled Lean, the notes,
and the task and review files. `docs/ledger.csv` is the record, and is never edited by hand.
"""
from __future__ import annotations

import csv
import io
import json
import re
import tomllib
from datetime import datetime, timedelta, timezone
from pathlib import Path

import book
import project
import references
from project import Note

LEDGER_COLUMNS = [
    "id", "type", "title", "part", "chapter", "origin", "lean_declaration", "lean_module",
    "challenge", "note", "book_fragment", "formal_evidence", "check_result", "review", "work",
    "label", "in_book_of_results", "in_status_edition", "problems",
]
LEASE = timedelta(hours=24)
# The exported data of a project constant whose type is `Prop` itself: a proposition with no
# arguments. The exporter writes `def <universes> <type> := <value>`, or `<universes> <type>`.
PROP_CONSTANT = re.compile(r"(?:def |opaque )?\[[^\]]*\] Lean\.Expr\.sort \(Lean\.Level\.zero\)(?: :=|$)")


def active_claim(task: dict, now: datetime) -> bool:
    if task.get("status") != "claimed" or not task.get("claimed_at"):
        return False
    claimed = datetime.fromisoformat(task["claimed_at"])
    if claimed.tzinfo is None:  # A bare date or a time with no offset: read it as UTC.
        claimed = claimed.replace(tzinfo=timezone.utc)
    return now - claimed < LEASE


def restates_mathlib(note: Note) -> str:
    """The Mathlib theorem a note validly claims to restate, or an empty string."""
    claim = note.front.get("restates_mathlib", "")
    is_foundation = note.type == "theorem" and note.library in project.FOUNDATIONS
    return claim if isinstance(claim, str) and is_foundation else ""


def module_chapter(parts: list[str]) -> str:
    """The chapter in a module's path, starting from its library. A paper's slug is its chapter,
    and `Spec/` sits below it, while elsewhere `Spec/` sits above the chapter."""
    if parts[0] != "Papers" and len(parts) > 2 and parts[1] in ("Spec", "Interface"):
        return parts[2]
    return parts[1]


# Where a declaration that isn't the project's comes from, by its module's root.
UPSTREAM = {"Mathlib": "Mathlib", "TauCeti": "TauCeti"}


def is_upstream(origin: str) -> bool:
    return origin not in ("", "local")


# The front chapter whose one note covers the everyday upstream notation.
NOTATION_CHAPTER = "Notation"


def listed_authors(value) -> list[str]:
    """A note's `authored_by`, as a list. A string is one author, and an empty one is none."""
    if isinstance(value, str):
        value = [value]
    return [a for a in value or [] if a]


def families_of(authors) -> set[str]:
    """The model families of these authors. An author the project doesn't know has none."""
    return {project.SYSTEM_FAMILY[a] for a in listed_authors(authors) if a in project.SYSTEM_FAMILY}


def author_families(note: Note) -> set[str]:
    """The model families of a note's authors. An author the project doesn't know has none."""
    return families_of(note.front.get("authored_by", []))


def panel_of(authors) -> set[str]:
    """The families whose passing audits make up the panel for a note by these authors: every
    family the project knows, except the authors' own. When the authors span every family, the
    panel is every family (decided by the owner on 15 December 2026). Empty when no author is
    known, and then only a person's approval can stand in (plan.md, section 7, "The panel")."""
    own = families_of(authors)
    everyone = set(project.SYSTEM_FAMILY.values())
    if not own:
        return set()
    return everyone if own >= everyone else everyone - own


def panel_families(note: Note) -> set[str]:
    """`panel_of` this note's authors."""
    return panel_of(note.front.get("authored_by", []))


def audit_refusal(authors, system: str) -> str | None:
    """Why `system` may not audit a note by these authors, or None if it may. This is the one
    place the rule is stated, for `audit`, the branch check, `audit-next`, `dispatch-audit`, the
    choice of an auditor and the queue. A system may audit a note no author of its family wrote,
    and any note whose authors span every family, whose panel is then every family."""
    family = project.SYSTEM_FAMILY.get(system)
    if not family:
        return f"unknown system {system}"
    listed = listed_authors(authors)
    if not listed:
        return "the note lists no authors, so independence can't be established"
    own = families_of(listed)
    if family in own and not own >= set(project.SYSTEM_FAMILY.values()):
        return f"{system} is the same model family as an author, {listed}"
    return None


def may_audit(authors, system: str) -> bool:
    """Whether `system` may audit a note by these authors (`audit_refusal`)."""
    return audit_refusal(authors, system) is None


def required_reviews(note: Note, origin: str) -> set[str]:
    """What a note needs to count as approved. `agent` is one cross-family audit, and `panel` is a
    passing audit of the same version from every model family but the authors' own.

    Decided by the owner on 21 November 2026: the panel replaces the owner's approval for every
    note, definitions in `Spec/` and the notation chapter included. A person's approval is still
    recorded, and stands in for the panel, but nothing waits for it.

    Notes on upstream results and restatements of them need one audit, as before. That means a
    note on a definition or theorem of Mathlib or TauCeti, or a foundation theorem that names the
    Mathlib theorem it restates. The claim is in the fingerprint, the auditor checks it, and the
    coherence check confirms that the proof uses that theorem (plan.md, section 14, "Upstream
    results in the vault and book").
    """
    if note.chapter != NOTATION_CHAPTER and (is_upstream(origin) or restates_mathlib(note)):
        return {"agent"}
    return {"panel"}


def review_state(note: Note, origin: str, current: str | None, reviews: list[dict]) -> str:
    if current is None:
        return "pending"
    needed = required_reviews(note, origin)
    valid = valid_kinds(current, reviews, note)
    # A note that needs one audit has no panel, so `valid_kinds` doesn't weigh objections for it.
    # An objection that stands blocks it all the same, as it blocks a panel: before 15 December
    # 2026 one family's pass approved such a note though another family's objection stood. A
    # person's approval holds whatever is recorded, as for a panel.
    blocked = (needed == {"agent"} and "human" not in valid
               and bool(standing_objections(current, reviews)))
    if needed <= valid and not blocked:
        return "approved"
    # Stale: someone reviewed an earlier version and hasn't reviewed this one, so the statement
    # changed after their review. Otherwise it is simply pending.
    def who(r: dict) -> str:
        return "human" if r["kind"] == "human" else r.get("family") or r.get("system") or "agent"

    seen = [r for r in reviews if r["kind"] in ("agent", "human")]
    before = {who(r) for r in seen if r["fingerprint"] != current}
    now = {who(r) for r in seen if r["fingerprint"] == current}
    return "stale" if before - now else "pending"


def blocks_proof(note: Note, origin: str) -> set[str]:
    """Which reviews must be current before a proof can start. Section 7 of plan.md.

    Proofs of foundation theorems wait only for the first audit, so that the work queue keeps
    moving. The rest of the panel then admits them to the book.
    """
    if note.type == "theorem" and note.library in project.FOUNDATIONS:
        return {"agent"}
    return required_reviews(note, origin)


def audit_families(current: str | None, reviews: list[dict]) -> set[str]:
    """The model families with a passing audit of this version that still stands."""
    families: set[str] = set()
    for r in reviews:
        if r["fingerprint"] != current:
            continue
        if r["kind"] == "reaudit":
            families.clear()
        elif r["kind"] == "agent" and r.get("family"):
            families.add(r["family"])
    return families


def standing_objections(current: str | None, reviews: list[dict]) -> set[str]:
    """The model families with an objection to this version that still stands. An objection is a
    family's failing audit. It stands until the same family passes this version later, and a
    person's request for a re-audit clears it with the rest. An objection to another version has
    no effect. A person's approval doesn't remove it from this list, so that it stays visible, but
    it doesn't undo that approval either (`valid_kinds`). Entries are in the order recorded."""
    families: set[str] = set()
    for r in reviews:
        if r["fingerprint"] != current:
            continue
        if r["kind"] == "reaudit":
            families.clear()
        elif r["kind"] == "agent" and r.get("family"):
            families.discard(r["family"])
        elif r["kind"] == "objection" and r.get("family"):
            families.add(r["family"])
    return families


def valid_kinds(current: str | None, reviews: list[dict], note: Note | None = None) -> set[str]:
    """The reviews that count for this version. A person's request for a re-audit withdraws every
    audit and approval of the same version recorded before it. With `note`, `panel` is among them
    when a person has approved this version, or when every family of its panel has passed it and
    no family has an objection that stands (`standing_objections`). A person's approval holds
    whenever an objection was recorded: an agent can't undo it, and only that person's request for
    a re-audit withdraws it. An objection counts for nothing toward a review, and doesn't remove
    another family's pass."""
    kinds: set[str] = set()
    for r in reviews:
        if r["fingerprint"] != current:
            continue
        if r["kind"] == "reaudit":
            kinds.clear()
        elif r["kind"] in ("agent", "human"):
            kinds.add(r["kind"])
    if note is not None:
        panel = panel_families(note)
        whole = panel and panel <= audit_families(current, reviews)
        if "human" in kinds or (whole and not standing_objections(current, reviews)):
            kinds.add("panel")
    return kinds


def reaudit_requests(current: str | None, reviews: list[dict]) -> list[dict]:
    """A person's re-audit requests for this version that no audit has answered yet."""
    pending: list[dict] = []
    for r in reviews:
        if r["fingerprint"] != current:
            continue
        if r["kind"] == "reaudit":
            pending.append(r)
        elif r["kind"] in ("agent", "objection"):
            pending = []
    return pending


def statement_deps(note: Note, decls: dict[str, dict], by_decl: dict[str, str]) -> set[str]:
    out = set()
    for name in note.lean:
        for dep in decls.get(name, {}).get("statement_deps", []):
            if dep in by_decl and by_decl[dep] != note.id:
                out.add(by_decl[dep])
    return out


GENERATED_LAST = re.compile(r"match_\d+|noConfusion|noConfusionType|ctorIdx|sizeOf_spec|inj|injEq")


def generated_companion(name: str, by_decl) -> bool:
    """Whether Lean generated this declaration for one that has a note: a matcher of a pattern in
    its statement, or a structure's `noConfusion`, `ctorIdx`, `sizeOf_spec`, `inj` and `injEq`. It
    carries no meaning of its own, so it needs no note. Notation, a `«term…»` syntax declaration,
    is shorthand and needs none either."""
    parent, _, last = name.rpartition(".")
    if last.startswith(("«term", "term_")):
        return True
    return bool(parent) and parent in by_decl and bool(GENERATED_LAST.fullmatch(last))


def closure_notes(note: Note, decls: dict[str, dict], by_decl: dict[str, str]) -> set[str]:
    """Notes for every project declaration a statement reaches, needed to read it."""
    out = set()
    for name in note.lean:
        for item in decls.get(name, {}).get("local_closure", []):
            if item["name"] in by_decl and by_decl[item["name"]] != note.id:
                out.add(by_decl[item["name"]])
    return out


def build(root: Path, production: dict, challenges: dict, checks: dict, now: datetime | None = None
          ) -> tuple[dict[str, dict], list[str], dict, dict]:
    """Returns one record per note, project-wide problems, the notes and statement dependencies."""
    now = now or datetime.now(timezone.utc)
    notes = project.load_notes(root)
    tasks = project.load_tasks(root)
    configs = project.load_challenges(root)
    pin = project.pins(root)
    keys = project.bibliography_keys(root)
    structure = tomllib.loads((root / "book" / "structure.toml").read_text(encoding="utf-8"))
    chapters = {
        p["library"]: {c["folder"] for c in p.get("chapter", [])} for p in structure["part"]
    }
    prod = production["requested"]
    chal = challenges["requested"]
    by_decl = {name: n.id for n in notes.values() for name in n.lean}
    titles = {n.id: n.title for n in notes.values()}
    targets = {t: m for m, c in configs.items() for t in c["theorem_names"]}

    records: dict[str, dict] = {}
    deps: dict[str, set[str]] = {}
    for note in notes.values():
        problems: list[str] = []
        decl_name = note.lean[0] if note.lean else ""
        decl = prod.get(decl_name) or chal.get(decl_name)
        module = decl["module"] if decl else ""
        is_local = module.split(".")[0] in project.LIBRARIES + ("Challenges",)
        origin = "" if not decl else ("local" if is_local else module.split(".")[0])
        task = tasks.get(note.front.get("task", ""))
        challenge = note.front.get("challenge", "")
        config = configs.get(challenge)

        # Note against its own parts.
        for problem in book.check_statement(note.statement):
            problems.append(f"Statement {problem}")
        if note.type not in ("definition", "theorem"):
            problems.append(f"unknown type {note.type!r}")
        if note.library != "Papers" and note.chapter not in chapters[note.library]:
            problems.append(f"chapter {note.chapter} isn't in book/structure.toml")
        for key in note.front.get("sources", []):
            if key not in keys:
                problems.append(f"source {key} isn't in the bibliography")
        problems += references.problems(note, keys)
        for link in note.links:
            if link not in notes:
                problems.append(f"link to missing note {link}")
        if note.lean and not decl:
            problems.append(f"declaration {decl_name} doesn't exist")

        # Statement dependencies must be linked, so the graph can't omit them.
        deps[note.id] = statement_deps(note, {**chal, **prod}, by_decl)
        for dep in sorted(deps[note.id] - set(note.links)):
            problems.append(f"statement depends on {dep}, but doesn't link to it")

        # Requirements by kind and stage.
        evidence = "no statement"
        check_result = ""
        if note.type == "definition":
            if decl:
                evidence = "defined" if origin == "local" else f"in {UPSTREAM.get(origin, origin)}"
                if decl["kind"] == "theorem":
                    problems.append("a definition's note names a theorem")
                if origin == "local" and not ({"Spec", "Interface"} & set(module.split("."))):
                    problems.append(f"{decl_name} isn't in a Spec or Interface module")
        elif is_upstream(origin):
            evidence = "proof checked"
            if decl["kind"] != "theorem":
                problems.append("a theorem's note names a non-theorem")
        elif challenge or task:
            if not config:
                if challenge:
                    problems.append(f"challenge {challenge} has no configuration")
            else:
                evidence = "stated"
                for name in note.lean:
                    if targets.get(name) != challenge:
                        problems.append(f"{name} isn't a target of {challenge}")
                    if name not in chal:
                        problems.append(f"{name} isn't declared in the challenge")
                result = checks.get(challenge, {})
                check_result = result.get("result", "")
                if project.module_path(root, config["solution_module"]).exists():
                    # A solution may prove some of a challenge's targets before the others. The
                    # checker compares each target on its own, so one that passed is checked even
                    # though the challenge as a whole fails. One it found no theorem for, and
                    # that no production module declares, is still to be proved: it stays
                    # stated, with its task. Any other failure is a problem.
                    passed, unproved = result.get("passed", []), result.get("unproved", [])
                    if check_result == "pass" or (note.lean and all(n in passed for n in note.lean)):
                        evidence, check_result = "proof checked", "pass"
                    elif (passed and note.lean
                          and all(n in unproved and n not in prod for n in note.lean)):
                        check_result = ""
                    else:
                        problems.append(f"solution exists, but the check fails: {result.get('detail', 'not run')}")
            # A task is the queue entry for a proof still to be written. A statement written for
            # a proof that already checks, under the proof-first exception, has no work to queue.
            if not task and evidence != "proof checked":
                problems.append("a stated target has no task")

        # An upstream note names its package, which the book prints in its title.
        if is_upstream(origin) and note.front.get("upstream") != UPSTREAM.get(origin, origin):
            problems.append(f"an upstream note needs `upstream: {UPSTREAM.get(origin, origin)}`")
        elif not is_upstream(origin) and note.front.get("upstream"):
            problems.append("`upstream` is only for a note on a declaration outside the project")

        # The claim that waives your review must hold.
        claim = note.front.get("restates_mathlib")
        if claim:
            upstream = prod.get(claim) if isinstance(claim, str) else None
            if not restates_mathlib(note):
                problems.append("restates_mathlib must name a theorem, on a foundation theorem's note")
            elif not upstream or upstream["module"].split(".")[0] in project.LIBRARIES + ("Challenges",):
                problems.append(f"restates_mathlib names {claim}, which isn't in Mathlib")
            elif upstream["kind"] != "theorem":
                problems.append(f"restates_mathlib names {claim}, which isn't a theorem")
            elif decl_name in prod and origin == "local" and claim not in prod[decl_name].get("proof_uses", []):
                problems.append(f"the proof doesn't directly use {claim}, which it claims to restate")

        # Paths agree at every level.
        if decl and origin == "local":
            expected_part = module.split(".")
            if expected_part[0] == "Challenges":
                expected_part = expected_part[1:]
            if expected_part[0] != note.library:
                problems.append(f"note is in {note.library}, but {module} isn't")
            elif module_chapter(expected_part) != note.chapter:
                problems.append(f"note is in chapter {note.chapter}, but {module} isn't")
        if challenge and config:
            parts = challenge.split(".")
            if parts[1] != note.library or parts[2] != note.chapter:
                problems.append(f"challenge {challenge} isn't in this note's part and chapter")
            if config["solution_module"].split(".")[1:] != parts[2:]:
                if config["solution_module"].split(".")[1] != parts[2]:
                    problems.append("challenge and solution aren't in the same chapter")

        # Tasks point back.
        if task:
            if task.get("note") != note.id:
                problems.append(f"task {task['id']} points to note {task.get('note')}")
            if challenge and task.get("challenge") != challenge:
                problems.append(f"task {task['id']} names a different challenge")
        elif note.front.get("task"):
            problems.append(f"task {note.front['task']} doesn't exist")

        # Status facts.
        declarations = [{**chal, **prod}[n] for n in note.lean if n in {**chal, **prod}]
        current = (project.fingerprint(note, declarations, pin, project.paper_source(root, note))
                   if declarations else None)
        reviews = project.load_reviews(root, note.id)
        review = review_state(note, origin, current, reviews)
        work = ""
        if task:
            work = task["status"]
            if work == "claimed" and not active_claim(task, now):
                work = "lease lapsed"

        refutation = project.load_refutation(root, note.id)
        refuted = False
        if refutation:
            result = checks.get(f"refutation:{note.id}", {})
            if refutation.get("fingerprint") != current:
                problems.append("the refutation is for an earlier version of this statement")
            elif refutation["kind"] == "lean" and result.get("result") != "pass":
                problems.append(f"the refutation doesn't check: {result.get('detail', 'not run')}")
            elif refutation["kind"] not in ("lean", "human"):
                problems.append(f"unknown kind of refutation: {refutation['kind']}")
            else:
                refuted = True
            if refuted and evidence == "proof checked":
                problems.append("HARD ERROR: this result has both a checked proof and a refutation")
            if refuted:
                evidence = ("refutation checked" if refutation["kind"] == "lean"
                            else "counterexample approved")

        label = detail = ""
        if refuted:
            label = "False"
            detail = ("checked by Lean" if refutation["kind"] == "lean"
                      else "counterexample, not checked by Lean")
        elif note.type == "theorem":
            if evidence == "proof checked":
                label = "Imported" if is_upstream(origin) else "Proved"
                if review != "approved":
                    detail = "wording under review"
            elif task and work == "claimed":
                label = "In progress"
            elif task:
                label = "Queued"
        records[note.id] = {
            "id": note.id, "type": note.type, "title": note.title, "part": note.library,
            "chapter": note.chapter, "origin": origin, "lean_declaration": decl_name,
            "lean_module": module, "challenge": challenge,
            "note": str(note.path.relative_to(root)),
            "book_fragment": f"book/{note.library}/{note.chapter}/{note.id}.tex",
            "formal_evidence": evidence, "check_result": check_result, "review": review,
            "work": work, "label": label, "label_detail": detail, "fingerprint": current,
            "refutation": refutation if refuted else None,
            "valid_reviews": sorted(valid_kinds(current, reviews, note)),
            "audit_families": sorted(audit_families(current, reviews)),
            "objecting_families": sorted(standing_objections(current, reviews)),
            "problems": problems,
        }

    # Admission to the book, from section 3 of plan.md.
    admitted: set[str] = set()
    needs: dict[str, set[str]] = {}
    for note in notes.values():
        record = records[note.id]
        needs[note.id] = closure_notes(note, {**chal, **prod}, by_decl)
        false_deps = sorted(d for d in needs[note.id] | set(note.links)
                            if d in records and records[d]["label"] == "False")
        record["depends_on_false"] = false_deps
        if false_deps and record["label"] != "False":
            extra = f"depends on a false result: {', '.join(false_deps)}"
            record["label_detail"] = f"{record['label_detail']}; {extra}".lstrip("; ")
        if note.type == "theorem" and record["label"] in ("Proved", "Imported") and not record["label_detail"]:
            if all(records[d]["review"] == "approved" for d in needs[note.id]):
                admitted.add(note.id)
    for note in notes.values():
        record = records[note.id]
        used = any(note.id in needs[a] for a in admitted)
        record["in_book"] = note.id in admitted or (note.type == "definition" and used)
        record["in_status_edition"] = note.type == "definition" or bool(record["label"])

    # Whole-project checks, in the other direction.
    global_problems: list[str] = []
    for item in production["project"]:
        if (".Spec." in f".{item['module']}." and item["name"] not in by_decl
                and not generated_companion(item["name"], by_decl)):
            global_problems.append(f"{item['name']} is in Spec, and has no note")
    # A local definition, structure or instance fixes what a statement means, so it's reviewed too.
    all_decls = {**chal, **prod}
    for note in notes.values():
        for name in note.lean:
            for item in all_decls.get(name, {}).get("local_closure", []):
                is_definition = item.get("kind", "def") != "theorem" and not item.get("internal")
                if (is_definition and item["name"] not in by_decl
                        and not generated_companion(item["name"], by_decl)):
                    records[note.id]["problems"].append(
                        f"its statement depends on {item['name']}, which has no note")
    for name, module in targets.items():
        if name not in by_decl:
            global_problems.append(f"target {name} of {module} has no note")
    # A paper's challenge states its own definitions, since a registry reads it alone. Each must
    # also be in the paper's library, as its `Spec/` copy: the challenge checker compares the two.
    library_names = {item["name"] for item in production["project"]}
    for item in challenges["project"]:
        if item["module"].startswith("Challenges") and item["name"] not in targets:
            if project.package_of(item["module"]) and item["name"] in library_names:
                continue
            global_problems.append(f"{item['name']} is in {item['module']}, and isn't a target")
    for task in tasks.values():
        if task.get("note") and task["note"] not in notes:
            global_problems.append(f"task {task['id']} points to missing note {task['note']}")
    for library in project.LIBRARIES:
        for path in sorted((root / "book" / library).rglob("*.tex")):
            if path.stem not in notes:
                global_problems.append(f"{path.relative_to(root)} has no note")
            else:
                expected = book.fragment(notes[path.stem], titles)
                if path.read_text(encoding="utf-8") != expected:
                    global_problems.append(f"{path.relative_to(root)} doesn't match its note")
    manifest = root / "book" / "_build" / "manifest.json"
    if manifest.exists():
        printed = json.loads(manifest.read_text(encoding="utf-8"))
        for edition, field in (("book", "in_book"), ("status", "in_status_edition")):
            expected = {n for n, r in records.items() if r[field]}
            if set(printed.get(edition, [])) != expected:
                global_problems.append(f"the built {edition} edition is out of date: run `mfg.py book --all`")
    for note in notes.values():
        records[note.id]["needs"] = sorted(needs[note.id])
    return records, global_problems, notes, deps


def human_queue(records: dict[str, dict], notes: dict[str, Note]) -> tuple[list[str], list[str]]:
    """What a person hasn't approved yet: audited at least once, and still waiting for any audit.

    Since 21 November 2026 nothing waits for a person, so this is a reading list, not a gate.
    Notes that need one audit only, on upstream results, aren't in it. Definitions come first in
    each chapter, since theorems depend on them.
    """
    ready, waiting = [], []
    for note_id, record in records.items():
        note = notes[note_id]
        needed = required_reviews(note, record["origin"])
        if not record["fingerprint"] or record["label"] == "False":
            continue
        if "panel" not in needed or "human" in record["valid_reviews"]:
            continue
        (ready if "agent" in record["valid_reviews"] else waiting).append(note_id)
    key = lambda n: (notes[n].library, notes[n].chapter, notes[n].type != "definition", n)
    return sorted(ready, key=key), sorted(waiting, key=key)


def is_prop_constant(item: dict) -> bool:
    """Whether a declaration in a closure is a `Prop` with no arguments. The exporter says so in
    `prop`. An export in the older text form has no such field, and there the text is matched."""
    if "prop" in item:
        return bool(item["prop"])
    return bool(PROP_CONSTANT.match(item.get("data", "")))


def disguised_theorems(notes: dict[str, Note], decls: dict[str, dict]) -> list[str]:
    """Statements whose closure has a `Prop` with no arguments. Assuming one, or concluding one, is
    assuming or proving a fixed claim that nobody has proved, so it warns, and the auditor must
    address it. It can be legitimate, as a named hypothesis, so it isn't a failure."""
    out = []
    for note in sorted(notes.values(), key=lambda n: n.id):
        for name in note.lean:
            for item in decls.get(name, {}).get("local_closure", []):
                if item.get("kind") != "theorem" and is_prop_constant(item):
                    out.append(f"{note.id}: {name} depends on {item['name']}, a Prop with no arguments, "
                               f"which is a fixed claim: an unproved theorem in disguise unless the "
                               f"audit says why not")
    return out


def missing_upstream_notes(notes: dict[str, Note], decls: dict[str, dict]) -> list[str]:
    """Upstream definitions and theorems in our statements that have no note. This warns for now,
    and fails once the backlog is written (plan.md, section 14, "Upstream results in the vault
    and book")."""
    noted = {name for n in notes.values() for name in n.lean}
    users: dict[str, set[str]] = {}
    for note in notes.values():
        if note.front.get("upstream"):
            continue  # Only our own statements: an upstream note's definition would cascade.
        for name in note.lean:
            for item in decls.get(name, {}).get("upstream", []):
                if item["name"] not in noted:
                    users.setdefault(item["name"], set()).add(note.id)
    return [f"{name} is in the statement of {len(ids)} result(s), such as {sorted(ids)[0]}, "
            f"and has no note" for name, ids in sorted(users.items())]


def unclosed_tasks(records: dict[str, dict], notes: dict[str, Note]) -> list[str]:
    """Proved notes whose task isn't done. This warns rather than fails, since between a proof
    arriving and `land` closing its task, as in a delegated clone or a trial merge, it's expected.
    """
    return [f"{note_id} is proved, but task {notes[note_id].front['task']} is {record['work']}"
            for note_id, record in sorted(records.items())
            if record["formal_evidence"] == "proof checked" and record["work"] not in ("", "done")]


def proof_blockers(note: Note, record: dict, records: dict[str, dict]) -> list[str]:
    """Why a proof can't start yet, or an empty list."""
    out = []
    missing = blocks_proof(note, record["origin"]) - set(record["valid_reviews"])
    if missing:
        out.append(f"{note.id} still needs: {', '.join(sorted(missing))}")
    for dep in record.get("needs", []):
        if records[dep]["review"] != "approved":
            out.append(f"it depends on {dep}, which isn't approved")
    for dep in record.get("depends_on_false", []):
        out.append(f"it depends on {dep}, which is false")
    return out


def ledger_text(records: dict[str, dict]) -> str:
    buffer = io.StringIO()
    writer = csv.DictWriter(buffer, LEDGER_COLUMNS, lineterminator="\n", extrasaction="ignore")
    writer.writeheader()
    for note_id in sorted(records):
        record = dict(records[note_id])
        record["problems"] = "; ".join(record["problems"])
        record["in_book_of_results"] = "yes" if record["in_book"] else "no"
        record["in_status_edition"] = "yes" if record["in_status_edition"] else "no"
        if record["label_detail"]:
            record["label"] = f"{record['label']} ({record['label_detail']})"
        writer.writerow(record)
    return buffer.getvalue()
