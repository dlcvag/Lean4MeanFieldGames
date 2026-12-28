#!/usr/bin/env python3
"""Print the project's current numbers. Read-only: it never builds, and changes nothing."""
from __future__ import annotations

import argparse
import csv
import json
import os
import re
import subprocess
import sys
import tomllib
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
WORK = Path.home() / "WorkLocal" / "lean4mfg"
ENV = dict(os.environ, GIT_OPTIONAL_LOCKS="0")  # So that `git status` writes nothing.
LABELS = ("Proved", "Imported", "In progress", "Queued", "False")


def base_label(row: dict) -> str:
    """The ledger's label without its detail, so `Proved (wording under review)` counts as Proved."""
    return row["label"].split(" (")[0] or "Queued"


def export_current() -> bool | None:
    """Whether the stored export, which the ledger is computed from, was made from the present Lean,
    challenges, pins and notes: the tools' own test, read without building. None if it can't be told."""
    try:
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(ROOT / "tools"))
        import project
        marker = ROOT / ".lake" / "build" / "lean4mfg" / "inputs.sha"
        return marker.is_file() and marker.read_text(encoding="utf-8") == project.input_hash(ROOT)
    except Exception:  # A broken note or a missing file: say that it's unknown, and carry on.
        return None


def git(*args: str, cwd: Path = ROOT) -> str:
    result = subprocess.run(("git", *args), cwd=cwd, env=ENV, capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ""


def lines_of(paths) -> int:
    total = 0
    for path in paths:
        with path.open("rb") as handle:
            total += sum(1 for _ in handle)
    return total


def results() -> dict:
    with (ROOT / "docs" / "ledger.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    theorems = [r for r in rows if r["type"] == "theorem"]
    chapters: dict[tuple[str, str], Counter] = {}
    for row in rows:
        count = chapters.setdefault((row["part"], row["chapter"]), Counter())
        if row["type"] == "definition":
            count["definitions"] += 1
        else:
            count[base_label(row)] += 1
            count["under review"] += (row["formal_evidence"] == "proof checked"
                                      and row["review"] != "approved")
        count["in book"] += row["in_book_of_results"] == "yes"
    ledger = (ROOT / "docs" / "ledger.csv").stat().st_mtime
    newest = max(p.stat().st_mtime for folder in ("lean", "Challenges", "vault")
                 for p in (ROOT / folder).rglob("*") if p.suffix in (".lean", ".md"))
    return {
        "notes": len(rows),
        "theorems": len(theorems),
        "definitions": len(rows) - len(theorems),
        "labels": {label: sum(base_label(r) == label for r in theorems) for label in LABELS},
        # Evidence and review are separate facts: a proof whose review went stale is still a proof.
        "proof_checked": sum(r["formal_evidence"] == "proof checked" for r in theorems),
        "proof_checked_review_not_current": sum(
            r["formal_evidence"] == "proof checked" and r["review"] != "approved" for r in theorems),
        "review_states": dict(Counter(r["review"] for r in rows)),
        "in_book": sum(r["in_book_of_results"] == "yes" for r in rows),
        "reviewed": sum(r["review"] == "approved" for r in rows),
        "review_pending": sum(r["review"] != "approved" for r in rows),
        "problems": sum(bool(r["problems"]) for r in rows),
        "chapters": [{"part": part, "chapter": chapter, **dict(count)}
                     for (part, chapter), count in sorted(chapters.items())],
        "ledger_may_be_stale": newest > ledger,
        "export_current": export_current(),
    }


def code() -> dict:
    def lean(folder: Path) -> list[Path]:
        return list(folder.rglob("*.lean")) if folder.is_dir() else []

    libraries = {}
    for library in ("AnalysisBase", "PDEBase", "NumericsBase", "MFG", "Papers"):
        files = lean(ROOT / "lean" / library)
        if library == "Papers":  # Each paper is its own package under `examples/`.
            files += [f for package in (ROOT / "examples").glob("*") for f in lean(package / "lean")]
        libraries[library] = {"files": len(files), "lines": lines_of(files)}
    tests = list((ROOT / "tests").glob("*.py"))
    return {
        "lean": libraries,
        "lean_lines": sum(v["lines"] for v in libraries.values()),
        "challenge_files": len(lean(ROOT / "Challenges")) - 1 + sum(
            len(lean(package / "Challenges")) for package in (ROOT / "examples").glob("*")),
        "tool_lines": lines_of((ROOT / "tools").glob("*.py")),
        "test_lines": lines_of(tests),
        "tests": sum(p.read_text(encoding="utf-8").count("    def test_") for p in tests),
    }


def delegated() -> list[dict]:
    items = []
    for packet_path in sorted((ROOT / "delegated").glob("*/packet.toml")):
        packet = tomllib.loads(packet_path.read_text(encoding="utf-8"))
        name = packet["id"]
        clone = WORK / "delegated" / name
        item = {"id": name, "assigned_to": packet.get("assigned_to", ""), "state": "no clone"}
        if clone.is_dir():
            head = git("rev-parse", "HEAD", cwd=clone)
            landed = bool(head) and subprocess.run(
                ("git", "merge-base", "--is-ancestor", head, "HEAD"), cwd=ROOT, env=ENV,
                capture_output=True).returncode == 0
            dirty = len(git("status", "--short", "-uall", cwd=clone).splitlines())
            report = (clone / "delegated" / name / "REPORT.md").exists()
            tasks = [ROOT / "tasks" / f"{task}.toml" for task in packet.get("tasks", [])]
            closed = bool(tasks) and all(
                t.exists() and tomllib.loads(t.read_text(encoding="utf-8")).get("status") == "done"
                for t in tasks)
            if packet.get("land") is False:
                item["state"] = "not for landing"
            elif closed:
                item["state"] = "done"
            elif landed and report:
                item["state"] = "landed"
            elif report and not dirty:
                item["state"] = "finished, not landed"
            elif dirty:
                item["state"] = f"working: {dirty} uncommitted files"
            else:
                item["state"] = "not started"
        items.append(item)
    return items


def budget() -> dict:
    path = WORK / "budget.toml"
    limit = tomllib.loads(path.read_text(encoding="utf-8")).get("runs_per_day") if path.exists() else None
    log = WORK / "logs" / "dispatch.log"
    runs = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()
            if line.strip()] if log.exists() else []
    today = datetime.now(timezone.utc).date().isoformat()
    used = sum(r["time"].startswith(today) for r in runs)
    live = []
    for run in runs:
        try:
            os.kill(run["pid"], 0)
            live.append(run["task"])
        except (ProcessLookupError, PermissionError):
            pass
    return {"runs_per_day": limit, "used_today_utc": used,
            "left_today": None if limit is None else max(limit - used, 0),
            "all_runs": len(runs), "possibly_live": live}


def activity() -> dict:
    status = git("status", "-sb").splitlines()
    ahead = re.search(r"ahead (\d+)", status[0]) if status else None
    behind = re.search(r"behind (\d+)", status[0]) if status else None
    log = git("log", "--since=7 days ago", "--format=%(trailers:key=Agent,valueonly,separator=%x2C)")
    agents = Counter(a.strip() for line in log.splitlines() for a in line.split(",") if a.strip())
    return {
        "branch": git("branch", "--show-current"),
        "head": git("log", "-1", "--format=%h %s")[:70],
        "commits_ahead_of_github": int(ahead[1]) if ahead else 0,
        "commits_behind_github": int(behind[1]) if behind else 0,
        "uncommitted_tracked_files": sum(not l.startswith(("##", "??")) for l in status),
        "commits_last_7_days": len(git("log", "--since=7 days ago", "--oneline").splitlines()),
        "commits_last_7_days_by_agent": dict(agents),
    }


def sources() -> list[dict]:
    notes = list((ROOT / "vault").rglob("*.md"))
    texts = [p.read_text(encoding="utf-8") for p in notes]
    items = []
    for path in sorted((ROOT / "paper_registry").glob("*.toml")):
        if path.name.startswith("_"):
            continue
        record = tomllib.loads(path.read_text(encoding="utf-8"))
        theorems = record.get("theorem", [])
        inventory = record.get("inventory_file", "")
        numbered = None
        if inventory and (ROOT / inventory).exists():
            with (ROOT / inventory).open(encoding="utf-8", newline="") as handle:
                rows = list(csv.DictReader(handle))
            numbered = sum(r.get("kind", "") != "definition" for r in rows)
        items.append({
            "slug": record["slug"], "kind": record.get("kind", "paper"),
            "status": record.get("status", ""),
            "source_on_disk": bool(record.get("source_file")) and (ROOT / record["source_file"]).exists(),
            "main_theorems_listed": len(theorems),
            "numbered_results": numbered,
            "notes_citing": sum(f'"{record.get("citekey")}"' in t for t in texts),
        })
    return items


def table(headers: list[str], rows: list[list]) -> None:
    rows = [[str(c) for c in row] for row in rows]
    widths = [max(len(h), *(len(r[i]) for r in rows)) if rows else len(h)
              for i, h in enumerate(headers)]
    print("  ".join(h.ljust(w) for h, w in zip(headers, widths)))
    for row in rows:
        print("  ".join(c.ljust(w) for c, w in zip(row, widths)))
    print()


def show(data: dict) -> None:
    r, c, b, a = data["results"], data["code"], data["budget"], data["activity"]
    print(f"Lean4MFG, {data['time']}\n")
    print(f"Theorems: {r['labels']['Proved']} proved and {r['labels']['Imported']} imported of "
          f"{r['theorems']}, {r['labels']['In progress']} in progress, {r['labels']['Queued']} queued, "
          f"{r['labels']['False']} false.")
    print(f"Proofs checked: {r['proof_checked']}, of which {r['proof_checked_review_not_current']} "
          f"have no current review of their wording. Reviews: "
          + ", ".join(f"{v} {k}" for k, v in sorted(r["review_states"].items())) + ".")
    print(f"Definitions: {r['definitions']}. In the book of results: {r['in_book']} of {r['notes']} notes. "
          f"Approved: {r['reviewed']}. Ledger problems: {r['problems']}.")
    if r["ledger_may_be_stale"]:
        print("STALE: some Lean or notes are newer than docs/ledger.csv, so these may be out of date.")
    if r["export_current"] is not True:
        print("STORED COUNTS: " + ("the stored export wasn't made from the present Lean, notes and pins"
                                   if r["export_current"] is False else "the stored export couldn't be checked")
              + ", so these are the ledger's last recorded numbers, not a fresh check.")
    print("\nBy chapter")
    table(["Part", "Chapter", "Proved", "Imported", "In progress", "Queued", "False", "Under review",
           "Defs", "In book"],
          [[x["part"], x["chapter"], x.get("Proved", 0), x.get("Imported", 0), x.get("In progress", 0),
            x.get("Queued", 0), x.get("False", 0), x.get("under review", 0), x.get("definitions", 0),
            x.get("in book", 0)] for x in r["chapters"]])
    print("Code")
    table(["Library", "Files", "Lines"], [[k, v["files"], v["lines"]] for k, v in c["lean"].items()])
    print(f"Lean lines: {c['lean_lines']}. Challenge files: {c['challenge_files']}. "
          f"Tools: {c['tool_lines']} lines. Tests: {c['tests']}, in {c['test_lines']} lines.\n")
    print("Delegated work")
    table(["Task", "Assigned to", "State"], [[x["id"], x["assigned_to"], x["state"]] for x in data["delegated"]])
    left = "no budget set" if b["runs_per_day"] is None else f"{b['left_today']} of {b['runs_per_day']} left today (UTC)"
    print(f"Codex: {left}. {b['all_runs']} runs in all. Possibly live: {', '.join(b['possibly_live']) or 'none'}.\n")
    print("Papers and books")
    table(["Slug", "Kind", "Status", "Source", "Main thms", "Numbered", "Notes citing"],
          [[x["slug"], x["kind"], x["status"], "yes" if x["source_on_disk"] else "no",
            x["main_theorems_listed"], x["numbered_results"] if x["numbered_results"] is not None else "-",
            x["notes_citing"]] for x in data["sources"]])
    print(f"Git: {a['branch']} at {a['head']}")
    print(f"{a['commits_ahead_of_github']} ahead of GitHub, {a['commits_behind_github']} behind, "
          f"{a['uncommitted_tracked_files']} uncommitted tracked files.")
    by = ", ".join(f"{k} {v}" for k, v in sorted(a["commits_last_7_days_by_agent"].items()))
    print(f"Last 7 days: {a['commits_last_7_days']} commits ({by}).")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    data = {"time": datetime.now().strftime("%Y-%m-%d %H:%M"), "results": results(), "code": code(),
            "delegated": delegated(), "budget": budget(), "activity": activity(), "sources": sources()}
    print(json.dumps(data, indent=2) if args.json else "", end="")
    if not args.json:
        show(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
