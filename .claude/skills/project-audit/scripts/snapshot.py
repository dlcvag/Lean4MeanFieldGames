#!/usr/bin/env python3
"""Gather the facts for a project audit. Read-only, except that it may rebuild `.lake/` if needed."""
from __future__ import annotations

import csv
import json
import os
import re
import subprocess
import sys
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
ENV = dict(os.environ, PATH=os.pathsep.join(
    [str(Path.home() / ".elan" / "bin"), "/Library/TeX/texbin", os.environ.get("PATH", "")]),
    GIT_OPTIONAL_LOCKS="0")  # So that `git status` doesn't write to delegated clones.
DELEGATED = Path.home() / "WorkLocal" / "lean4mfg" / "delegated"


def run(*args: str, cwd: Path = ROOT) -> tuple[int, str]:
    result = subprocess.run(args, cwd=cwd, env=ENV, capture_output=True, text=True)
    output = (result.stdout + result.stderr).strip()
    # A failed build is itself a finding, so report it briefly rather than stopping.
    if "Traceback" in output:
        errors = [line[:160] for line in output.splitlines() if "error:" in line or "Error:" in line]
        output = "FAILED: " + " | ".join(errors[:6])
    return result.returncode, output


def sh(*args: str, cwd: Path = ROOT) -> str:
    return run(*args, cwd=cwd)[1]


def gate(name: str, *args: str) -> None:
    code, output = run(*args)
    print(f"- {name}: {'passed' if code == 0 else 'FAILED (exit ' + str(code) + ')'}")
    if code != 0 or "FAIL" in output:
        for line in output.splitlines()[-12:]:
            print(f"    {line[:170]}")


def lines(paths) -> int:
    return sum(len(p.read_text(encoding="utf-8", errors="replace").splitlines()) for p in paths)


def heading(text: str) -> None:
    print(f"\n## {text}\n")


def main() -> int:
    os.chdir(ROOT)
    print(f"# Snapshot\n\nCommit {sh('git', 'rev-parse', '--short', 'HEAD')}, "
          f"on {sh('git', 'branch', '--show-current')}.")

    heading("Gates")
    sys.path.insert(0, str(ROOT / "tools"))
    import mfg  # noqa: E402
    import project  # noqa: E402

    gate("doctor", "python3", "tools/mfg.py", "doctor")
    gate("coherence", "python3", "tools/mfg.py", "coherence")
    tests_code, tests = run("python3", "-m", "unittest", "discover", "-s", "tests")
    print(f"- tests: {'passed' if tests_code == 0 else 'FAILED'}: "
          + " ".join(l for l in tests.splitlines() if re.match(r"(Ran|OK|FAILED)", l)))
    modules = sorted({*project.LIBRARIES, *project.lean_modules(ROOT, "lean")})
    gate("environment check, every module", "lake", "exe", "check_axioms", *modules)
    gate("kernel replay, every module", "lake", "exe", "check_replay", *modules)
    configs = project.load_challenges(ROOT)
    for module, config in sorted(configs.items()):
        if project.module_path(ROOT, config["solution_module"]).exists():
            gate(f"challenge {module}", "lake", "exe", "check_challenge", str(config["_path"]))
        else:
            print(f"- challenge {module}: no solution on this branch")
    for name, problems in (("imports", mfg.import_problems(ROOT)), ("source scan", mfg.source_problems(ROOT))):
        print(f"- {name}: {problems or 'passed'}")

    heading("Status")
    rows = list(csv.DictReader((ROOT / "docs" / "ledger.csv").open(encoding="utf-8")))
    print(f"{len(rows)} notes in the ledger.")
    for field in ("type", "part", "chapter", "formal_evidence", "review", "label", "in_book_of_results"):
        print(f"- {field}: {dict(Counter(r[field] or '(none)' for r in rows))}")
    print(sh("python3", "tools/mfg.py", "queue"))
    with_problems = [r for r in rows if r["problems"]]
    print(f"Notes with recorded problems: {[r['id'] for r in with_problems] or 'none'}")
    reviewed = {r["id"]: project.load_reviews(ROOT, r["id"]) for r in rows}
    audited = {n for n, entries in reviewed.items() if any(e["kind"] == "agent" for e in entries)}
    print("Checked proof with no audit of any version:",
          [r["id"] for r in rows if r["formal_evidence"] == "proof checked" and r["id"] not in audited] or "none")
    print("Audit recorded, with no proof on this branch yet:",
          [r["id"] for r in rows if r["id"] in audited and r["formal_evidence"] == "stated"] or "none")
    failing = []
    for path in sorted((ROOT / "reviews").glob("*.comparison.md")):
        verdicts = re.findall(r"Verdict: *(\w+)", path.read_text(encoding="utf-8"))
        if verdicts and verdicts[-1] != "PASS":
            failing.append(path.name)
    print("Comparisons whose latest verdict isn't a pass:", failing or "none")

    heading("Tasks")
    for path in sorted((ROOT / "tasks").glob("*.toml")):
        if not path.name.startswith("_"):
            t = tomllib.loads(path.read_text(encoding="utf-8"))
            print(f"- {t['id']}: stage={t['stage']} status={t['status']} attempts={t.get('attempts', '?')} "
                  f"owner={t.get('owner_worker') or '-'}")

    heading("Delegated work")
    for path in sorted((ROOT / "delegated").glob("*/packet.toml")):
        packet = tomllib.loads(path.read_text(encoding="utf-8"))
        workspace = DELEGATED / packet["id"]
        state = "no workspace"
        if workspace.exists():
            commits = sh("git", "-C", str(workspace), "log", "--oneline", "origin/main..HEAD")
            dirty = sh("git", "-C", str(workspace), "status", "--short")
            state = (f"{len(commits.splitlines())} commits since cloning, "
                     f"{len(dirty.splitlines())} uncommitted changes")
        report = (ROOT / "delegated" / packet["id"] / "REPORT.md").exists()
        on_main = [q for q in packet["allowed_paths"] if q.startswith("lean/") and (ROOT / q).exists()]
        print(f"- {packet['id']}, assigned to {packet['assigned_to']}: {state}. "
              f"On this branch: report {'yes' if report else 'no'}, proof files {on_main or 'none'}")

    heading("Repository")
    code, unpushed = run("git", "log", "--oneline", "@{u}..HEAD")
    print("Unpushed commits:", (len(unpushed.splitlines()) if unpushed else 0) if code == 0 else "no upstream")
    print("Uncommitted:", sh("git", "status", "--short") or "nothing")
    branches = sh("git", "branch", "--format=%(refname:short)").splitlines()
    print("Branches not merged into main:",
          [b for b in branches if b not in sh("git", "branch", "--merged", "main", "--format=%(refname:short)").splitlines()] or "none")
    print("Recent commits:\n" + sh("git", "log", "--oneline", "-12"))
    threads = sorted(p.name for p in (ROOT / "comms").iterdir() if p.is_dir())
    print("Message threads:", threads or "none")
    for thread in threads:
        last = sorted((ROOT / "comms" / thread).glob("*.md"))[-1]
        print(f"- {thread}: latest {last.name}")

    heading("Size")
    lean = list((ROOT / "lean").rglob("*.lean"))
    tools = [*(ROOT / "tools").rglob("*.py"), *(ROOT / "tools").rglob("*.lean")]
    tests_ = list((ROOT / "tests").rglob("*.py"))
    print(f"Lean library: {lines(lean)} lines in {len(lean)} files. "
          f"Tools: {lines(tools)} lines. Tests: {lines(tests_)} lines.")
    registry = [p for p in (ROOT / "paper_registry").glob("*.toml") if not p.name.startswith("_")]
    print(f"Papers in the registry: {[p.stem for p in registry] or 'none'}")

    heading("Mechanical convention checks")
    production = [*lean, *(ROOT / "Challenges").rglob("*.lean")]
    long_files = [f"{p.relative_to(ROOT)} ({len(p.read_text(encoding='utf-8').splitlines())})"
                  for p in production if len(p.read_text(encoding="utf-8").splitlines()) > 1000]
    print("Files over 1,000 lines:", long_files or "none")
    checks = {
        "no copyright header": lambda t: "Copyright (c)" not in t[:200],
        "no module docstring": lambda t: "/-!" not in t,
        "raises maxHeartbeats": lambda t: "maxHeartbeats" in t,
        "long lines (over 100 columns)": lambda t: any(len(l) > 100 for l in t.splitlines()),
        "uses a rejected wrapper": lambda t: re.search(r"\b(MemLpOn|MemLpGlobal|MemLpPer|eLpNormOn)\b", t),
    }
    for name, test in checks.items():
        hits = [str(p.relative_to(ROOT)) for p in production if test(p.read_text(encoding="utf-8"))]
        print(f"- {name}: {hits or 'none'}")
    ports = (ROOT / "NOTICE.md").read_text(encoding="utf-8")
    print("Files recorded as ported in NOTICE.md:", re.findall(r"`(lean/[^`]+)`", ports) or "none")

    heading("Audits")
    audits = sorted((ROOT / "docs" / "audits").glob("*.md"))
    print("Earlier reports:", [p.name for p in audits] or "none")
    return 0


if __name__ == "__main__":
    sys.exit(main())
