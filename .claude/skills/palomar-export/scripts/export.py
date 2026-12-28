#!/usr/bin/env python3
"""Copy a paper's proof closure out of Lean4MFG into a standalone project.

    export.py <Slug> --lib <LibraryName> [--config <Name>] [--dest <folder>] [--refresh]

Reads the paper's package `examples/<Slug>/` and the library, and writes a new folder holding
`Challenge.lean`, `Solution.lean`, the modules the proofs import under `<LibraryName>/`, the Lake
files, `comparator.json` and a manifest of where every file came from. Nothing in Lean4MFG is
changed or moved. Only `import` lines are rewritten in the copies; `Challenge.lean` is
byte-identical. `README.md` and `formalization.yaml` are not written here: they are prose.

Standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
IMPORT = re.compile(r"^((?:public )?import\s+)([\w.]+)(.*)$", re.M)
LIBRARIES = ("AnalysisBase", "PDEBase", "NumericsBase", "MFG")
GITIGNORE = ".lake/\n*.olean\n*.olean.private\n*.olean.server\n*.ilean\n*.ir\n.DS_Store\n" \
            "verification/\ndeformalization/\n"
HEADER = """/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
"""


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("slug", help="the paper's slug, such as AlmadehBakaryanGomesUcer2026")
    parser.add_argument("--lib", required=True, help="name of the library folder, such as RankingMFP")
    parser.add_argument("--config", help="the challenge to export, such as MainTheorems, when the "
                        "paper has more than one")
    parser.add_argument("--dest", type=Path, help="the new project's folder "
                        "(default: ../Lean4MFG-Palomar/<Slug> beside this repository)")
    parser.add_argument("--refresh", action="store_true",
                        help="copy the sources again into an existing export")
    args = parser.parse_args()

    package = ROOT / "examples" / args.slug
    configs = sorted((package / "Challenges" / "Papers" / args.slug).glob("*.json"))
    found = [c.stem for c in configs]
    if args.config:
        configs = [c for c in configs if c.stem == args.config]
    if len(configs) != 1:
        print(f"Expected one challenge configuration in {package}/Challenges, found "
              f"{', '.join(found) or 'none'}. Name one with --config.", file=sys.stderr)
        return 1
    config = json.loads(configs[0].read_text(encoding="utf-8"))
    challenge = configs[0].with_suffix(".lean")
    dest = (args.dest or ROOT.parent / "Lean4MFG-Palomar" / args.slug).resolve()
    if ROOT in dest.parents or dest == ROOT:
        print("The export must be outside Lean4MFG.", file=sys.stderr)
        return 1
    if dest.exists() and any(dest.iterdir()) and not args.refresh:
        print(f"{dest} exists and isn't empty. Pass --refresh to copy the sources again.",
              file=sys.stderr)
        return 1
    dirty = subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain", "--", "lean",
                            f"examples/{args.slug}"], capture_output=True, text=True).stdout
    if dirty.strip():
        print("The library or the paper's package has uncommitted changes, so the export would "
              "not match any commit:\n" + dirty, file=sys.stderr)
        return 1
    commit = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True,
                            text=True, check=True).stdout.strip()

    prefix = f"Papers.{args.slug}."
    roots = {name: ROOT / "lean" for name in LIBRARIES} | {"Papers": package / "lean"}

    def source(module: str) -> Path | None:
        top = module.split(".")[0]
        return roots[top] / (module.replace(".", "/") + ".lean") if top in roots else None

    def renamed(module: str) -> str:
        if module.startswith(prefix):
            return f"{args.lib}." + module[len(prefix):]
        return f"{args.lib}.{module}" if module.split(".")[0] in roots else module

    seen: dict[str, Path] = {}
    external: set[str] = set()
    stack = [config["solution_module"]]
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        path = source(module)
        if path is None:
            external.add(module.split(".")[0])
            continue
        if not path.exists():
            print(f"{module} is imported but {path} doesn't exist.", file=sys.stderr)
            return 1
        seen[module] = path
        stack += [m.group(2) for m in IMPORT.finditer(path.read_text(encoding="utf-8"))]
    if any(module.startswith("Challenges") for module in seen) or "Challenges" in external:
        print("The solution reaches a challenge, which a standalone solution must not.",
              file=sys.stderr)
        return 1

    lakefile = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    requires = {r["name"].lower(): r for r in lakefile["require"]}
    unknown = {name for name in external if name.lower() not in requires}
    if unknown:
        print(f"Imports from {sorted(unknown)}, which Lean4MFG doesn't require.", file=sys.stderr)
        return 1
    direct = [requires[name.lower()] for name in sorted(external)]

    if args.refresh and (dest / args.lib).is_dir():
        wanted = {dest / (renamed(module).replace(".", "/") + ".lean") for module in seen}
        for stale in sorted((dest / args.lib).rglob("*.lean")):
            if stale not in wanted:
                stale.unlink()
                print(f"  removed {stale.relative_to(dest)}, which the proofs no longer import")
    files = []
    for module in sorted(seen):
        raw = seen[module].read_bytes()
        text = IMPORT.sub(lambda m: m.group(1) + renamed(m.group(2)) + m.group(3),
                          raw.decode("utf-8"))
        out = dest / (renamed(module).replace(".", "/") + ".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        files.append({"module": renamed(module), "source_module": module,
                      "source_path": seen[module].relative_to(ROOT).as_posix(),
                      "source_sha256": sha(raw), "sha256": sha(text.encode("utf-8")),
                      "lines": len(text.splitlines())})
    (dest / "Challenge.lean").write_bytes(challenge.read_bytes())
    (dest / "reference").mkdir(exist_ok=True)
    (dest / "reference" / "source-manifest.json").write_text(json.dumps({
        "source_repository": "https://github.com/dlcvag/Lean4MFG",
        "source_commit": commit,
        "method": "Each file is a copy of the named source file. Only `import` lines are changed, "
                  "to the module names of this repository; `source_sha256` is of the file in the "
                  "source repository and `sha256` of the copy here. Challenge.lean is a "
                  "byte-identical copy.",
        "challenge": {"source_path": challenge.relative_to(ROOT).as_posix(),
                      "sha256": sha(challenge.read_bytes())},
        "files": files}, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    solution = renamed(config["solution_module"])
    (dest / "Solution.lean").write_text(
        HEADER + "import Mathlib\n" + f"import {solution}\n\n"
        "/-! Proof-bearing counterpart of `Challenge.lean`. Each target is proved in the included\n"
        "development under the name and with the signature it has in `Challenge.lean`, whose\n"
        f"definitions the development repeats. `{solution}` gathers the targets; see `README.md`. -/\n",
        encoding="utf-8")
    (dest / "comparator.json").write_text(json.dumps({
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": config["theorem_names"],
        "permitted_axioms": config["permitted_axioms"]}, indent=2) + "\n", encoding="utf-8")
    verification = dest / "verification"
    verification.mkdir(exist_ok=True)
    (verification / "Axioms.lean").write_text(
        "import Solution\n\n" + "".join(f"#print axioms {name}\n" for name in config["theorem_names"]),
        encoding="utf-8")

    def flat(table: dict, prefix: str = "") -> list[str]:
        lines = []
        for key, value in table.items():
            if isinstance(value, dict):
                lines += flat(value, f"{prefix}{key}.")
            else:
                lines.append(f"{prefix}{key} = {json.dumps(value)}")
        return lines

    options = "\n".join(flat(lakefile["leanOptions"]))
    require = "".join("\n[[require]]\n" + "".join(f"{key} = {json.dumps(value)}\n"
                                                  for key, value in entry.items())
                      for entry in direct)
    (dest / "lakefile.toml").write_text(
        f'name = "{args.lib}Palomar"\nversion = "0.1.0"\n'
        'defaultTargets = ["Challenge", "Solution"]\n\n[leanOptions]\n' + options + "\n" + require
        + f'\n[[lean_lib]]\nname = "{args.lib}"\n\n[[lean_lib]]\nname = "Challenge"\n\n'
        '[[lean_lib]]\nname = "Solution"\n', encoding="utf-8")
    # The pinned revisions of Lean4MFG, without the direct dependencies this closure doesn't use.
    unused = {r["name"] for r in lakefile["require"]} - {r["name"] for r in direct}
    manifest["name"] = f"{args.lib}Palomar"
    manifest["packages"] = [p for p in manifest["packages"] if p["name"] not in unused]
    (dest / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")
    for name in ("lean-toolchain", "LICENSE"):
        (dest / name).write_bytes((ROOT / name).read_bytes())
    if not (dest / ".gitignore").exists():
        (dest / ".gitignore").write_text(GITIGNORE, encoding="utf-8")

    paper = sum(1 for f in files if f["source_module"].startswith("Papers."))
    print(f"Wrote {dest}")
    print(f"  {paper} modules of the paper and {len(files) - paper} of the library, "
          f"{sum(f['lines'] for f in files)} lines, from commit {commit[:12]}.")
    print(f"  {len(config['theorem_names'])} targets in comparator.json. Requires: "
          + ", ".join(r["name"] for r in direct) + ".")
    print("  Not written: README.md, formalization.yaml, and the git repository.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
