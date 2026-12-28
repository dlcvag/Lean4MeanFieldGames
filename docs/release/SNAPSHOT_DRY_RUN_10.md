# Snapshot dry run 10: after the merge of 27 December

Date: 27 December 2026. Source: commit `3f27482c8` of the branch `release/v0.1`, which is the
frozen commit `9d9170f76` with `main` merged at `45e9eab6a` (26 December) and at `0eb480856` (27
December), both by the owner's decision. Script: `tools/release/snapshot.py`. Output:
`~/WorkLocal/lean4mfg/snapshot-dry-run-10/tree/` (outside every repository, no `git init`, nothing
pushed), with `SNAPSHOT_REPORT.md`, `gitleaks.json` and `gitleaks.log` beside it. This is still a
dry run.

The gate passed on this commit first: `mfg.py check` exit 0 (`check_replay: OK`, 44,908
declarations in 2,579 modules; 574 challenges checked, 3 of them partly proved; `check_axioms:
OK`, 38,596 declarations; both editions of the book built), 1,199 unit tests, `coherence` with
1,880 notes and 0 problems, and `state --check` and `papers --check` current.

## What changed since dry run 9

- 16,413 paths kept and 545 removed. The 116 new paths are what the merge of 27 December added
  (the notes, proof pages, reviews, Lean and challenges of the exact forms of
  `FerreiraGomesUcer2025`, of the supplementary results of `GomesUcer2026` and of the six notes
  on Taylor polynomials) and two records of this folder, `SNAPSHOT_DRY_RUN_9.md` and
  `CLEAN_BUILD_RUN_1.md`. No path left the snapshot.
- 250 home paths rewritten and 10 private paths replaced, in 173 files, as in dry runs 8 and 9.

## Secret scan

gitleaks 8.30.1 (`gitleaks dir`, redacted): the same 7 false positives of `generic-api-key`, in
the same files and lines. Private text patterns: none found.

## Still open

As in dry runs 6 to 9: 216 task files name a script of a private folder as the origin of a
harvested result, and `paper_registry/Alharbi2019.toml` has no public version recorded. This
snapshot is the one that clean build run 2 builds: `CLEAN_BUILD_RUN_2.md`.
