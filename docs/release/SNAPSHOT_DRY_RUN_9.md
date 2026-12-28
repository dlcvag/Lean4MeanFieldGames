# Snapshot dry run 9: after merging Tran's Theorems E.3 and E.5

Date: 26 December 2026. Source: commit `f9e76ecac` of the branch `release/v0.1`, which is the
frozen commit `9d9170f76` with `main` merged at `45e9eab6a` (owner's decision of 26 December
2026). Script: `tools/release/snapshot.py`. Output:
`~/WorkLocal/lean4mfg/snapshot-dry-run-9/tree/` (outside every repository, no `git init`, nothing
pushed), with `SNAPSHOT_REPORT.md`, `gitleaks.json` and `gitleaks.log` beside it. This is still a
dry run.

## What changed since dry run 8

- 16,297 paths kept and 545 removed. The 13 new paths are the 12 files the merge added (nine Lean
  files of `lean/PDEBase/HamiltonJacobi/Boundary*.lean`, the two proof pages of
  `Dirichlet-Representation-Formula` and `State-Constraint-Representation-Formula`, and
  `delegated/TRAN-BOUNDARY-REPRESENTATION/REPORT.md`) and the record of dry run 8. No other path
  entered or left the snapshot.
- 250 home paths rewritten and 10 private paths replaced, in 173 files, as in dry run 8. The
  manifest `reviews/REWRITTEN_PATHS.json` has the same 169 entries.

## Secret scan

gitleaks 8.30.1 (`gitleaks dir`, redacted): the same 7 false positives of `generic-api-key`.
Private text patterns: none found.

## Still open

As in dry runs 6 to 8: 216 task files name a script of a private folder as the origin of a
harvested result, and `paper_registry/Alharbi2019.toml` has no public version recorded. The
snapshot has not been built: `docs/release/CLEAN_BUILD.md` is still the inspection of 20 November.
