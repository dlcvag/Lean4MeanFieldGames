# Snapshot dry run 8: private paths replaced

Date: 25 December 2026. Source: commit `f9ae6e583` of the branch `release/v0.1`. Script:
`tools/release/snapshot.py`. Output: `~/WorkLocal/lean4mfg/snapshot-dry-run-8/tree/` (outside every
repository, no `git init`, nothing pushed), with `SNAPSHOT_REPORT.md`, `gitleaks.json` and
`gitleaks.log` beside it. This is still a dry run.

## What changed since dry run 7

The private patterns file, which is outside the repository, has a third kind of line,
`path: <regex>`, and one such line. Each match in the snapshot's text files is replaced by
`<private source>` (owner's decision of 24 December 2026). The pattern is kept outside the
repository so that the script, which ships, does not name the folder.

- 10 paths replaced, in seven Codex comparisons: the four of the `Extragradient-*` notes that
  point 4 of dry run 6 names, and three of the `Periodic-Viscosity-*` notes, which cite a source
  in the same private folder. What remains of each path is the file and line, for example
  `<private source>/HilbertExtragradient.lean:119`.
- The seven comparisons are listed in `reviews/REWRITTEN_PATHS.json` with the digest of the
  original and of the published text, as the comparisons with rewritten home paths are: 169
  entries, against 162.
- 16,284 paths kept and 545 removed. 250 home paths rewritten, as before.

## Secret scan

gitleaks 8.30.1 (`gitleaks dir`, redacted): the same 7 false positives of `generic-api-key`.
Private text patterns: none found.

## Still open from dry run 6

Point 5 (216 task files name a script of the private tracker folder) and point 7
(`paper_registry/Alharbi2019.toml`). Whether the snapshot builds is not checked.
