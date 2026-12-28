# Snapshot dry run 4: secret scan

Date: 16 December 2026. Source: commit `d1000a1a1` of `main`. Script: `tools/release/snapshot.py`.
Output: `~/WorkLocal/lean4mfg/snapshot-dry-run-4/tree/` (outside every repository, no `git init`,
nothing pushed), with `SNAPSHOT_REPORT.md` and `gitleaks.json` beside it. The real snapshot is
taken from the commit to be tagged, after the freeze of 20 December 2026; this run checks the tree
as it stands four days before it.

## Counts

14,174 paths kept and 531 removed: the scrub list's paths, `docs/drafts/`, the November audit
records and the planning records left out by the owner's decision of 9 December 2026. 249 home
paths rewritten in 165 files, 162 of them comparisons listed in `reviews/REWRITTEN_PATHS.json`.

## Secret scan

- **gitleaks 8 (`gitleaks dir`, redacted): 6 findings, all false positives** of rule
  `generic-api-key`. The four of dry run 3 (the word "key" in
  `delegated/EKELAND-TEMAM-RESULT-MAP/REPORT.md:52`, two Lean binders named `key` in
  `AlmadehBakaryanGomesUcer2026`, `citekey` in `paper_registry/EvansGariepy2015.toml`), and two
  new ones of the same kind: `citekey` in `paper_registry/Alharbi2019.toml:3`, and a bibliography
  key in `vault/_proofs/AnalysisBase/Lp/Lusin-Continuous-Approximation.proof.json:22`.
- **Pattern search** for private keys, GitHub, OpenAI, AWS and Slack tokens: none.
- **Private patterns** (`~/WorkLocal/lean4mfg/release/private-patterns.txt`): none found.
- **Email addresses:** the contact address in `CODE_OF_CONDUCT.md` and `CONTRIBUTING.md` (kept by
  the owner's decision of 9 December), the commit trailers' `noreply` addresses, and test
  placeholders (`example.com`, `example.invalid`, `university.edu`).
- **Home paths:** the owner's account name remains only in `tools/release/relativize_paths.py`
  and its test `tests/test_relativize_paths.py`, which need it to do their work, and in
  `tools/macos/Lean4MFG Review.applescript` until the fix of 16 December lands. The rest are
  placeholders (`/Users/alice`, `/Users/...`) and the checkers' own patterns.
- **Files:** no file over 5 MB; the only PDFs are the two announcements.

## Not checked

Whether the snapshot builds (checked for the downstream example on 15 December, `CLEAN_BUILD.md`),
commit identity (decided 15 December 2026), and the paper records' publication fields.
