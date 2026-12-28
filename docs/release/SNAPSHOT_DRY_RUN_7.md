# Snapshot dry run 7: after the owner's decisions of 23 and 24 December

Date: 24 December 2026. Source: commit `b76b5f773` of the branch `release/v0.1`. Script:
`tools/release/snapshot.py`. Output: `~/WorkLocal/lean4mfg/snapshot-dry-run-7/tree/` (outside every
repository, no `git init`, nothing pushed), with `SNAPSHOT_REPORT.md`, `gitleaks.json` and
`gitleaks.log` beside it. This is still a dry run: the real snapshot is taken from the commit
that is tagged.

## Counts

16,283 paths kept and 545 removed, 134 MB. Against dry run 6, three more paths are removed:
`docs/history/antigravity_comments.md`, `docs/history/codex_comments.md` and
`docs/audits/2026-12-15-author-questions.md`, by the owner's decision of 24 December 2026. One
path is new, `docs/release/SNAPSHOT_DRY_RUN_6.md`.

## Secret scan

gitleaks 8.30.1 (`gitleaks dir`, redacted): 7 findings, the same seven false positives of rule
`generic-api-key` as in dry run 6, at the same files and lines. Private patterns: none found.

## The seven points of dry run 6

1. **`pending_decisions.md`.** Still removed. The README now says that it is a working record of
   the private repository and not part of the public release, and `plan.md`'s table of documents
   says the same. Reviews, notes and delegated reports still cite its rulings by number (D1, R12):
   they are records and are left as they are.
2. **The two agent comment files.** Now removed.
3. **Links into `docs/proposals/`.** The README, the release notes, `docs/ROADMAP.md` and the
   Gomes–Ricciardi README no longer point into it. `NOTICE.md` still names one removed proposal,
   in the row of a port that was itself removed, and records under `delegated/`, `tasks/`,
   `reviews/` and the notes still name proposals: those references lead to the folder's README,
   which says the design records are not published.
4. **Four audit comparisons cite a source in a private sibling folder.** Unchanged, and still the
   owner's to decide.
5. **216 task files name a script of the private tracker folder.** Unchanged.
6. **The questions to the owner about the papers.** Now removed.
7. **`paper_registry/Alharbi2019.toml`.** Unchanged.

## Not checked

Whether the snapshot builds: `docs/release/CLEAN_BUILD.md` has not been run against it.
