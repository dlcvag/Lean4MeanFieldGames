# Snapshot dry run 3

Date: 9 December 2026. Source: commit `4240f13b` of `main`. Script: `tools/release/snapshot.py`
(branch `release/snapshot-script-2`). Output: `~/WorkLocal/lean4mfg/snapshot-dry-run-3/tree/`
(outside every repository, no `git init`, nothing pushed) with `SNAPSHOT_REPORT.md` beside it.
The script already calls `tools/release/scrub_bibliography.py` on the exported tree, so it
duplicates none of that logic.

## Counts

| | |
|---|---|
| Paths kept | 9765 |
| Paths removed | 34 |

Removed: 26 files under `docs/drafts/`, `pending_decisions.md`, `docs/release/SCRUB_LIST.md`,
the three `docs/audits/2026-11-0*.md` records, and the three files of
`delegated/RELEASE-SCRUB-LIST/`. Nine private exclusion globs and two private text patterns
(from `~/WorkLocal/lean4mfg/release/private-patterns.txt`) matched nothing in the tree.
`delegated/`, `comms/` and `reviews/` ship (D4).

## Checks of the snapshot

- No `evans.txt` and no `literature/` folder. Files with "Evans" in the name are the project's
  own tasks, registry records, inventories and notes (tracked, not source texts).
- PDFs: only `docs/announcement/announcement.pdf` and `announcement-v4.pdf` (two, both the
  announcement).
- No untracked drafts: `docs/drafts/` is absent.
- Bibliography (D3): `mfgv10_nn.bib` has 1233 entries before and after, `proposed.bib` 18.
  Fields removed: abstract 432, furthernotes 3, local-url 2, added-at 1, date-added 50,
  date-modified 71, posted-at 37, timestamp 4 (600 in all). Afterwards none of these fields
  remains. 38 `priority` fields remain (not on the scrub list: decide).
- No file larger than 5 MB.
- Absolute paths `~`: 892 matches in 627 files (mostly `delegated/*/TASK.md` line
  11 and `REPORT.md`, plus a few plan documents). Expected until `release/paths` is merged.
- Email addresses: `diogo.gomes@kaust.edu.sa` in `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md` and
  `docs/proposals/RELEASE_PLAN_DECEMBER_2026.md` (contact address, owner to confirm it may be
  public); `ci@example.invalid` in `.github/workflows/ci.yml`. No tokens or private keys found
  by pattern search.
- gitleaks (tree, redacted): 4 findings, all false positives of rule `generic-api-key`: the word
  "key" in `delegated/EKELAND-TEMAM-RESULT-MAP/REPORT.md:52`, two Lean files
  (`Existence/Estimates.lean:583`, `Existence/MintyLimits.lean:461` of
  `AlmadehBakaryanGomesUcer2026`), and `citekey` in `paper_registry/EvansGariepy2015.toml:3`.
  Report: `~/WorkLocal/lean4mfg/gitleaks-dry-run-3.json`.
- `mfg.py preflight --base main`: no problems. `tests/test_release_snapshot.py` and
  `tests/test_scrub_bibliography.py`: pass.

## Open problems before publishing

1. Merge `release/paths` and re-run: the 892 home paths remain.
2. Public text in `docs/proposals/RELEASE_PLAN_DECEMBER_2026.md` (and the other release plans)
   carries the contact email and internal decisions; decide whether `docs/proposals/` ships.
3. Decide on the 38 `priority` bibliography fields and on the contact email.
4. Not checked: commit identity (D2), paper-record publication fields (D8), whether the
   snapshot builds, and git history (the snapshot has none by design).

## Decided on 9 December 2026

The owner answered problems 2 and 3: the contact address `diogo.gomes@kaust.edu.sa` stays in
`CODE_OF_CONDUCT.md` and `CONTRIBUTING.md`; `docs/proposals/` is left out of the snapshot;
and the 38 `priority` fields are scrubbed with the other catalog fields.
`tools/release/snapshot.py` and `tools/release/scrub_bibliography.py` carry these rules.
Problem 1 was settled by `release/paths-2`, merged the same day. Dry run 4 checks all three.
