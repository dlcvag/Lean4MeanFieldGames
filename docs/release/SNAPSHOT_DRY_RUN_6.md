# Snapshot dry run 6: the frozen commit

Date: 23 December 2026. Source: commit `1d0a761ee` of the branch `release/v0.1`, which is the
commit frozen for `v0.1` on 22 December (`9d9170f76` of `main`) with the release notes and the
fix to the book's preamble. Script: `tools/release/snapshot.py`. Output:
`~/WorkLocal/lean4mfg/snapshot-dry-run-6/tree/` (outside every repository, no `git init`, nothing
pushed), with `SNAPSHOT_REPORT.md`, `gitleaks.json` and `gitleaks.log` beside it. This is still a
dry run: the real snapshot is taken from the commit that is tagged.

## Counts

16,285 paths kept and 542 removed: the scrub list's paths, `docs/drafts/`, the November audit
records and the planning records left out by the owner's decision of 9 December 2026. 250 home
paths rewritten in 166 files, 162 of them comparisons listed in `reviews/REWRITTEN_PATHS.json`.
The tree is 134 MB. The bibliography scrub removed 638 fields from `mfgv10_nn.bib`, 432 of them
abstracts, and no key.

## Secret scan

- **gitleaks 8.30.1 (`gitleaks dir`, redacted): 7 findings, all false positives** of rule
  `generic-api-key`. The six of dry run 4, and one new one of the same kind: a Lean binder named
  `key` in `lean/AnalysisBase/Stochastic/ItoFormulaMultidimCalculus.lean:335`.
- **Pattern search** for private keys and for GitHub, OpenAI, Anthropic, AWS and Slack tokens:
  none.
- **Private patterns** (`~/WorkLocal/lean4mfg/release/private-patterns.txt`): none found.
- **Email addresses:** the contact address in `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md` and the
  release notes (kept by the owner's decision of 9 December), the commit trailers' `noreply`
  addresses, and test placeholders (`example.com`, `example.org`, `example.invalid`,
  `university.edu`). No personal address.
- **Home paths:** the owner's account name remains only in `tools/release/relativize_paths.py`
  and `tests/test_relativize_paths.py`, which need it to do their work, and, built from two
  pieces, in `tests/test_audit_form.py:121` and `tests/test_release_snapshot.py:13`. The
  AppleScript of dry run 4 no longer has it. The rest are placeholders (`/Users/alice`,
  `/Users/...`).
- **Files:** no file over 5 MB; the only PDFs are the two announcements; no `literature/`, no
  `evans.txt`, no `docs/drafts/`.

## For the owner to decide before the real snapshot

1. **`pending_decisions.md` is removed, and the tree relies on it.** The README's table of files
   lists it as the owner's recorded rulings, 113 files of `reviews/` and 25 notes cite it, and
   `plan.md` links to it. Either it ships, or the README row goes and the citations are accepted
   as pointing to a file that is not published.
2. **`docs/history/antigravity_comments.md` and `docs/history/codex_comments.md` ship.** The scrub
   list removes them at their old paths (the top level and `docs/`); they moved to `docs/history/`
   on 3 December, and no rule matches them there.
3. **Links into `docs/proposals/` point nowhere.** Only its `README.md` ships. The release notes
   and `docs/ROADMAP.md` link to `ROADMAP_AFTER_V0_1.md`, the release notes cite
   `P_INFTY_PROOF_PLANS.md`, and the release notes and the `GomesRicciardi2026` package's README
   send the reader to `GR-SUMMARY.md` for the departures from the printed proof.
4. **Four audit comparisons cite a source by a path in a private sibling folder,** in its group of
   papers that are not on arXiv: the Codex comparisons of four `Extragradient-*` notes of
   `AnalysisBase/Monotone`. No record in `paper_registry/` matches that source. If it is not
   public, its name should not ship.
5. **216 task files name a script of the private tracker folder** as the origin of a harvested
   task. The path leads nowhere for an outside reader; one of these notes says "a general result
   found in a private formalization; the owner has the source".
6. **`docs/audits/2026-12-15-author-questions.md` ships:** a list of questions to the owner about
   gaps in the papers, with suggested answers.
7. **`paper_registry/Alharbi2019.toml`** has no `arxiv` number, and its publication status reads
   "to be confirmed by the owner". It records two source-error findings.

## Not checked

Whether the snapshot builds (the clean build of `CLEAN_BUILD.md` has not been run, and that file
still describes the tree of 20 November), and commit identity, which the owner decided on
15 December 2026.
