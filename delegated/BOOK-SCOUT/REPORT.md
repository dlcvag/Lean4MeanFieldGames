# BOOK-SCOUT report

**Date:** 2 November 2026. **Branch:** `work/BOOK-SCOUT`.

Completed classification of every requested inventory row: 250 Brezis results and
142 Evans-Gariepy non-definition results. Both CSVs, the chapter/status tables,
limitations and ten proposed priority gaps are in the four allowed output files.
The 74 definition headings were excluded as requested. No original inventory,
Lean file, registry record, ledger, bibliography or review record was changed.

## Outputs

- [Brezis classification](../../paper_registry/inventory/Brezis2011-classified.csv):
  63 mathlib, 64 partly-mathlib, 10 project, 18 sibling, 95 missing;
  78 checked comparisons and 172 name-only classifications.
- [Evans-Gariepy classification](../../paper_registry/inventory/EvansGariepy1992-classified.csv):
  25 mathlib, 37 partly-mathlib, 1 project, 5 sibling, 74 missing;
  64 checked comparisons and 78 name-only classifications.
- [Coverage report](../../docs/BOOK_COVERAGE.md): totals, source-chapter and
  project-chapter counts, scope caveats, and ten missing results prioritized
  against the registered-paper roadmap.

The CSVs retain the supplied source metadata. Brezis's original numeric `chapter`
is renamed `book_chapter`, because the task also requires `chapter` for the
project folder. Evans-Gariepy uses `(section, kind, number)` as its unique key.
Blank source names remain blank. Source positions and the Brezis 1.2 extraction
error were not silently corrected; the latter is flagged in `where`.

## What was verified

Read-only checks established the required branch and initially clean worktree.
Mathlib HEAD matches manifest v4.35.0 at
`56a005855ea17e0b0958f73ec801ae140b0a1679`; project base HEAD is
`fed1e64a2dc720b36cb341867acabe93bf07392a`.

Brezis statements were read through the PDF text layer. Evans-Gariepy statement
pages were read as images streamed through memory, with section context used
where individual correspondence remained uncertain. No PDF extraction files or
image artifacts were written. Parallel chapter scouts searched Mathlib first,
then project Lean, then the read-only sibling sources. Missing classifications
used multiple search names or structural alternatives, recorded in `where`.

Standard-library CSV validation checks row counts, original field values and
order, unique source keys, nonempty evidence, permitted status/confidence values,
project folders against `book/structure.toml`, and paper slugs against registered
TOML files. Exact candidate Mathlib declaration names were searched in the pinned
sources; namespace mistakes found during review were corrected. These are text
and data checks, not Lean elaboration.

**Nothing was compiled.** No Lean code was added, and no `lake build`, dependency
update, project-refresh command, audit, approval or refutation command was run.
Those would be inappropriate for this classification-only task and could write
outside its four allowed outputs. No tests were added. Read-only CSV and scope
checks provide the relevant validation here.

## What is judged or unfinished

All requested rows have classifications, but 250 correspondences remain
`name-only`; missing searches are provisional. The 142 `checked` entries are
manual comparisons, including comparisons that establish only a restricted
match. They are not fidelity audit passes. No newly proved coverage or passing
formal review is claimed.

`project` and `sibling` identify sources, sometimes restricted sources, because
the task's status vocabulary has no `partly-project` or `partly-sibling` values.
Gaps are explicit in `where`. Full book coverage still requires source repairs,
completion of partial clauses or setting transfers, Lean replay/corollaries, and
fidelity review under section 10 of `plan.md`. In particular, the sequence-space
identifications, general Sobolev domains/endpoints, BV layer, and several
multi-clause functional-analysis results remain unresolved. Native `Lp` and
`MemLp` should be used in future ports; source wrappers were only indexed.

`used_by` is an inference from `paper_registry/ROADMAP.md`, not a checked
dependency graph. Empty cells reflect unknown specific use. The priority list is
a planning judgment, not authorization to implement or dispatch work.

## Surprises and source issues

1. The supplied Brezis “Theorem 1.2”, p2, is an extraction of a reference to an
   external Theorem 1.2.7; the book's own result is Corollary 1.2, p3.
2. Numbered auxiliary lemmas such as Brezis 8.1-8.4 and 9.1-9.5 are absent from
   the supplied inventory. Classifying its 250 rows does not establish exhaustive
   physical-book coverage. Original inventory repairs are outside the allowlist.
3. Evans-Gariepy 1.3 Theorem 4, printed p21 / PDF page 26, apparently lacks a
   convergence assumption on the dominators. The entire statement and proof
   reference were inspected. An informal moving-spike counterexample is recorded
   in the coverage report. No Lean proof of negation was constructed, so this is
   a source finding, not a project refutation.
4. Mathlib has more spectral/compact-operator and Hausdorff-scaling infrastructure
   than the older roadmap's blanket name checks suggest. Explicit Euclidean
   Hausdorff normalization and several theorem assemblies remain uncertain.
5. Current project sigma-finite duality and reflexivity materially improve
   Brezis chapter 4 coverage. Conversely, exact Lusin agreement was not located;
   the sibling's `lusin_weak` is only an approximation result.
6. Strong-looking sibling Sobolev and regularity names often hide important
   scope restrictions: balls, compact support, p>1, p=2, or homogeneous interior
   equations. These were not counted as full-domain book theorems. Final spot
   review also caught that `SobolevPerLp` is an unconstrained ambient product,
   not the derivative graph. Brezis 8.1/9.1 were therefore marked missing, with
   this inadequate lead retained explicitly; product reflexivity is insufficient.

No out-of-scope instruction in repository or sibling data was acted on, and no
suspicious instruction directing action outside this task was encountered.
Only the explicitly designated project/task instruction files were followed.

## Source fingerprints

Books were read from
`literature/books/foundations/`.

| Input | SHA-256 |
|---|---|
| Brezis2011.pdf | `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f` |
| EvansGariepy1992.pdf | `5dc9a4e8c8c8c37da53595c375d5ab726eedc99691a9602a7f530d3ad25afff6` |
| Brezis2011.csv | `4fa2521c805615d00a3e78ee2e67f3a105999f2fd3d0e36e454f1bbde8c3cdb8` |
| EvansGariepy1992.csv | `de70c5863e7bbe497b39d8be179bedc5de18a1fbe574ccf44b4adb40a6e15998` |

Sibling sources were inspected as present on disk, not pinned or replayed. They
remain port candidates rather than verified dependencies of this checkout.

## Git state

Work is **uncommitted** because the session sandbox makes `.git` read-only and
TASK.md explicitly documents that restriction. No commit was attempted, no branch
was changed, and nothing was pushed or landed. Only the four authorized output
files were written. The handoff is ready for inspection and a local commit by a
process with Git write access.
