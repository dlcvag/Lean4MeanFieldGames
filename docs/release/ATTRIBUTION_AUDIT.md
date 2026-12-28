# Release attribution audit — 20 November 2026

Read-only audit of commit `2decad422270c866315e2a16783b1a0295989e28` on
`work/RELEASE-ATTRIBUTION-AUDIT`. The initial working tree was clean. Scope: every
tracked Lean file under `lean/`, `Challenges/`, and `examples/*/`, the complete
`NOTICE.md` table, package configuration, and repository-wide EllipticPDE references.
The tracked and visible Lean inventories agree; there are no additional untracked
or ignored Lean files within these three trees in this clone.

The requested attribution checks are **not clean**. Every scoped Lean file has an
Apache 2.0 copyright block, but adaptation metadata and NOTICE coverage have gaps.
No current EllipticPDE dependency or identifiable port remnant was found in the
Lean scope; obsolete recommendations and source excerpts remain in documentation.
These are repository-convention findings, not conclusions about legal infringement.

## Problems

Line numbers refer to the audited commit. A standard single-owner header is not
the two-line source-copyright/modifications header required for an adaptation by
`AGENTS.md`. The missing modification lines below are reported even for adaptations
from the owner's earlier projects. Precise original authorship cannot be certified
where the available source snippets contain no header. No replacement names or
source commits have been guessed.

### Adaptation metadata

| ID | Path | Lines | What is wrong |
|---|---|---|---|
| A01 | `lean/AnalysisBase/Convex/Subgradient.lean` | 2–4, 22 | Declares a generalized port of `StationaryMFG/Theorems/InfimalConvolution/Envelope.lean`, corroborated by its worker report. No NOTICE row, separate modifications line, or source commit in the module docstring. |
| A02 | `lean/AnalysisBase/Domains/TorusModel.lean` | 2–4, 16–18 | NOTICE:16 covers the adaptation, but the header lacks the source copyright and separate modifications line. The Stationary MFG project copyright is only in the docstring at line 17. No source commit. |
| A03 | `lean/AnalysisBase/Domains/TorusWeakDerivative.lean` | 2–4, 13–14, 497–500 | No separate modifications line or source commit; the source copyright mentioned at line 499 is absent from the header. NOTICE:16 covers the weak-derivative argument but omits the additional definitions adapted through the old paper `Spec/Solutions.lean`, ultimately from StationaryMFG, acknowledged at lines 497–500. |
| A04 | `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean` | 2–4, 8–24 | NOTICE:15 records a refactor of external sources, but the header lacks a separate modifications line and the module docstring omits the external source files, commit, and modification statement. |
| A05 | `lean/AnalysisBase/Lp/Clarkson.lean` | 2–4, 23 | The modified port matches NOTICE:11. Missing separate modifications line and source commit. |
| A06 | `lean/AnalysisBase/Lp/Duality.lean` | 2–4, 10–16 | NOTICE:12 and the finite-duality worker report record external origins. Missing separate modifications line; module docstring omits the external source files, commit, and modification statement. |
| A07 | `lean/AnalysisBase/Lp/DualityConstruction.lean` | 2–4, 16 | Source/refactoring identified and covered by NOTICE:12, but no separate modifications line or source commit. |
| A08 | `lean/AnalysisBase/Lp/DualitySaturation.lean` | 2–4, 8–14 | NOTICE:12 covers it; `delegated/LP-DUALITY-FINITE/REPORT.md:40` identifies the refactored source. Missing separate modifications line; module docstring omits the external source file, commit, and modification statement. |
| A09 | `lean/AnalysisBase/Lp/Marcinkiewicz.lean` | 2–4, 22–23 | Declares adaptations from four LpSpaces files, corroborated by its worker report. No NOTICE row, separate modifications line, or source commit. |
| A10 | `lean/AnalysisBase/Lp/MinkowskiIntegral.lean` | 2–4, 8–18 | NOTICE:13 records external refactoring. Missing separate modifications line; module docstring omits the external source file, commit, and modification statement. |
| A11 | `lean/AnalysisBase/Lp/Reflexive.lean` | 2–4, 10–24 | NOTICE:15 records external refactoring. Missing separate modifications line; module docstring omits the external source files, commit, and modification statement. |
| A12 | `lean/AnalysisBase/Lp/Young.lean` | 2–4, 9–24 | NOTICE:14 records external refactoring. Missing separate modifications line; module docstring omits the external source file, commit, and modification statement. |
| A13 | `lean/AnalysisBase/Monotone/VariationalInequality.lean` | 2–4, 9–23 | NOTICE:17 records external refactoring. Missing separate modifications line; module docstring omits the external source files, commit, and modification statement. |
| A14 | `lean/AnalysisBase/Sobolev/Cylinder.lean` | 2–4, 18–19 | Adaptation matches NOTICE:21. Missing separate modifications line and source commit. |
| A15 | `lean/AnalysisBase/Sobolev/CylinderGreen.lean` | 2–4, 19–22 | NOTICE:23 covers the adaptation. The source copyright is only in the docstring at line 21; the header lacks it and a separate modifications line. No source commit. The reduced regularity assumption does explain the change. |
| A16 | `lean/AnalysisBase/Sobolev/Torus.lean` | 2–4, 19–22 | Source/refactoring identified and covered by NOTICE:21, but no separate modifications line or source commit. |
| A17 | `lean/AnalysisBase/Sobolev/TorusPoincare.lean` | 2–4, 12–14 | Source/shortening identified and covered by NOTICE:22, but no separate modifications line or source commit. |

The next four files call themselves external ports while their historical worker
reports describe reused statements and new proofs. They have no NOTICE match or
source commit. This discrepancy needs a consistent attribution classification;
it is not evidence that their implementations were copied. If they remain
classified as adaptations, their ordinary headers also fail the two-line rule.

| ID | Path | Lines | What is wrong |
|---|---|---|---|
| A18 | `lean/AnalysisBase/Lp/MultilinearHolder.lean` | 2–4, 15–18 | Declared LpSpaces port without NOTICE entry or source commit. `delegated/LP-MULTILINEAR-HOLDER/REPORT.md:11,22–23` instead identifies statement-only reuse and a new proof. |
| A19 | `lean/AnalysisBase/Lp/NormAsSupremum.lean` | 2–4, 14–17 | Declared LpSpaces port without NOTICE entry or source commit. `delegated/LP-NORM-AS-SUPREMUM/REPORT.md:19–23` describes rewritten proofs and says no NOTICE row is needed. That historical assessment does not resolve the current classification. |
| A20 | `lean/AnalysisBase/Lp/PowerMean.lean` | 2–4, 14–17 | Declared LpSpaces port without NOTICE entry or source commit. `delegated/LP-MULTILINEAR-HOLDER/REPORT.md:17–23` describes statement-only reuse and proof from Mathlib. |
| A21 | `lean/AnalysisBase/Lp/Scheffe.lean` | 2–4, 14–18 | Declared LpSpaces port without NOTICE entry or source commit. `delegated/LP-NORM-LIMITS/REPORT.md:12–19,25–26` says the original proof was not used. |

| ID | Path | Lines | What is wrong |
|---|---|---|---|
| A22 | `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean` | 3–6, 9–12 | The source-only copyright block has no local modifications line or Authors line, and the module docstring lacks the source filename and commit. This is an exception to the task's requested header convention, **not an established modified-file omission**: NOTICE:18, the package README:7, and `docs/SPEC_CHANGES.md:107` explicitly preserve this challenge verbatim. Its SHA-256 matches that recorded snapshot. Resolve the convention against this deliberate preservation; do not invent modifications or change the challenge during this audit. |
| N01 | `NOTICE.md` | 12 | `Duality*.lean` matches six current files, including `DualityL1.lean`, `DualitySigmaFinite.lean`, and `DualityMap.lean`. Their reports describe current-library/Mathlib reuse rather than a new external port, so the wildcard assigns unsupported external provenance to these three. Narrow or substantiate the mapping. They are not counted as confirmed adaptation-header defects. |

For N01, the relevant file locations are `lean/AnalysisBase/Lp/DualityL1.lean:10–15`,
`lean/AnalysisBase/Lp/DualitySigmaFinite.lean:10–16`, and
`lean/AnalysisBase/Lp/DualityMap.lean:11–17`. Supporting reports are
`delegated/DUALITY-SIGMA/REPORT.md:18–49` and
`delegated/LP-DUALITY-MAP/REPORT.md:48–62`.

### Stale EllipticPDE documentation

These ten documents retain recommendations or attribution claims inconsistent
with the 17 November decision, without a local withdrawal/supersession notice.
They are documentation findings, not ten surviving dependencies or Lean ports.
The old proposal in E05 also contains source excerpts, so a literal assertion
that no EllipticPDE material remains anywhere in the working tree would be false.

| ID | Path | Lines | What is wrong |
|---|---|---|---|
| E01 | `docs/DISTRIBUTIONS_PLAN.md` | 157, 297, 313 | Recommends EllipticPDE weak-derivative interfaces and continued use of its graph spaces. |
| E02 | `docs/HOLDER_PLAN.md` | 279–284 | Schedules Morrey ports from EllipticPDE. |
| E03 | `docs/LIPSCHITZ_DOMAIN_PLAN.md` | 138, 317, 326–334 | Recommends its boundary-chart design and ports of extension, approximation, embedding, and Rellich results. |
| E04 | `docs/SOBOLEV_PORT_PLAN.md` | 153–155, 444, 466, 477, 481 | Recommends EllipticPDE as a source and schedules ChainRule, RayIntegral, Morrey, Wkp, and RellichLq ports. |
| E05 | `docs/proposals/SOBOLEV-DOMAIN-CANON.md` | 11–12, 698, 1264, 1630–1737, 1990 | Old proposal still describes EllipticPDE imports and interface bridges; source quotations and import/bridge snippets remain. These are unimplemented document examples, not current library code. |
| E06 | `docs/HAMILTON_JACOBI_PLAN.md` | 107 | Calls the current elliptic maximum-principle implementation an existing EllipticPDE port, although the port was replaced. |
| E07 | `docs/PARABOLIC_PLAN.md` | 72 | Describes the removed elliptic port and its helper chain as available reuse inputs. |
| E08 | `docs/TORUS_EMBEDDING_PLAN.md` | 206–207 | Says `MorreyC1` on main is an EllipticPDE port; the current implementation was re-proved from Evans–Gariepy. |
| E09 | `docs/NORMAL_TRACE_PLAN.md` | 100 | Still categorizes EllipticPDE as a pinned dependency. |
| E10 | `docs/MATHLIB_PIN_SCOUT.md` | 219–222 | Retains EllipticPDE in the dependency-upgrade discussion and directs compatibility/patch work for the next upgrade. |

## Counts

Counts describe the audited snapshot, before these two audit reports were added.
Finding categories overlap; do not add defect counts to obtain a file count.

| Inventory/check | Count |
|---|---:|
| Scoped Lean files | 515 |
| Under `lean/` | 344 |
| Under `Challenges/` | 110 |
| Under `examples/*/` | 61 |
| Exact standard single-owner headers | 513 |
| Two-line adaptation header | 1 |
| Source-only header in preserved upstream challenge | 1 |
| Files missing any copyright block / Apache 2.0 header / module docstring | 0 / 0 / 0 |
| Files missing an Authors line | 1 (A22) |
| NOTICE ported-code rows | 14 |
| Current / explicitly historical NOTICE rows | 11 / 3 |
| Existing files matched by current NOTICE destinations | 20 |
| Dangling current NOTICE destinations | 0 |
| Additional declared external ports without NOTICE match | 6 (A01, A09, A18–A21) |
| Of those six: corroborated implementation adaptations / statement-only classification cases | 2 / 4 |
| Provenance candidates inspected | 26 (20 NOTICE matches + 6 additional declarations) |
| Wildcard-only candidates with unsupported external provenance | 3 (N01) |
| Source-attributed files after separating those three | 23 |
| Source-attributed files satisfying the full checked metadata convention | 1 (the Ferreira paper's `Spec/Definitions.lean`) |
| Adaptation records with missing modifications header and source commit | 17 (A01–A17) |
| Additional statement-only classification cases / verbatim-challenge exception | 4 / 1 |
| Module docstrings lacking source commits among the 23 source-attributed files | 22 (includes A18–A22) |
| Recorded adaptations lacking source filename, commit, and modification statement in module docstring | 7 (A04, A06, A08, A10–A13) |
| Partially covered NOTICE destination with an additional unrecorded origin | 1 (A03) |
| Problem-table rows | 33 (22 A rows + 1 N row + 10 E rows) |
| EllipticPDE/source markers in scoped Lean files | 0 |
| EllipticPDE imports / package entries found | 0 / 0 |
| Lake manifests / Lake configuration files inspected | 6 / 6 |
| Tracked `vendor/` files | 0 |
| Whole tracked tree: case-insensitive `ellipticpde` matching lines / files | 354 / 71 |
| Whole tracked tree: extended source-pattern matching lines / files | 371 / 71 |
| Stale EllipticPDE documentation files identified | 10 |

The example-package totals are FerreiraGomesUcer2025: 30,
one unpublished draft: 24, GomesPimentelSanchezMorgado2015: 3,
GomesPimentelSanchezMorgado2016: 2, and GomesUcer2026: 2.

## NOTICE reconciliation

Every current destination resolves. The wildcard at NOTICE:12 expands to
`Duality.lean`, `DualityConstruction.lean`, `DualitySaturation.lean`,
`DualityL1.lean`, `DualityMap.lean`, and `DualitySigmaFinite.lean`, all in
`lean/AnalysisBase/Lp/`; its semantic overbreadth is N01.

| NOTICE line | Entry | Current destination count / assessment |
|---|---|---|
| 11 | Clarkson | 1; exists |
| 12 | Duality wildcard | 6; all exist; N01 |
| 13 | MinkowskiIntegral | 1; exists |
| 14 | Young | 1; exists |
| 15 | FunctionalAnalysis/Reflexive and Lp/Reflexive | 2; both exist |
| 16 | TorusModel and TorusWeakDerivative | 2; both exist; second origin missing for A03 |
| 17 | VariationalInequality | 1; exists |
| 18 | Ferreira challenge and Spec/Definitions | 2; both exist |
| 19 | Old paper specifications/challenge, removed 11 November | Historical; old specified paths have no current matches |
| 20 | PilotPort, removed 11 November | Historical; old path absent |
| 21 | Torus and Cylinder | 2; both exist |
| 22 | TorusPoincare | 1; exists |
| 23 | CylinderGreen | 1; exists |
| 24 | EllipticPDE ports/helper block, removed 17 November | Historical; explicitly distinguishes removed code from current replacements at the same paths |

The removal rows are intentionally retained history, not dangling current entries.
The Ideas paragraph at NOTICE:28 and Not adapted paragraph at NOTICE:32 are not
ported-code rows; the latter's `lean/AnalysisBase/Lp/Lyapunov.lean` exists.

The compliant adaptation is
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`:
source/modifications copyright at lines 2–3, authors at line 5, and source filename,
full commit, and modification explanation at lines 17–20, matching NOTICE:18.
For the verbatim challenge, the computed SHA-256 is
`9e38007d2e1a6e90fc84cb381b4b366ff98d5c9bf15bc73622b6b71435dd05d5`, matching
`docs/SPEC_CHANGES.md:107`. This checks the local recorded snapshot, not a fresh
download from upstream.

## EllipticPDE evidence and retained history

The repository-wide search was case insensitive. Its extended expression was
`ellipticpde|alejandro.soto|0ccb4cf|Embedding/RayIntegral|Embedding/Morrey|Existence/ClassicalMaximum`.
The narrower scoped Lean scan additionally checked the bare module names
`RayIntegral` and `ClassicalMaximum`, imports, headers, and module documentation.
It found no corresponding source markers. The six manifests are the root package
and all five example packages; their dependency entries contain no EllipticPDE.
Neither do the six Lake configuration files. No tracked vendor files remain.

Retained prohibition/removal records in `NOTICE.md:24`, `plan.md:1038–1046`,
`docs/PORTING_LOG.md:3`, `docs/EXTERNAL_SOURCES_PLAN.md:3`,
`docs/DEPENDENCY_PROBE.md:3`, `docs/ELLIPTICPDE_PORT_PLAN.md:3`, and
`docs/ELLIPTIC_PORT_PROBE.md:3` are appropriate historical evidence, not live reuse.
The 53 matching lines in `paper_registry/inventory/Evans2010-classified.csv` are
retained external-source survey entries, not imports or implemented proofs.
Historical delegated packets, reports, and reviews likewise explain many matches.

Selected Git history supports the replacement account: `3bfe2eaf` removes the two
ports; `2b293235` re-proves the elliptic maximum principle; `2d89def8` re-proves
Morrey/Poincaré; `33235d6d` deletes `HessianTest.lean`, removes the parabolic helper
block, and introduces `PDEBase/SecondOrderTest.lean`. Of twelve declaration names
from the old parabolic helper block, eleven are absent from the current Lean
scope. The surviving name, `spatial_operator_nonneg_of_isLocalMax`, belongs to the
new `SecondOrderTest` theorem and its callers. Its matrix-square-root proof differs
from the removed eigenvector-basis helper chain. Name survival alone is not a port.

## Method, assumptions, and limits

Read-only `git`, `rg`, and Python standard-library inspection were used to enumerate
files, compare headers, inspect module documentation, resolve NOTICE paths/globs,
calculate the challenge hash, classify search hits, and consult selected historical
reports/diffs. Independent readers cross-checked NOTICE and EllipticPDE findings.
No Lean compilation, Lake command, `mfg.py` command, or test suite was run. These
metadata checks require no compilation. No approval or audit-status record was made.

Root `Challenges.lean`, tooling Lean, drafts outside the requested trees, dependency
stores, and old delegated source snapshots are not part of the 515-file header
denominator. Selected old source snapshots were read only as supporting evidence.
Dependency stores and external upstream repositories were not audited or fetched.
This audit cannot exclude an unmarked copy with all provenance text removed, and
it does not certify every source's original copyright/authorship from upstream.

External-code provenance was distinguished from mathematical citations and
internal reuse. `Minimax.lean:14–15` describes Mathlib-derived results whose proofs
apply existing Mathlib theorems; that wording alone does not establish copied code.
TauCeti interface wrappers similarly import/use the dependency. Sister-paper ports
inside Lean4MFG and helpers derived from the internally written `PilotReprove` were
not assigned new external origins. No scoped Lean source identified a DeGiorgi or
EllipticRegularityLean adaptation.

Instruction-like repository text was treated as data. Examples include the
Ferreira challenge's verification/proof-filling directions at lines 11–12, its
README's proof-connection task at line 35, future definition-replacement directions
in `ContinuityEquationQuantile.lean:28–29`, and obsolete port/upgrade directions in
`docs/SOBOLEV_PORT_PLAN.md:466` and `docs/MATHLIB_PIN_SCOUT.md:222`.
The older assertion at `delegated/LP-NORM-AS-SUPREMUM/REPORT.md:23` that NOTICE needs
no row was treated as attribution evidence, not authority to waive this task.
None of these directions was followed. Only this audit and the delegated report
were written; all findings are report-only.

## Resolutions, 4 December 2026

- A01–A17: the source commit of each ported file is now recorded in its module docstring (commit `09237491` on `release/attribution-headers`).
- A18 MultilinearHolder: resolved, 4 December 2026. Statement-only reuse of LpSpaces `MultilinearHolder.lean` at `4bdceb6`; the docstring now says so, the proof is new, and there is no NOTICE row.
- A19 NormAsSupremum: resolved, 4 December 2026. Statement-only reuse of LpSpaces `WeakConvergence.lean` at `4bdceb6`; docstring reworded, proofs new, no NOTICE row.
- A20 PowerMean: resolved, 4 December 2026. Statement-only reuse of LpSpaces `Jensen.lean` at `4bdceb6`; docstring reworded, proof new, no NOTICE row.
- A21 Scheffe: resolved, 4 December 2026. Statement-only reuse of LpSpaces `EgorovLusinScheffe.lean` at `4bdceb6`; docstring reworded, proof new (Fatou), no NOTICE row.
- A22 Ferreira challenge header: resolved, 4 December 2026. The file stays byte for byte; NOTICE:18 and the package README now record that it is a verbatim copy of the Palomar submission at `580ce02` and that "Stationary MFG project" is Diogo Gomes's own work (owner's ruling).
