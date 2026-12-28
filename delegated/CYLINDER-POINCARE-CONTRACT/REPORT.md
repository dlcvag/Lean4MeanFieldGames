# CYLINDER-POINCARE-CONTRACT report

Date: 10 November 2026. Agent: codex.

## Scope and deliverables

The first command was `git branch --show-current`, which returned
`work/CYLINDER-POINCARE-CONTRACT`. The working tree was initially clean. Read `AGENTS.md`,
the delegated task, the relevant plan rules, the proposal, the production proofs and
their specification definitions. Only the five permitted files were added.

Added two notes, each with JSON-valued front matter, `authored_by: ["codex"]`, the four
required sections, definition links in the Statement, and no task field or generated
status section:

- `vault/AnalysisBase/Sobolev/Cylinder-Spatial-Poincare-Wirtinger.md` describes
  `AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger`.
- `vault/AnalysisBase/Sobolev/Cylinder-Poincare-Wirtinger.md` describes
  `AnalysisBase.Sobolev.cylinder_poincare_wirtinger`.

Added `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean` with those two declarations,
their production namespaces and verbatim signatures, and `sorry` proofs. It imports
only `Mathlib` and `AnalysisBase.Spec.Sobolev.Cylinder`; it does not reach its solution.
Added the accompanying JSON configuration naming both targets and
`AnalysisBase.Sobolev.CylinderPoincare` as the solution module, with the standard three
permitted axioms. No proof or existing contract was changed. These are new challenge
files, so the trusted-layer guard's exception for additions applies; no out-of-scope
`docs/SPEC_CHANGES.md` edit was needed.

## Coverage and fidelity

Both requested results are proved in the module. Neither requested note was omitted,
and neither signature depends on an unavailable production-only definition. Both source
keys already exist in `bibliography/mfgv10_nn.bib`; no bibliography change is needed.

The module's other public lemmas remain auxiliary to this two-result packet and were
not given additional targets or notes:

- `ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv`
- `ae_hasWeakDeriv_of_hasWeakSpaceDeriv`
- `torus_poincare_power`
- `cylinder_spatial_poincare_power`
- `cylinder_time_mean_poincare`
- `cylinder_poincare_wirtinger_sharp`

These lemmas are proved, not missing results. In particular, the proposal also mentions
the stronger separated-coefficient estimate `cylinder_poincare_wirtinger_sharp`. Its
coefficients are explained in the full theorem's proof idea and Fidelity section, but
the note and challenge target only the requested grouped estimate. The identifier
`sharp` is not treated as an optimality claim.

The notes retain all real time horizons in the spatial result, including the trivial
zero-measure case `T ≤ 0`; the full result requires `T > 0`. Both include dimension zero,
the endpoint `p = 1`, and exclude `p = ∞`. The spatial result assumes no time derivative.
The full result uses the graph's value and derivative projections and imposes no endpoint
boundary condition. Slice integrability is asserted only almost everywhere. The finite
measure and `MemLp` hypotheses prevent unintended use of nonintegrable means; the full
theorem's positive horizon prevents degenerate division by zero. No false or unintendedly
vacuous nondegenerate statement was found.

The Fidelity sections distinguish the periodic cylinder, Haar probability in space,
unnormalized time measure, coordinate-norm sums, and explicit constants from the cited
Euclidean-domain estimates. Source checks used:

- Evans (2010), §5.8.1, Theorem 1, printed p. 290, checked in a
  [searchable reproduction](https://djvu.online/file/0lRTzc2Jm2Ibe). This verifies the
  bounded connected Euclidean domain with C1 boundary, the mean, and the unspecified
  full-gradient constant. Its OCR loses inequality bars, so the exact endpoint symbols
  were not independently verified visually. The notes do not make an Evans-specific
  endpoint claim.
- Brezis (2011), Comments on Chapter 9, 3(A), printed pp. 312–313, checked in the
  [book PDF](https://www.math.utoronto.ca/almut/Brezis.pdf#page=327). This is an unnumbered
  comment following §9.8, rather than a theorem within that section. Its exponent range
  includes infinity. Boundedness belongs to the surrounding discussion and is not
  repeated in the comment's opening sentence; the notes describe that context explicitly.

No source or proposal data encountered instructed an action outside this task.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.CylinderPoincare` passed. The two target
  `sorry` warnings are expected. Lake also emitted existing module-system style warnings
  and rebuilt the imported Spec/Interface dependencies, including their torus domain
  dependencies. No solution-module, whole-library or concurrent Lean build was run.
- A read-only Python check confirmed byte-for-byte signature agreement with production,
  two matching JSON targets, the required front-matter fields and sections, existing
  bibliography keys, resolved note links, and Lean lines at most 100 columns.
- The project's note parser, Statement validator and LaTeX converter accepted both notes.
  Temporary previews used the project book preamble and converter. Both statement pages
  compiled with pdfLaTeX, had no overfull/underfull boxes, and were rendered and visually
  inspected without clipping or broken formulas. Preview artifacts stayed outside the
  repository.
- An independent read-only draft review found no signature, mathematical, linking or
  scope mismatch. This was a drafting check, not a recorded fidelity approval.

No `mfg.py check`, `mfg.py refresh`, audit/approval command, ledger generation or book
generation was run. Full comparison, replay, coherence and landing gates remain for the
normal landing workflow, as required by the task packet. No push was performed.

## Commit status

The sandbox blocked `git add` with `Unable to create .../.git/index.lock: Operation not
permitted`. All five files remain uncommitted and unstaged on
`work/CYLINDER-POINCARE-CONTRACT`. No commit was created and no permission escalation
was attempted. The intended commit message is
`feat(sobolev): add cylinder Poincare contracts`, with trailer `Agent: codex`.
