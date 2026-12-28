# Report for ABGU-LAGRANGIAN-PROPERTIES

## Summary

Transferred `AnalysisBase.Convex.LegendreParameter`, `AnalysisBase.Convex.LegendreParameterRegularity` (from `ABGU-LEGENDRE-PARAMETER`), and `AnalysisBase.Convex.Perspective` (from `ABGU-PERSPECTIVE-FUNCTION`) to the paper's definitions `lagrangian`, `DvL`, `perspective`, `Fj`, and `Fm` under `HypothesisH H DpH` for Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games* (Remark 2.1, `rem:Lagrangian`, lines 424–446; Lemma 2.2, `lem:pers-mu`, lines 449–461; `non-sing pers func`, lines 326–330; remark after Definition 1.4, lines 393–398; pointwise monotonicity, lines 640–652 and 1119–1134).

Files created:
- `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Lagrangian.lean` (namespace `RankingMFPChallenge`)
- `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Perspective.lean` (namespace `RankingMFPChallenge`)
- `delegated/ABGU-LAGRANGIAN-PROPERTIES/PROPOSAL.md` records every theorem name, readable statement, and exact Lean signature.

## What Was Stated and Proved

### `Lagrangian.lean`
1. `lagrangian_attainment_unique` — boundedness above of the range, unique maximizer `DpH x p = -v`, and attainment of `lagrangian H x v`.
2. `contDiff_lagrangian_v` & `lagrangian_hasDerivAt` — `ContDiff ℝ 1 (lagrangian H x)` and `HasDerivAt (lagrangian H x) (DvL H x v) v`.
3. `DpH_neg_DvL`, `H_neg_DvL`, `DvL_neg_DpH` — the three Legendre duality identities (`compos D_{v}L and D_{p}H`, lines 432–436, and line 588).
4. `lagrangian_strictConvexOn` & `lagrangian_strict_tangent_lt` — strict convexity and strict supporting-tangent inequality.
5. `contDiffOn_lagrangian` & `contDiffOn_DvL` — joint `C¹` regularity on `[0, 1] × ℝ`.

### `Perspective.lean`
6. `perspective_eq_mul_lagrangian` — `perspective H x j m = m * lagrangian H x (j / m)` for `m > 0` (`non-sing pers func`, lines 326–330).
7. `hasFDerivAt_perspective_paper`, `contDiffOn_Fj`, `contDiffOn_Fm`, `contDiffOn_perspective`, `convexOn_perspective_paper` — partial and Fréchet derivatives (`eq:pers-derivatives`), joint `C¹` regularity on `[0, 1] × ℝ × (0, ∞)`, and joint convexity on `ℝ × (0, ∞)` (Remark 2.1, lines 438–446).
8. `perspective_euler_paper`, `perspective_tangent_le_paper`, `perspective_tangent_eq_iff_paper` — Euler identity, Lemma 2.2 (`lem:pers-mu`, lines 449–461), and its equality characterization `j / m = j₀ / m₀`.
9. `perspective_monotone_nonneg_paper` & `perspective_monotone_eq_zero_iff_paper` — pointwise monotonicity of `(Fj, Fm)` and its equality characterization `j₁ / m₁ = j₂ / m₂`.
10. `Fm_zero_j` & `Fj_zero_j` — `Fm H x 0 m = lagrangian H x 0` and `Fj H x 0 m = DvL H x 0` (remark after Definition 1.4, lines 393–398).

## Library Reuse

All mathematical content was reused directly by name from the library packets on `main`:
- `AnalysisBase.Convex.paramLegendre_attainment_unique`
- `AnalysisBase.Convex.paramLegendre_hasDerivAt_and_duality`
- `AnalysisBase.Convex.paramLegendre_strictConvexOn`
- `AnalysisBase.Convex.contDiffOn_paramLegendre`
- `AnalysisBase.Convex.contDiffOn_paramLegendre_deriv`
- `AnalysisBase.Convex.perspective_legendre_eq`
- `AnalysisBase.Convex.hasFDerivAt_perspective`
- `AnalysisBase.Convex.convexOn_perspective`
- `AnalysisBase.Convex.perspective_euler`
- `AnalysisBase.Convex.perspective_tangent_le`
- `AnalysisBase.Convex.perspective_tangent_eq_iff`
- `AnalysisBase.Convex.perspective_monotone_nonneg`
- `AnalysisBase.Convex.perspective_monotone_eq_zero_iff`

Nothing was re-proved from scratch.

## New Definitions

None. No new definitions or structures were introduced.

## Nothing Left Unproved

All 10 requested groups of results are proved with zero `sorry`, zero new axioms, and zero linter warnings.

## Verification

- `cd examples/AlmadehBakaryanGomesUcer2026 && lake build`: **PASSED** (`Build completed successfully (9057 jobs).`, zero warnings on `Lagrangian.lean` and `Perspective.lean` other than the standard Mathlib `module` notice).
- `python3 tools/mfg.py check` (from repository root): **PASSED** (exit code 0):
  - `check_replay: OK (11368 declarations in 473 modules), in 87 s`
  - `check_axioms: OK (10529 declarations)`
  - Both `book_of_results.pdf` and `status_edition.pdf` built cleanly
  - `coherence: 549 notes, 0 problems`
