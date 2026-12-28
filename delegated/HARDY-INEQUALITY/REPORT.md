# Report: `HARDY-INEQUALITY`

## Summary

Stated and proved Hardy's inequality for `n ≥ 3`, following Evans, *Partial Differential Equations*, second edition (2010), Section 5.8.4, Theorem 7 (printed p. 296; PDF p. 311), in both the sharp whole-space form for compactly supported `C¹` functions and the book's form on a closed ball `B(0, r)` for functions that are `C¹` on `B(0, r)`.

## Files Created

- `lean/AnalysisBase/Sobolev/HardyInequality.lean` (namespace `AnalysisBase.Sobolev`)
- `docs/proposals/HARDY-INEQUALITY.md`
- `delegated/HARDY-INEQUALITY/REPORT.md`

## What Was Stated and Proved

1. `AnalysisBase.Sobolev.hardy_inequality_compactSupport`:
   For `n ≥ 3` and `u : EuclideanSpace ℝ (Fin n) → ℝ` with `ContDiff ℝ 1 u` and `HasCompactSupport u`, `fun x => u x ^ 2 / ‖x‖ ^ 2` is integrable on `ℝⁿ` and
   `∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2`.
   Proved by regularizing `‖x‖²` to `‖x‖² + ε²` (`ε > 0`), integrating by parts via Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` against the smooth vector field `x / (‖x‖² + ε²)`, applying Young's inequality, and passing to the limit `ε = 1 / (k + 1) → 0` via monotone convergence (`lintegral_iSup`), which yields both integrability and the sharp constant simultaneously.

2. `AnalysisBase.Sobolev.hardy_inequality_closedBall`:
   For `n ≥ 3`, there exists `C > 0` (depending only on `n`) such that for every `r > 0` and every `u : EuclideanSpace ℝ (Fin n) → ℝ` satisfying `∀ x ∈ Metric.closedBall 0 r, ContDiffAt ℝ 1 u x`, `fun x => u x ^ 2 / ‖x‖ ^ 2` is integrable on `closedBall 0 r` and
   `∫ x in closedBall 0 r, u x ^ 2 / ‖x‖ ^ 2 ≤ C * ∫ x in closedBall 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2)`.
   Proved by multiplying `u` by a rescaled `ContDiffBump` cutoff `φ(x) = ψ(r⁻¹ • x)` equal to `1` on `closedBall 0 (r / 2)` with `tsupport φ ⊆ closedBall 0 (3 / 4 * r) ⊆ ball 0 r`, applying `hardy_inequality_compactSupport` to `v = φ * u`, and bounding the outer annulus `r / 2 < ‖x‖ ≤ r` by `4 u² / r²`.

## What Mathlib or the Library Already Had

- Searched `.lake/packages/mathlib` and `lean/` for Hardy's inequality. Neither Mathlib nor `lean/` contained Hardy's inequality (only the Hardy–Littlewood maximal inequality in `lean/AnalysisBase/Lp/MaximalFunction.lean`).
- Used Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`) and `ContDiffBump` (`Mathlib/Analysis/Calculus/BumpFunction/Basic.lean`).

## New Definitions

None. (Only a `private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)` is used internally.)

## What Is Left

Nothing. All requested results are stated and proved without `sorry`.

## Verification

- `lake build AnalysisBase.Sobolev.HardyInequality check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.Sobolev.HardyInequality`: `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11241 declarations in 470 modules)`, `check_axioms: OK (10402 declarations)`, `coherence: 462 notes, 0 problems`). Note that `status_edition` LaTeX build had a pre-existing failure in an unrelated file (`book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` Unicode `∞`).

## Uncertainties

None.
