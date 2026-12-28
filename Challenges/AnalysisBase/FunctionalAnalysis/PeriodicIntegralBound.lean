/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: a quantitative ergodic bound for nonnegative periodic functions

Targets from `AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`, for Lemma 6.24
(`lem:class-ineq`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 1308–1313). Each statement is the proved one, with `sorry` for
its proof.
-/

namespace AnalysisBase.FunctionalAnalysis

open MeasureTheory intervalIntegral

/-- General-period (`T > 0`) version of **Lemma 6.24** (`lem:class-ineq`, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-convextorus.tex`,
lines 1308–1313, proof lines 1320–1328):

For a continuous, nonnegative, `T`-periodic function `f : ℝ → ℝ` with `T > 0` and any `L > 0`,
the integral of `f` over `[0, L]` differs from `(L / T)` times the integral over `[0, T]` by
at most the integral over `[0, T]`. -/
theorem periodic_intervalIntegral_sub_mean_abs_le
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hf_nonneg : ∀ x, 0 ≤ f x) {L : ℝ} (hL : 0 < L) :
    |(∫ y in (0 : ℝ)..L, f y) - (L / T) * ∫ y in (0 : ℝ)..T, f y| ≤ ∫ y in (0 : ℝ)..T, f y := by
  sorry

/-- **Lemma 6.24** (`lem:class-ineq`, Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, lines 1308–1313, proof lines 1320–1328):

If `f : ℝ → ℝ` is continuous, nonnegative, and `1`-periodic (representing `f ∈ C(𝕋, [0, ∞))`),
and `L > 0`, then
`|(∫ y in 0..L, f y) - L * ∫ y in 0..1, f y| ≤ ∫ y in 0..1, f y`. -/
theorem periodic_one_intervalIntegral_sub_mean_abs_le
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1)
    (hf_nonneg : ∀ x, 0 ≤ f x) {L : ℝ} (hL : 0 < L) :
    |(∫ y in (0 : ℝ)..L, f y) - L * ∫ y in (0 : ℝ)..1, f y| ≤ ∫ y in (0 : ℝ)..1, f y := by
  sorry

end AnalysisBase.FunctionalAnalysis
