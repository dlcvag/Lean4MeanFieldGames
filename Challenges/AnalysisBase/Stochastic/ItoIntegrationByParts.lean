/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Challenge: integration by parts for the Itô integral (Øksendal, Theorem 4.1.5)

Target statement for Øksendal, *Stochastic Differential Equations*, Theorem 4.1.5: if `f(s, ω)` is
continuous and of bounded variation in `s ∈ [0, t]` for almost every `ω`, then
`∫_0^t f(s) dB_s = f(t) B_t - ∫_0^t B_s df_s`.

* `B` is a real Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`) with almost every path
  continuous: the book takes `B` to be a continuous version (its convention after Theorem 2.2.3).
* `f` is jointly measurable and adapted to `ℱ`, so that its Itô integral is that of the class
  `W(0, t)` (Section 3.3); the book is silent on this, and uses it.
* `∫_0^t B_s df_s` is the Riemann–Stieltjes integral, path by path: the common limit `L` of the
  sums `∑_j B(σ_j) (f(τ_{j+1}) - f(τ_j))` along every sequence of tagged partitions
  `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t`, `σ_j ∈ [τ_j, τ_{j+1}]`, whose mesh tends to `0`. That it exists is
  part of the conclusion.
* The book's formula has no term `f(0) B_0`, since `B_0 = 0` almost surely.

* `AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Integration by parts for the Itô integral** (Øksendal, Theorem 4.1.5): let `B` be a real
Brownian motion for `ℱ` with almost every path continuous, and let `f(s, ω)` be jointly
measurable, adapted to `ℱ`, and, for almost every `ω`, continuous and of bounded variation in
`s ∈ [0, t]`. Then for almost every `ω` the Riemann–Stieltjes integral `L = ∫_0^t B_s df_s` exists,
as the common limit of the sums `∑_j B(σ_j) (f(τ_{j+1}) - f(τ_j))` along tagged partitions of
`[0, t]` whose mesh tends to `0`, and `∫_0^t f(s) dB_s = f(t) B_t - L`. -/
theorem itoIntegralW_eq_mul_sub_riemannStieltjes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B f : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω)
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) {t : ℝ≥0}
    (hfc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Set.Icc 0 t))
    (hfv : ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ f s ω) (Set.Icc 0 t)) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      (∀ (K : ℕ → ℕ) (τ σ : ℕ → ℕ → ℝ≥0), (∀ N, Monotone (τ N)) → (∀ N, τ N 0 = 0) →
        (∀ N, τ N (K N) = t) → (∀ N, ∀ j < K N, σ N j ∈ Set.Icc (τ N j) (τ N (j + 1))) →
        Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
          (𝓝 0) →
        Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
          B (σ N j) ω * (f (τ N (j + 1)) ω - f (τ N j) ω)) atTop (𝓝 L)) ∧
      itoIntegralW B ℱ P 0 t f ω = f t ω * B t ω - L := by
  sorry

end AnalysisBase.Stochastic
