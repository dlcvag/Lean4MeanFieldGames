/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaIncrements
import AnalysisBase.Stochastic.ItoFormulaLimits

/-!
# The Itô formula for processes with exact increments along partitions

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2, for processes whose
increments along a sequence of partitions of `[0, t]` with mesh tending to `0` are given exactly:
`X_{τ_{j+1}} - X_{τ_j} = ∫_{τ_j}^{τ_{j+1}} u ds + v(τ_j) (B_{τ_{j+1}} - B_{τ_j})`, with `v` bounded,
adapted and constant on each cell, and `g` of class `C²` on `[0, ∞) × ℝ` vanishing for `|x| ≥ R`.
This is the book's case of elementary `v`, where the Taylor expansion (4.1.10)–(4.1.13) is carried
out. The drift `u` may be any jointly measurable process with `∫_0^t |u| ds < ∞` almost surely.

It combines `ae_eq_ito_formula_of_increments_of_limits`, which takes the limits in probability as
hypotheses, with those limits: `tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh` (Øksendal (4.1.13))
and `tendstoInMeasure_sum_mul_inc_itoIntegralW` (the left-point sums tend to the W-integral).

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_of_increments`: almost surely,
  `g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²)(s, X_s) ds + ∫_0^t ∂ₓg(s, X_s) v_s dB_s`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- **The Itô formula along exact increments** (Øksendal, proof of Theorem 4.1.2): let `B` be a
real Brownian motion for `ℱ` with almost every path continuous, and let `τ_N` be partitions of
`[0, t]` whose mesh tends to `0`. Let `X` be jointly measurable, adapted and with almost every path
continuous, `u` jointly measurable with `∫_0^t |u| ds < ∞` almost surely, and `v` jointly
measurable, adapted, bounded and constant on each cell `[τ_{N,j}, τ_{N,j+1})`, and assume that
almost surely `X_{τ_{j+1}} - X_{τ_j} = ∫_{τ_j}^{τ_{j+1}} u ds + v(τ_j) (B_{τ_{j+1}} - B_{τ_j})` for
every cell. If `g` is `C²` on `[0, ∞) × ℝ` and vanishes for `|x| ≥ R`, then almost surely
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²)(s, X_s) ds +
∫_0^t ∂ₓg(s, X_s) v_s dB_s`. -/
theorem ae_eq_ito_formula_of_increments (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {X u v : ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω) (hum : Measurable (Function.uncurry u))
    (hu : ∀ᵐ ω ∂P, ∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t) < ∞)
    (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) {M : ℝ}
    (hvM : ∀ s ω, |v s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j))
    (hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, X (τ N (j + 1)) ω - X (τ N j) ω =
      ∫ s, u s ω ∂(timeVolume (τ N j) (τ N (j + 1))) +
        v (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω := by
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support hg hgR t
  have hG := continuousOn_partialSpace hg
  refine ae_eq_ito_formula_of_increments_of_limits hBc hτ hτ0 hτK hmesh hXa hXc hum hu hvm hva
    hvM hvτ hΔ hg hgR
    (fun a ham C hab ↦ tendstoInMeasure_sum_mul_sq_inc_sub_of_mesh hB hτ hτ0 hτK hmesh a ham C hab)
    ?_
  exact tendstoInMeasure_sum_mul_inc_itoIntegralW (h := fun s ω ↦ deriv (g s) (X s ω)) hB hτ hτ0
    hτK hmesh (measurable_uncurry_comp_of_continuousOn (G := fun s x ↦ deriv (g s) x) hG hXm)
    (adapted_comp_of_continuousOn (G := fun s x ↦ deriv (g s) x) hG hXa)
    (by
      filter_upwards [hXc] with ω hω
      exact (continuous_comp_path (G := fun s x ↦ deriv (g s) x) hG hω).continuousOn)
    (D := D) (fun s ω hs ↦ (hD s (X s ω) (NNReal.coe_nonneg s)
      (NNReal.coe_le_coe.mpr hs)).2.1) hvm hva hvM hvτ

end AnalysisBase.Stochastic
