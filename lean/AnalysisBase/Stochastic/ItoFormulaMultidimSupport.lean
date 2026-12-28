/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ElementaryApproxL1
import AnalysisBase.Stochastic.ItoFormulaMultidimApprox
import AnalysisBase.Stochastic.ItoFormulaMultidimApproxLimit
import AnalysisBase.Stochastic.ItoFormulaMultidimConvergence
import AnalysisBase.Stochastic.ItoFormulaMultidimElementary

/-! # The general Itô formula for `g` vanishing for large `‖x‖`

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1, for `g` of class `C²` on
`[0, ∞) × ℝⁿ` that vanishes for `‖x‖ ≥ R`. The proof puts together the steps of the earlier files:
- approximate each drift `u_i` in `L¹` and each integrand `v_il` in `L²` by elementary processes
  (`exists_elementary_tendsto_lintegral_abs_sub`, `exists_elementary_tendsto_lintegral_sq_sub`);
- the Itô processes with these elementary coefficients satisfy the formula
  (`ae_eq_ito_formula_multidim_of_elementary`) and converge to `X` at each time
  (`tendstoInMeasure_elementaryItoProcessMultidim`, `tendstoInMeasure_euclidean_of_forall_coord`),
  so the formula passes to the limit (`ae_eq_ito_formula_multidim_of_approx`).

This is the `n`-dimensional analogue of `AnalysisBase.Stochastic.ae_eq_ito_formula_of_support`.

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim_of_support`: the general Itô formula for `g`
  vanishing for large `‖x‖`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The general Itô formula for `g` vanishing for large `‖x‖`** (Øksendal, proof of
Theorem 4.2.1): under the hypotheses of the general Itô formula, if moreover `g` vanishes for
`‖x‖ ≥ R`, then almost surely
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl)(s, X_s) ds
  + ∑_l ∫_0^t ∑ᵢ ∂ᵢg(s, X_s) v_il dB_l`. -/
theorem ae_eq_ito_formula_multidim_of_support {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hX : IsItoProcessMultidim X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) (t : ℝ≥0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  choose φ hφ using fun i ↦ exists_elementary_tendsto_lintegral_abs_sub (S := 0) (T := t)
    (hX.measurable_drift i) (hX.adapted_drift i)
    (by filter_upwards [hX.ae_lintegral_drift_lt_top i] with ω hω using hω t)
  choose ψ hψ using fun i l ↦ exists_elementary_tendsto_lintegral_sq_sub (S := 0) (T := t)
    (hX.mem_itoClassW i l t).1 (hX.mem_itoClassW i l t).2.1 (hX.mem_itoClassW i l t).2.2
  have hX0 : Measurable (X 0) := (hXa 0).mono (ℱ.le 0) le_rfl
  exact ae_eq_ito_formula_multidim_of_approx hB hX hXm hXa hXc hg hgR
    (Y := fun k ↦ elementaryItoProcessMultidim B (X 0) (fun i ↦ φ i k) (fun i l ↦ ψ i l k))
    (U := fun k i s ω ↦ (φ i k).sum fun γ c ↦ c * γ.process s ω)
    (V := fun k i l s ω ↦ (ψ i l k).sum fun γ c ↦ c * γ.process s ω)
    (fun k ↦ measurable_elementaryItoProcessMultidim hX0 hBm _ _)
    (fun k ↦ adapted_elementaryItoProcessMultidim (hXa 0) hB.adapted _ _)
    (fun k i ↦ measurable_uncurry_sum_process (φ i k))
    (fun k i l ↦ sum_process_mem_itoClassW (ψ i l k) 0 t)
    (fun s hs ↦ tendstoInMeasure_euclidean_of_forall_coord fun i ↦
      tendstoInMeasure_elementaryItoProcessMultidim hB hX (φ := fun k i ↦ φ i k)
        (ψ := fun k i l ↦ ψ i l k) (fun i ↦ hφ i) (fun i l ↦ hψ i l) hs i)
    (fun i ↦ hφ i) (fun i l ↦ hψ i l)
    (fun k ↦ ae_eq_ito_formula_multidim_of_elementary hB hBm hBc (hXa 0)
      (fun i ↦ φ i k) (fun i l ↦ ψ i l k) hg hgR)

end AnalysisBase.Stochastic
