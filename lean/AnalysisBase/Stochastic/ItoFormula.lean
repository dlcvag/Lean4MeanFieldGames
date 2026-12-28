/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ElementaryApproxL1
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoFormulaApproxLimit
import AnalysisBase.Stochastic.ItoFormulaElementary
import AnalysisBase.Stochastic.ItoFormulaLocalization

/-! # The one-dimensional Itô formula

Øksendal, *Stochastic Differential Equations*, Theorem 4.1.2, in the form (4.1.9): if `X` is the
Itô process `dX_t = u dt + v dB_t`, jointly measurable, adapted and with almost every path
continuous, and `g(t, x)` is `C²` on `[0, ∞) × ℝ`, then `Y_t = g(t, X_t)` is the Itô process
`dY_t = (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²)(t, X_t) dt + ∂ₓg(t, X_t) v_t dB_t`.

The proof puts together the steps of the earlier files. Four of the five conditions on `Y` are
regularity (`isItoProcess_comp_of_ae_eq`). For the fifth, (4.1.3):
- if `g` vanishes for large `|x|`, approximate `u` in `L¹` and `v` in `L²` by elementary processes
  (`exists_elementary_tendsto_lintegral_abs_sub`, `exists_elementary_tendsto_lintegral_sq_sub`);
- the Itô processes with these elementary coefficients satisfy the formula
  (`ae_eq_ito_formula_of_elementary`) and converge to `X` at each time
  (`tendstoInMeasure_elementaryItoProcess`), so the formula passes to the limit
  (`ae_eq_ito_formula_of_approx`);
- a general `g` is cut off in space, path by path (`ae_eq_ito_formula_of_forall_support`).

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_of_support`: (4.1.3) for `g` vanishing for large
  `|x|`.
* `AnalysisBase.Stochastic.isItoProcess_comp`: the Itô formula. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Itô formula for `g` vanishing for large `|x|`** (Øksendal, proof of Theorem 4.1.2): under
the hypotheses of the Itô formula, if moreover `g` vanishes for `|x| ≥ R`, then almost surely
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²)(s, X_s) ds +
∫_0^t ∂ₓg(s, X_s) v_s dB_s`. -/
theorem ae_eq_ito_formula_of_support {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hX : IsItoProcess X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) (t : ℝ≥0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_abs_sub (S := 0) (T := t)
    hX.measurable_drift hX.adapted_drift
    (by filter_upwards [hX.ae_lintegral_drift_lt_top] with ω hω using hω t)
  obtain ⟨ψ, hψ⟩ := exists_elementary_tendsto_lintegral_sq_sub (S := 0) (T := t)
    (hX.mem_itoClassW t).1 (hX.mem_itoClassW t).2.1 (hX.mem_itoClassW t).2.2
  have hX0 : Measurable (X 0) := (hXa 0).mono (ℱ.le 0) le_rfl
  exact ae_eq_ito_formula_of_approx hB hX hXm hXa hXc hg hgR
    (Y := fun k ↦ elementaryItoProcess B (X 0) (φ k) (ψ k))
    (U := fun k s ω ↦ (φ k).sum fun γ c ↦ c * γ.process s ω)
    (V := fun k s ω ↦ (ψ k).sum fun γ c ↦ c * γ.process s ω)
    (fun k ↦ measurable_elementaryItoProcess hX0 hBm (φ k) (ψ k))
    (fun k ↦ adapted_elementaryItoProcess (hXa 0) hB.adapted (φ k) (ψ k))
    (fun k ↦ measurable_uncurry_sum_process (φ k))
    (fun k ↦ sum_process_mem_itoClassW (ψ k) 0 t)
    (fun s hs ↦ tendstoInMeasure_elementaryItoProcess hB hX hφ hψ hs) hφ hψ
    (fun k ↦ ae_eq_ito_formula_of_elementary hB hBm hBc (hXa 0) (φ k) (ψ k) hg hgR)

/-- **The one-dimensional Itô formula** (Øksendal, Theorem 4.1.2, in the form (4.1.9)): let `B` be a
real Brownian motion for `ℱ`, jointly measurable and with almost every path continuous, and let
`X` be the Itô process `dX_t = u dt + v dB_t`, jointly measurable, adapted to `ℱ` and with almost
every path continuous. If `g(t, x)` is twice continuously differentiable on `[0, ∞) × ℝ`, then
`Y_t = g(t, X_t)` is the Itô process
`dY_t = (∂ₜg(t, X_t) + ∂ₓg(t, X_t) u_t + ½ ∂ₓₓg(t, X_t) v_t²) dt + ∂ₓg(t, X_t) v_t dB_t`. -/
theorem isItoProcess_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsItoProcess X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    IsItoProcess (fun t ω ↦ g t (X t ω))
      (fun t ω ↦ derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t +
        deriv (g t) (X t ω) * u t ω + deriv (deriv (g t)) (X t ω) * v t ω ^ 2 / 2)
      (fun t ω ↦ deriv (g t) (X t ω) * v t ω) B ℱ P := by
  have hae := fun t : ℝ≥0 ↦ ae_eq_ito_formula_of_forall_support hB hX hXm hXa hXc
    (fun g' hg' R hR t' ↦ ae_eq_ito_formula_of_support hB hBm hBc hX hXm hXa hXc hg' hR t') hg t
  exact isItoProcess_comp_of_ae_eq (G₀ := fun t x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) t)
    (G₁ := fun t x ↦ deriv (g t) x) (G₂ := fun t x ↦ deriv (deriv (g t)) x) hX hXm hXa hXc
    (continuousOn_partialTime hg) (continuousOn_partialSpace hg) (continuousOn_partialSpace2 hg)
    hae

end AnalysisBase.Stochastic
