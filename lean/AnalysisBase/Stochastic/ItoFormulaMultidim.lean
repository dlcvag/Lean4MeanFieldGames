/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaMultidimComponents
import AnalysisBase.Stochastic.ItoFormulaMultidimLocalization
import AnalysisBase.Stochastic.ItoFormulaMultidimRegularity
import AnalysisBase.Stochastic.ItoFormulaMultidimSupport

/-! # The general Itô formula

Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1: if `dX = u dt + v dB` is an
`n`-dimensional Itô process against an `m`-dimensional Brownian motion `B`, jointly measurable,
adapted and with almost every path continuous, and `g(t, x)` is a `C²` map from `[0, ∞) × ℝⁿ` into
`ℝᵖ`, then `Y(t) = g(t, X(t))` is the `p`-dimensional Itô process with
`dY_k = (∂ₜg_k + ∑ᵢ ∂ᵢg_k uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg_k ∑_l v_il v_jl) dt + ∑_l (∑ᵢ ∂ᵢg_k v_il) dB_l`.

The proof puts together the steps of the earlier files. For a real `g`, the formula holds when `g`
vanishes for large `‖x‖` (`ae_eq_ito_formula_multidim_of_support`), and then for every `g` by
cutting off in space (`ae_eq_ito_formula_multidim_of_forall_support`). For `g` with values in
`ℝᵖ`, it is applied to each component `g_k`, whose derivatives are the components of those of `g`
(`derivWithin_component`, `fderiv_component`, `fderiv_fderiv_component`), and the regularity of
the new drift and diffusion gives the Itô process (`isItoProcessMultidim_comp_of_ae_eq`).

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim`: the general Itô formula for a real `g`,
  in integral form.
* `AnalysisBase.Stochastic.isItoProcessMultidim_comp`: the general Itô formula. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The general Itô formula for a real function** (Øksendal, Theorem 4.2.1, in integral form):
let `B` be an `m`-dimensional Brownian motion for `ℱ`, jointly measurable and with almost every
path continuous, and let `X` be the `n`-dimensional Itô process `dX = u dt + v dB`, jointly
measurable, adapted to `ℱ` and with almost every path continuous. If `g(t, x)` is real and `C²` on
`[0, ∞) × ℝⁿ`, then almost surely
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl)(s, X_s) ds
  + ∑_l ∫_0^t ∑ᵢ ∂ᵢg(s, X_s) v_il dB_l`. -/
theorem ae_eq_ito_formula_multidim {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hX : IsItoProcessMultidim X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (t : ℝ≥0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω :=
  ae_eq_ito_formula_multidim_of_forall_support hB hX hXm hXa hXc
    (fun _ hg' _ hR t' ↦ ae_eq_ito_formula_multidim_of_support hB hBm hBc hX hXm hXa hXc hg' hR t')
    hg t

/-- **The general Itô formula** (Øksendal, Theorem 4.2.1): let `B` be an `m`-dimensional Brownian
motion for `ℱ`, jointly measurable and with almost every path continuous, and let `X` be the
`n`-dimensional Itô process `dX = u dt + v dB`, jointly measurable, adapted to `ℱ` and with almost
every path continuous. If `g(t, x)` is a `C²` map from `[0, ∞) × ℝⁿ` into `ℝᵖ`, then
`Y(t) = g(t, X(t))` is the `p`-dimensional Itô process with
`dY_k = (∂ₜg_k + ∑_i ∂ᵢg_k u_i + ½ ∑_{i,j} ∂ᵢⱼg_k ∑_l v_il v_jl) dt + ∑_l (∑_i ∂ᵢg_k v_il) dB_l`,
the derivatives of `g` taken at `(t, X(t))`. -/
theorem isItoProcessMultidim_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsItoProcessMultidim X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    IsItoProcessMultidim (fun t ω ↦ g t (X t ω))
      (fun k t ω ↦ derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t k +
        ∑ i, fderiv ℝ (g t) (X t ω) (EuclideanSpace.single i 1) k * u i t ω +
        (∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (g t) y (EuclideanSpace.single i 1)) (X t ω)
          (EuclideanSpace.single j 1) k * ∑ l, v i l t ω * v j l t ω) / 2)
      (fun k l t ω ↦ ∑ i, fderiv ℝ (g t) (X t ω) (EuclideanSpace.single i 1) k * v i l t ω)
      B ℱ P := by
  -- the formula for each component `g_k`, with its derivatives written as components
  have hae : ∀ k, ∀ t : ℝ≥0, (fun ω ↦ g t (X t ω) k) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) k +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s k +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) k * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (g s) y (EuclideanSpace.single i 1)) (X s ω)
          (EuclideanSpace.single j 1) k * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) k * v i l s ω) ω := by
    intro k t
    have e₀ : ∀ (s : ℝ≥0) x, derivWithin (fun r ↦ g r x k) (Set.Ici 0) s =
        derivWithin (fun r ↦ g r x) (Set.Ici 0) s k := fun s x ↦
      (derivWithin_component hg (NNReal.coe_nonneg s) x k).symm
    have e₁ : ∀ (s : ℝ≥0) x i, fderiv ℝ (fun y ↦ g s y k) x (EuclideanSpace.single i 1) =
        fderiv ℝ (g s) x (EuclideanSpace.single i 1) k := fun s x i ↦
      (fderiv_component hg (NNReal.coe_nonneg s) x _ k).symm
    have e₂ : ∀ (s : ℝ≥0) x i j,
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ g s y k) z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (g s) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) k := fun s x i j ↦
      (fderiv_fderiv_component hg (NNReal.coe_nonneg s) x i j k).symm
    have h := ae_eq_ito_formula_multidim hB hBm hBc hX hXm hXa hXc
      (g := fun s x ↦ g s x k) (contDiffOn_uncurry_component hg k) t
    simp only [e₂] at h
    simp only [e₀, e₁] at h
    exact h
  exact isItoProcessMultidim_comp_of_ae_eq hX hXm hXa hXc
    (G₀ := fun k s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s k)
    (G₁ := fun k i s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1) k)
    (G₂ := fun k i j s x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (g s) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) k)
    (continuousOn_partialTime_component hg) (continuousOn_partialSpace_component hg)
    (continuousOn_partialSpace2_component hg) (Y := fun t ω ↦ g t (X t ω)) hae

end AnalysisBase.Stochastic
