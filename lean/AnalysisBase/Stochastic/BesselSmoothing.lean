/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaMultidim
import AnalysisBase.Stochastic.ItoProcessMultidimBrownian

/-! # Itô's formula for the smoothed norm of a Brownian motion

Øksendal, *Stochastic Differential Equations*, Example 4.2.2, takes `g(x) = |x|`, which is not
`C²` at the origin. Its proof here smooths `|x|` as `g_δ(x) = √(|x|² + δ²)` with `δ > 0`, which is
smooth on `ℝⁿ`, with `∂ᵢg_δ = xᵢ / g_δ` and `∂ᵢⱼg_δ = δᵢⱼ / g_δ - xᵢ xⱼ / g_δ³`, so that
`½ Δg_δ = (n - 1) / (2 g_δ) + δ² / (2 g_δ³)`. This file applies the general Itô formula
(`ae_eq_ito_formula_multidim`) to `g_δ` and the Itô process `dB = 0 dt + I dB`
(`isItoProcessMultidim_self`).

## Main results

* `AnalysisBase.Stochastic.contDiff_sqrt_norm_sq_add_sq`: `g_δ` is `C²`.
* `AnalysisBase.Stochastic.fderiv_sqrt_norm_sq_add_sq_single`: `∂ᵢg_δ(x) = xᵢ / g_δ(x)`.
* `AnalysisBase.Stochastic.fderiv_fderiv_sqrt_norm_sq_add_sq_single`:
  `∂ᵢⱼg_δ(x) = δᵢⱼ / g_δ(x) - xᵢ xⱼ / g_δ(x)³`.
* `AnalysisBase.Stochastic.ae_eq_sqrt_norm_sq_add_sq`: Itô's formula for `g_δ(B_t)`,
  `g_δ(B_t) = g_δ(B_0) + ∫_0^t ((n - 1) / (2 g_δ(B_s)) + δ² / (2 g_δ(B_s)³)) ds
    + ∑_l ∫_0^t B_l / g_δ(B) dB_l` almost surely. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {n : ℕ} {δ : ℝ}

/-- The smoothed norm `√(‖x‖² + δ²)` is `C²` on `ℝⁿ` for `δ > 0`. -/
theorem contDiff_sqrt_norm_sq_add_sq (hδ : 0 < δ) :
    ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin n) ↦ √(‖x‖ ^ 2 + δ ^ 2) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x ↦ by positivity

/-- The derivative of the smoothed norm `√(‖x‖² + δ²)`. -/
theorem hasFDerivAt_sqrt_norm_sq_add_sq (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + δ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2 + δ ^ 2))) • (2 • innerSL ℝ x)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (δ ^ 2)).sqrt (by positivity)

/-- The partial derivatives of the smoothed norm: `∂ᵢ √(‖x‖² + δ²) = xᵢ / √(‖x‖² + δ²)`. -/
theorem fderiv_sqrt_norm_sq_add_sq_single (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + δ ^ 2)) x
        (EuclideanSpace.single i 1) = x i / √(‖x‖ ^ 2 + δ ^ 2) := by
  have hpos : 0 < √(‖x‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [(hasFDerivAt_sqrt_norm_sq_add_sq hδ x).fderiv]
  simp [EuclideanSpace.inner_single_right]
  field_simp

/-- The second partial derivatives of the smoothed norm:
`∂ⱼ∂ᵢ √(‖x‖² + δ²) = δᵢⱼ / √(‖x‖² + δ²) - xᵢ xⱼ / √(‖x‖² + δ²)³`. -/
theorem fderiv_fderiv_sqrt_norm_sq_add_sq_single (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + δ ^ 2)) z
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
      (if i = j then 1 else 0) / √(‖x‖ ^ 2 + δ ^ 2) - x i * x j / √(‖x‖ ^ 2 + δ ^ 2) ^ 3 := by
  have hfun : (fun z ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + δ ^ 2)) z
      (EuclideanSpace.single i 1)) = fun z ↦ z i * (√(‖z‖ ^ 2 + δ ^ 2))⁻¹ := by
    funext z
    rw [fderiv_sqrt_norm_sq_add_sq_single hδ z i, div_eq_mul_inv]
  have hpos : 0 < √(‖x‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hinv := (hasFDerivAt_inv hpos.ne').comp x (hasFDerivAt_sqrt_norm_sq_add_sq hδ x)
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * (√(‖z‖ ^ 2 + δ ^ 2))⁻¹) _ x :=
    hproj.fun_mul hinv
  rw [hfun, h.fderiv]
  have hsq : √(‖x‖ ^ 2 + δ ^ 2) ^ 2 = ‖x‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  simp [EuclideanSpace.inner_single_right]
  split_ifs with hij
  · subst hij
    field_simp
    ring
  · field_simp
    ring

/-- The drift of Itô's formula for the smoothed norm along a Brownian motion, whose diffusion is
the identity matrix: `½ ∑ᵢ ∂ᵢᵢ g_δ = (n - 1) / (2 g_δ) + δ² / (2 g_δ³)`. -/
theorem sum_fderiv_fderiv_sqrt_norm_sq_add_sq (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        √(‖y‖ ^ 2 + δ ^ 2)) z (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) *
        ∑ l : Fin n, (if i = l then (1 : ℝ) else 0) * (if j = l then 1 else 0)) / 2 =
      ((n : ℝ) - 1) / (2 * √(‖x‖ ^ 2 + δ ^ 2)) + δ ^ 2 / (2 * √(‖x‖ ^ 2 + δ ^ 2) ^ 3) := by
  set g := √(‖x‖ ^ 2 + δ ^ 2) with hg_def
  have hpos : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hsq : g ^ 2 = ‖x‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiag : ∀ i j : Fin n,
      ∑ l : Fin n, (if i = l then (1 : ℝ) else 0) * (if j = l then 1 else 0) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hinner : ∀ i : Fin n, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + δ ^ 2)) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) *
        ∑ l : Fin n, (if i = l then (1 : ℝ) else 0) * (if j = l then 1 else 0) =
      1 / g - x i * x i / g ^ 3 := by
    intro i
    simp only [hdiag]
    simp only [fderiv_fderiv_sqrt_norm_sq_add_sq_single hδ, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [hg_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  have hnorm : ∑ i, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  rw [hnorm]
  have hx : ‖x‖ ^ 2 = g ^ 2 - δ ^ 2 := by linarith
  rw [hx]
  field_simp
  ring

/-- **Itô's formula for the smoothed norm of a Brownian motion** (groundwork for Øksendal,
Example 4.2.2): for an `n`-dimensional Brownian motion `B` for `ℱ`, jointly measurable with almost
every path continuous, and `δ > 0`, almost surely
`√(|B_t|² + δ²) = √(|B_0|² + δ²) + ∫_0^t ((n - 1) / (2 g_δ(B_s)) + δ² / (2 g_δ(B_s)³)) ds
  + ∑_l ∫_0^t B_l / g_δ(B) dB_l`, where `g_δ(x) = √(|x|² + δ²)`. -/
theorem ae_eq_sqrt_norm_sq_add_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (hδ : 0 < δ) (t : ℝ≥0) :
    (fun ω ↦ Real.sqrt (‖B t ω‖ ^ 2 + δ ^ 2)) =ᵐ[P] fun ω ↦
      Real.sqrt (‖B 0 ω‖ ^ 2 + δ ^ 2) +
      ∫ s, (((n : ℝ) - 1) / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2)) +
        δ ^ 2 / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2) ^ 3)) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2)) ω := by
  have hg : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      √(‖x‖ ^ 2 + δ ^ 2)) (Set.Ici 0 ×ˢ Set.univ) :=
    ((contDiff_sqrt_norm_sq_add_sq hδ).comp contDiff_snd).contDiffOn
  filter_upwards [ae_eq_ito_formula_multidim hB hBm hBc (isItoProcessMultidim_self hB hBc) hBm
    hB.adapted hBc hg t] with ω hω
  rw [hω]
  congr 1
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [derivWithin_fun_const, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact sum_fderiv_fderiv_sqrt_norm_sq_add_sq hδ (B s ω)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    funext s ω'
    simp [fderiv_sqrt_norm_sq_add_sq_single hδ, mul_ite, Finset.sum_ite_eq']

end AnalysisBase.Stochastic
