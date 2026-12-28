/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoIntegralProperties

/-! # Inner products of Itô integrals

Two facts about the Itô integral `∫ f dB` in `L²(P)`, for a real Brownian motion `B` for a
filtration `ℱ`, that the linear filtering problem of Øksendal, *Stochastic Differential Equations*,
Section 6.2, uses for its second moments.

## Main results

* `AnalysisBase.Stochastic.integral_itoIntegral_mul_itoIntegral`: the Itô isometry for a product,
  `E[(∫_S^T f dB) (∫_S^T g dB)] = E[∫_S^T f g dt]`.
* `AnalysisBase.Stochastic.integral_mul_itoIntegral_sub_eq_zero`: for `s ≤ t`, the increment
  `∫_0^t f dB - ∫_0^s f dB` is orthogonal to every square integrable `Y` that is measurable for
  `ℱ_s` up to a null set. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The Itô isometry for a product** (Øksendal, Corollary 3.1.7, polarized): for a real Brownian
motion `B` for `ℱ` and `f, g ∈ V(S, T)`,
`E[(∫_S^T f dB) (∫_S^T g dB)] = E[∫_S^T f g dt]`. -/
theorem integral_itoIntegral_mul_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P)) :
    ∫ ω, itoIntegral B ℱ P S T f ω * itoIntegral B ℱ P S T g ω ∂P =
      ∫ ω, ∫ t, f t ω * g t ω ∂(timeVolume S T) ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hfcl : hf.toLp _ ∈ elementaryClosure ℱ P S T :=
    (elementaryClosure_eq_itoClass ℱ P S T).ge (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)
  have hgcl : hg.toLp _ ∈ elementaryClosure ℱ P S T :=
    (elementaryClosure_eq_itoClass ℱ P S T).ge (mem_itoClass.2 ⟨g, hgm, hga, hg.coeFn_toLp⟩)
  have hfI : itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T ⟨hf.toLp _, hfcl⟩ := by
    rw [itoIntegral, dite_eq_left hf, dite_eq_left hfcl]
  have hgI : itoIntegral B ℱ P S T g = itoIntegralCLM B ℱ P S T ⟨hg.toLp _, hgcl⟩ := by
    rw [itoIntegral, dite_eq_left hg, dite_eq_left hgcl]
  -- the Itô integral is a linear isometry, so it preserves inner products
  let L : elementaryClosure ℱ P S T →ₗᵢ[ℝ] Lp ℝ 2 P :=
    ⟨(itoIntegralCLM B ℱ P S T).toLinearMap, norm_itoIntegralCLM hB⟩
  have hL := L.inner_map_map ⟨hf.toLp _, hfcl⟩ ⟨hg.toLp _, hgcl⟩
  have h1 : ∫ ω, itoIntegral B ℱ P S T f ω * itoIntegral B ℱ P S T g ω ∂P =
      inner ℝ (L ⟨hf.toLp _, hfcl⟩) (L ⟨hg.toLp _, hgcl⟩) := by
    rw [hfI, hgI, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have h2 : inner ℝ (⟨hf.toLp _, hfcl⟩ : elementaryClosure ℱ P S T) ⟨hg.toLp _, hgcl⟩ =
      ∫ z, f z.1 z.2 * g z.1 z.2 ∂((timeVolume S T).prod P) := by
    rw [Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h3 h4
    simp only [RCLike.inner_apply, conj_trivial, h3, h4, Function.uncurry]
    exact mul_comm _ _
  rw [h1, hL, h2]
  exact integral_prod_symm _ (hf.integrable_mul hg)

/-- **The increments of an Itô integral are orthogonal to the past** (Øksendal, Corollary 3.2.6):
for a real Brownian motion `B` for `ℱ`, `f ∈ V(0, t)`, `s ≤ t`, and a square integrable `Y` that is
measurable for `ℱ_s` up to a null set, `E[Y (∫_0^t f dB - ∫_0^s f dB)] = 0`. -/
theorem integral_mul_itoIntegral_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) {s t : ℝ≥0} (hst : s ≤ t)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 t).prod P)) {Y : Ω → ℝ}
    (hYm : AEStronglyMeasurable[ℱ s] Y P) (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * (itoIntegral B ℱ P 0 t f ω - itoIntegral B ℱ P 0 s f ω) ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hfs : MemLp (Function.uncurry f) 2 ((timeVolume 0 s).prod P) :=
    hf.mono_measure (timeVolume_prod_le le_rfl hst)
  have hIt := Lp.memLp (itoIntegral B ℱ P 0 t f)
  have hIs := Lp.memLp (itoIntegral B ℱ P 0 s f)
  have hcond : P[⇑(itoIntegral B ℱ P 0 t f) - ⇑(itoIntegral B ℱ P 0 s f) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hIt.integrable one_le_two) (hIs.integrable one_le_two) (ℱ s),
      condExp_itoIntegral hB hfm hfa hst hf, condExp_itoIntegral hB hfm hfa le_rfl hfs]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]
  -- `E[Y (I_t - I_s)] = E[E[Y (I_t - I_s) | ℱ_s]] = E[Y E[I_t - I_s | ℱ_s]] = 0`
  have hpull := condExp_mul_of_aestronglyMeasurable_left hYm (hY.integrable_mul (hIt.sub hIs))
    ((hIt.sub hIs).integrable one_le_two)
  calc ∫ ω, Y ω * (itoIntegral B ℱ P 0 t f ω - itoIntegral B ℱ P 0 s f ω) ∂P
      = ∫ ω, (P[Y * (⇑(itoIntegral B ℱ P 0 t f) - ⇑(itoIntegral B ℱ P 0 s f)) | ℱ s]) ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
    _ = ∫ _, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hcond] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

end AnalysisBase.Stochastic
