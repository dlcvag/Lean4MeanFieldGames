/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityData

/-!
# From the compact model to the cylinder measure (paper 1152, 1255–1265)

Record: `docs/proposals/GR-DUALITY-2.md`. The duality is proved on the compact space
`CylK a b T = Q̄_T` with the measure `muK` (the Lebesgue measure of the open cylinder carried to
`Q̄_T`). The paper's functionals are integrals over the open cylinder with `cylMeasure`. This file
carries one to the other:

* `map_val_muK`: the image of `muK` under the inclusion `Q̄_T → ℝ × ℝᴺ` is `cylMeasure`;
* `GG_Aop_eq`: for `v ∈ C¹(Q̄_T)`, `𝒢(𝐃 v) = ∫∫ F^*(t,x,-v_t + H(x,∇v)) dx dt`, and the integrand is
  integrable;
* `primalI_eq`: `𝓘(v) = 𝒢(𝐃 v) - Λ v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- The image of `muK` under the inclusion of the closed cylinder is `cylMeasure`. -/
theorem map_val_muK (a b : Point N) (T : ℝ) :
    (muK a b T).map Subtype.val = cylMeasure a b T := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  unfold muK
  rw [hemb.map_comap, Subtype.range_coe,
    Measure.restrict_restrict (measurableSet_closedCylinder a b T),
    inter_eq_right.mpr (cylinder_subset_closedCylinder a b T)]

theorem integral_muK (a b : Point N) (T : ℝ) (g : SpaceTime N → ℝ) :
    ∫ x, g x.1 ∂(muK a b T) = ∫ z, g z ∂(cylMeasure a b T) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  rw [← map_val_muK a b T, hemb.integral_map]

theorem integrable_muK (a b : Point N) (T : ℝ) (g : SpaceTime N → ℝ) :
    Integrable (fun x : CylK a b T => g x.1) (muK a b T) ↔ Integrable g (cylMeasure a b T) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  rw [← map_val_muK a b T, hemb.integrable_map_iff]
  rfl

theorem Aop_apply (v : C1Cyl a b T) (x : CylK a b T) :
    Aop a b T v x = covecCoords N (v.1.2 x) := rfl

theorem C1Cyl.der_of_mem (v : C1Cyl a b T) {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) :
    v.der z = v.1.2 ⟨z, hz⟩ := by
  simp [C1Cyl.der, extendDeriv, hz]

theorem Aop_zero (v : C1Cyl a b T) (x : CylK a b T) : Aop a b T v x 0 = v.dt x.1 := by
  rw [Aop_apply, C1Cyl.dt, C1Cyl.der_of_mem v x.2]
  simp [covecCoords]

theorem Aop_tail (v : C1Cyl a b T) (x : CylK a b T) : tailE (Aop a b T v x) = v.grad x.1 := by
  funext i
  rw [C1Cyl.grad, C1Cyl.der_of_mem v x.2]
  simp [tailE, Aop_apply, covecCoords]

section Transfer

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **The transfer for `𝒢`.** For `v ∈ C¹(Q̄_T)`, the integrand `F^*(t,x,-v_t + H(x,∇v))` is
integrable on the open cylinder and its integral is `𝒢(𝐃 v)`. -/
theorem GG_Aop_eq (v : C1Cyl a b T) :
    Integrable (fun z => Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z))) (cylMeasure a b T) ∧
      GG (a := a) (b := b) (T := T) f H (Aop a b T v) =
        ∫ z, Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z)) ∂(cylMeasure a b T) := by
  set g : SpaceTime N → ℝ := fun z => Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z)) with hg
  have hae : (fun x : CylK a b T =>
      jG (a := a) (b := b) (T := T) f H x (Aop a b T v x)) =ᵐ[muK a b T]
      fun x => g x.1 := by
    filter_upwards [ae_muK_mem a b T] with x hx
    rw [jG_eq_of_mem hp hx.2, Aop_zero, Aop_tail]
  refine ⟨?_, ?_⟩
  · rw [← integrable_muK a b T g]
    exact ((GG_integrable_continuous hp).1 (Aop a b T v)).congr hae
  · unfold GG
    rw [integral_congr_ae hae, integral_muK]

/-- `𝓘(v) = 𝒢(𝐃 v) - Λ v`. -/
theorem primalI_eq (v : C1Cyl a b T) :
    primalI f H m0 j v = GG (a := a) (b := b) (T := T) f H (Aop a b T v) - lamFun a b T m0 j v := by
  rw [(GG_Aop_eq hp v).2]
  unfold primalI lamFun
  ring

end Transfer

end GomesRicciardiChallenge
end
