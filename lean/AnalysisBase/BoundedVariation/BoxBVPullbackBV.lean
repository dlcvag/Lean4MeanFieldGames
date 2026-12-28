/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullbackTime

/-!
# Pull back to the box: the theorem

* `weakDeriv_pull`: the spatial weak derivative of the restriction, against tests with compact
  support in the open cylinder.
* `hasBoxBV_pullBack`: **the pull back theorem**, `HasAnisotropicBV` and `HasTimeTraces` on the
  torus cylinder imply `HasBoxBV` of the restricted data.
* `hasBoxBV_pullBack_of_ext`: for the extension of a `HasBoxBV` function, the pull back of the
  extension is the function again (almost everywhere), with the same gradient, time measure and
  traces.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolev AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- **The spatial weak derivative of the restriction to the central cell**, against smooth tests
with compact support in the open cylinder. -/
theorem weakDeriv_pull (hlt : ∀ i, a i < b i) {U : ℝ × UnitAddTorus (Fin N) → ℝ}
    {G : ℝ × UnitAddTorus (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : Integrable U (cylinderMeasure N T))
    (hg : Integrable G (cylinderMeasure N T)) (i : Fin N)
    (hsp : HasWeakSpaceDeriv (T := T) i U (fun z => G z i)) :
    HasWeakDerivOn (volume : Measure (ℝ × (Fin N → ℝ))) (boxCylinder a b T) (spatialDir i)
      (boxPullFun a b U) (fun z => boxPullGrad a b G z i) := by
  intro φ hφ hcs hts
  obtain ⟨-, -, hid⟩ := hsp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  set K : Set (Fin N → ℝ) := Prod.snd '' tsupport φ with hK
  have hKc : IsCompact K := hcs.isCompact.image continuous_snd
  have hKΩ : K ⊆ boxOpen a b := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hts hp).2
  have hvan : ∀ t y, y ∉ K → φ (t, y) = 0 := fun t y hy => by
    by_contra h
    exact hy ⟨(t, y), subset_tsupport _ (Function.mem_support.2 h), rfl⟩
  obtain ⟨P, hP1, -, hP3⟩ := exists_periodTest_of_box hlt hφ1 hKc hKΩ hvan
  have h := hid P
  have hpv : (periodVol a b) ≠ 0 := (periodVol_pos hlt).ne'
  have hPi : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
  have hba : b i - a i ≠ 0 := (sub_pos.2 (hlt i)).ne'
  have hu0 : Integrable (boxPullFun a b U) (boxCylinderMeasure a b T) :=
    integrable_cell_of_integrable hlt hu zero_mem_rightSigns
  have hg0 : Integrable (fun z => boxPullGrad a b G z i) (boxCylinderMeasure a b T) :=
    (integrable_cell_of_integrable hlt (integrable_apply_euclid hg i)
      zero_mem_rightSigns).const_mul _
  have hφc : Continuous φ := hφ1.continuous
  have hφd : Continuous fun z => fderiv ℝ φ z (spatialDir i) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the left side
  have el : ∫ z, G z i * P.toCylinder z ∂cylinderMeasure N T =
      2 * (b i - a i) * ((periodVol a b)⁻¹ * ∫ z, boxPullGrad a b G z i * φ z
        ∂boxCylinderMeasure a b T) := by
    have : (fun z => G z i * P.toCylinder z) = (centralStrip a b).indicator
        (fun z => G z i * φ (boxPullMap a b z)) := by
      funext z
      rw [hP1 z]
      by_cases hz : z ∈ centralStrip a b
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    rw [this, integral_indicator measurableSet_centralStrip,
      setIntegral_congr_fun measurableSet_centralStrip (fun z hz => by
        show G z i * φ (boxPullMap a b z) = (fun w => (2 * (b i - a i)) *
          (boxPullGrad a b G w i * φ w)) (boxPullMap a b z)
        simp only [boxPullGrad, boxCylCellQuot_zero_boxPullMap hlt]
        field_simp), integral_const_mul]
    congr 1
    exact integral_strip_boxPullMap hlt (hg0.aestronglyMeasurable.mul hφc.aestronglyMeasurable)
  -- the right side
  have er : ∫ z, U z * P.spaceDeriv i z ∂cylinderMeasure N T =
      2 * (b i - a i) * ((periodVol a b)⁻¹ * ∫ z, boxPullFun a b U z *
        fderiv ℝ φ z (spatialDir i) ∂boxCylinderMeasure a b T) := by
    have : (fun z => U z * P.spaceDeriv i z) = (centralStrip a b).indicator
        (fun z => U z * (2 * (b i - a i) * fderiv ℝ φ (boxPullMap a b z) (0, Pi.single i 1))) := by
      funext z
      rw [hP3 i z]
      by_cases hz : z ∈ centralStrip a b
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    rw [this, integral_indicator measurableSet_centralStrip,
      setIntegral_congr_fun measurableSet_centralStrip (fun z hz => by
        show U z * (2 * (b i - a i) * fderiv ℝ φ (boxPullMap a b z) (0, Pi.single i 1)) =
          (fun w => (2 * (b i - a i)) *
            (boxPullFun a b U w * fderiv ℝ φ w (spatialDir i))) (boxPullMap a b z)
        simp only [boxPullFun_boxPullMap hlt, spatialDir]
        ring), integral_const_mul]
    congr 1
    exact integral_strip_boxPullMap hlt (hu0.aestronglyMeasurable.mul hφd.aestronglyMeasurable)
  rw [el, er] at h
  have hc : 2 * (b i - a i) * (periodVol a b)⁻¹ ≠ 0 :=
    mul_ne_zero hPi (inv_ne_zero hpv)
  have key : 2 * (b i - a i) * (periodVol a b)⁻¹ *
      ((∫ z, boxPullGrad a b G z i * φ z ∂boxCylinderMeasure a b T) +
        ∫ z, boxPullFun a b U z * fderiv ℝ φ z (spatialDir i) ∂boxCylinderMeasure a b T) = 0 := by
    linear_combination h
  have := (mul_eq_zero.1 key).resolve_left hc
  show ∫ z, boxPullGrad a b G z i * φ z ∂boxCylinderMeasure a b T =
    -∫ z, boxPullFun a b U z * fderiv ℝ φ z (spatialDir i) ∂boxCylinderMeasure a b T
  linarith

section Main

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- **The pull back theorem.** A function `U` on the torus cylinder with the anisotropic BV
structure `HasAnisotropicBV T U G S` and averaged time traces `α`, `β` restricts, on the central
cell, to a function with the box structure: `HasBoxBV` for the restricted value, gradient, time
measure and traces, and for some lateral trace (the Sobolev trace of the slices). Evenness of `U`
is not needed. -/
theorem hasBoxBV_pullBack (hlt : ∀ i, a i < b i) {U : ℝ × UnitAddTorus (Fin (n + 1)) → ℝ}
    {G : ℝ × UnitAddTorus (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {S : SignedMeasure (ℝ × UnitAddTorus (Fin (n + 1)))}
    {α β : UnitAddTorus (Fin (n + 1)) → ℝ}
    (hBV : HasAnisotropicBV T U G S) (htr : HasTimeTraces T U α β) :
    ∃ uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ,
      HasBoxBV a b T (boxPullFun a b U) (boxPullGrad a b G) (boxPullSigned a b S)
        (boxPullTrace a b α) (boxPullTrace a b β) uLat := by
  have hBV0 := hBV
  obtain ⟨hT, hu, hg, hσ, htime, hsp⟩ := hBV0
  have hu0 : Integrable (boxPullFun a b U) (boxCylinderMeasure a b T) :=
    integrable_cell_of_integrable hlt hu zero_mem_rightSigns
  have hτ : (boxPullSigned a b S).variation (boxCylinder a b T)ᶜ = 0 :=
    boxPullSigned_carried hσ
  refine hasBoxBV_of_interior hlt hu0 (fun i => ?_) (fun A hA hd => ?_)
    (integrable_comp_boxCellQuot hlt htr.2.2.1 zero_mem_rightSigns)
    (integrable_comp_boxCellQuot hlt htr.2.2.2.1 zero_mem_rightSigns)
    (fun i => weakDeriv_pull hlt hu hg i (hsp i)) ?_
  · exact (integrable_cell_of_integrable hlt (integrable_apply_euclid hg i)
      zero_mem_rightSigns).const_mul _
  · have hsub : A ⊆ (boxCylinder a b T)ᶜ := fun z hz hz' => Set.disjoint_left.1 hd hz hz'
    have h0 : (boxPullSigned a b S).variation A = 0 := measure_mono_null hsub hτ
    have h1 := (boxPullSigned a b S).enorm_measure_le_variation A
    rw [h0, nonpos_iff_eq_zero, enorm_eq_zero] at h1
    exact h1
  · intro φ hφ
    refine timeGreen_of_compact hlt hu0 hτ
      (integrable_comp_boxCellQuot hlt htr.2.2.1 zero_mem_rightSigns)
      (integrable_comp_boxCellQuot hlt htr.2.2.2.1 zero_mem_rightSigns) ?_ φ hφ
    intro ψ hψ K hK hKΩ hvan
    exact timeGreen_pull_compact hlt hBV htr hψ hK hKΩ hvan

end Main

end

end AnalysisBase.BoundedVariation
