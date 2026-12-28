/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVMax

/-!
# The lower bound for the time measure of a maximum

If `u₁` and `u₂` have time measures with nonnegative singular parts, the time measure of
`max u₁ u₂` constructed in `CylinderBVMax` is bounded below by `b dz`, where `b = a₁` on
`{u₂ < u₁}` and `b = a₂` elsewhere (`a_i` the density of the absolutely continuous part of `τ_i`).

* `AnalysisBase.BoundedVariation.maxDensity`
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_ge`
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_singularPart_nonneg`
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_rnDeriv_ge`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Lower

variable {d : ℕ} {T : ℝ} {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ₁ τ₂ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The lower density of the maximum: `a₁` where `u₂ < u₁` and `a₂` elsewhere. -/
def maxDensity (u₁ u₂ a₁ a₂ : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => if u₂ z < u₁ z then a₁ z else a₂ z

theorem maxDensity_eq_or (u₁ u₂ a₁ a₂ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) :
    maxDensity u₁ u₂ a₁ a₂ z = a₁ z ∨ maxDensity u₁ u₂ a₁ a₂ z = a₂ z := by
  unfold maxDensity; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem integrable_maxDensity (hu₁ : Integrable u₁ (cylinderMeasure d T))
    (hu₂ : Integrable u₂ (cylinderMeasure d T)) {a₁ a₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha₁ : Integrable a₁ (cylinderMeasure d T)) (ha₂ : Integrable a₂ (cylinderMeasure d T)) :
    Integrable (maxDensity u₁ u₂ a₁ a₂) (cylinderMeasure d T) := by
  classical
  refine (ha₁.norm.add ha₂.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hs : NullMeasurableSet {z | u₂ z < u₁ z} (cylinderMeasure d T) :=
      nullMeasurableSet_lt hu₂.aemeasurable hu₁.aemeasurable
    have := AEStronglyMeasurable.piecewise hs ha₁.aestronglyMeasurable.restrict
      ha₂.aestronglyMeasurable.restrict
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [Set.piecewise, maxDensity]
  · rcases maxDensity_eq_or u₁ u₂ a₁ a₂ z with h | h
    · rw [h]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [h]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- **Lower bound for the time measure of a maximum.** If the singular parts of `τ₁` and `τ₂`
are nonnegative, the time measure `τ̃` of `max u₁ u₂` (together with its gradient `maxGrad`) is
bounded below by `b dz`, `b = a₁` on `{u₂ < u₁}` and `a₂` elsewhere. -/
theorem HasAnisotropicBV.max_ge (h₁ : HasAnisotropicBV T u₁ g₁ τ₁)
    (h₂ : HasAnisotropicBV T u₂ g₂ τ₂)
    (hs₁ : ∀ A, MeasurableSet A → 0 ≤ τ₁.singularPart (cylinderMeasure d T) A)
    (hs₂ : ∀ A, MeasurableSet A → 0 ≤ τ₂.singularPart (cylinderMeasure d T) A) :
    ∃ τm : SignedMeasure (ℝ × UnitAddTorus (Fin d)),
      HasAnisotropicBV T (fun z => max (u₁ z) (u₂ z)) (maxGrad u₁ u₂ g₁ g₂) τm ∧
      (cylinderMeasure d T).withDensityᵥ (maxDensity u₁ u₂ (τ₁.rnDeriv (cylinderMeasure d T))
        (τ₂.rnDeriv (cylinderMeasure d T))) ≤ τm := by
  obtain ⟨k, σ, hk0, hklim, hσ, hlim⟩ := HasAnisotropicBV.max_exists_aux h₁ h₂
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨hT, hu₁, hg₁, hτ₁, ht₁, hsp₁⟩ := h₁
  obtain ⟨-, hu₂, hg₂, hτ₂, ht₂, hsp₂⟩ := h₂
  set μ := cylinderMeasure d T with hμ
  set a₁ := τ₁.rnDeriv μ with ha₁_def
  set a₂ := τ₂.rnDeriv μ with ha₂_def
  have ha₁ : Integrable a₁ μ := SignedMeasure.integrable_rnDeriv τ₁ μ
  have ha₂ : Integrable a₂ μ := SignedMeasure.integrable_rnDeriv τ₂ μ
  have ham₁ : Measurable a₁ := SignedMeasure.measurable_rnDeriv τ₁ μ
  have ham₂ : Measurable a₂ := SignedMeasure.measurable_rnDeriv τ₂ μ
  set b := maxDensity u₁ u₂ a₁ a₂ with hb_def
  have hb : Integrable b μ := integrable_maxDensity hu₁ hu₂ ha₁ ha₂
  have hw : Integrable (fun z => max (u₁ z) (u₂ z)) μ := hu₁.sup hu₂
  have hae : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have key : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (∀ z, 0 ≤ φ.toCylinder z) →
      ∫ z, φ.toCylinder z * b z ∂μ ≤ ∫ᵛ z, φ.toCylinder z ∂•σ := by
    intro φ hφ hφ0
    obtain ⟨M, hM⟩ := exists_bound_toCylinder φ T
    have hφb : ∀ᵐ z ∂μ, ‖φ.toCylinder z‖ ≤ |M| := hae.mono fun z hz =>
      (hM z ⟨hz.1.le, hz.2.le⟩).trans (le_abs_self _)
    have hφm : AEStronglyMeasurable φ.toCylinder μ := (continuous_toCylinder φ).aestronglyMeasurable
    set ε : ℝ → ℝ := fun h => (∫ z, ‖timeAvg T h a₁ z - a₁ z‖ ∂μ) +
      ∫ z, ‖timeAvg T h a₂ z - a₂ z‖ ∂μ with hε_def
    have hε : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_timeAvg_L1 hT ha₁ ham₁).add (tendsto_timeAvg_L1 hT ha₂ ham₂)
      rwa [add_zero] at this
    have hεk : Tendsto (fun n => ε (k n)) atTop (𝓝 0) :=
      hε.comp (tendsto_nhdsWithin_iff.mpr ⟨hklim, Eventually.of_forall hk0⟩)
    have hineq : ∀ n, (∫ z, φ.toCylinder z * b z ∂μ) - |M| * ε (k n) ≤
        ∫ z, φ.toCylinder z * timeQuot T (k n) (fun z => max (u₁ z) (u₂ z)) z ∂μ := by
      intro n
      have hh := hk0 n
      set h := k n with hh_def
      set A₁ := timeAvg T h a₁ with hA₁
      set A₂ := timeAvg T h a₂ with hA₂
      have iA₁ : Integrable A₁ μ := integrable_timeAvg hT ha₁ ham₁ hh
      have iA₂ : Integrable A₂ μ := integrable_timeAvg hT ha₂ ham₂ hh
      have ibh : Integrable (maxDensity u₁ u₂ A₁ A₂) μ := integrable_maxDensity hu₁ hu₂ iA₁ iA₂
      have iqw := timeQuot_integrable hw hh
      have I1 : Integrable (fun z => φ.toCylinder z * maxDensity u₁ u₂ A₁ A₂ z) μ :=
        Integrable.bdd_mul ibh hφm hφb
      have I2 : Integrable (fun z => φ.toCylinder z *
          timeQuot T h (fun z => max (u₁ z) (u₂ z)) z) μ := Integrable.bdd_mul iqw hφm hφb
      have I3 : Integrable (fun z => φ.toCylinder z * b z) μ := Integrable.bdd_mul hb hφm hφb
      -- A2
      have hA2 : ∫ z, φ.toCylinder z * maxDensity u₁ u₂ A₁ A₂ z ∂μ ≤
          ∫ z, φ.toCylinder z * timeQuot T h (fun z => max (u₁ z) (u₂ z)) z ∂μ := by
        refine integral_mono_ae I1 I2 ?_
        filter_upwards [timeQuot_ge_timeAvg hT hu₁ hτ₁ ht₁ hs₁ hh,
          timeQuot_ge_timeAvg hT hu₂ hτ₂ ht₂ hs₂ hh] with z hz1 hz2
        refine mul_le_mul_of_nonneg_left ?_ (hφ0 z)
        refine le_trans ?_ (timeQuot_max_ge T h u₁ u₂ hh z)
        unfold maxDensity
        split_ifs
        · exact hz1
        · exact hz2
      -- A1
      have hint₁ : Integrable (fun z => ‖A₁ z - a₁ z‖) μ := (iA₁.sub ha₁).norm
      have hint₂ : Integrable (fun z => ‖A₂ z - a₂ z‖) μ := (iA₂.sub ha₂).norm
      have hA1 : (∫ z, φ.toCylinder z * b z ∂μ) - ∫ z, φ.toCylinder z *
          maxDensity u₁ u₂ A₁ A₂ z ∂μ ≤ |M| * ε h := by
        rw [← integral_sub I3 I1]
        have hrhs : |M| * ε h = ∫ z, |M| * (‖A₁ z - a₁ z‖ + ‖A₂ z - a₂ z‖) ∂μ := by
          rw [integral_const_mul, integral_add hint₁ hint₂]
        rw [hrhs]
        refine integral_mono_ae (I3.sub I1) ((hint₁.add hint₂).const_mul _) ?_
        filter_upwards [hφb] with z hz
        have hφz := hφ0 z
        have hdiff : φ.toCylinder z * b z - φ.toCylinder z * maxDensity u₁ u₂ A₁ A₂ z =
            φ.toCylinder z * (b z - maxDensity u₁ u₂ A₁ A₂ z) := by ring
        rw [hdiff]
        have hbd : |b z - maxDensity u₁ u₂ A₁ A₂ z| ≤ ‖A₁ z - a₁ z‖ + ‖A₂ z - a₂ z‖ := by
          by_cases hc : u₂ z < u₁ z
          · have e1 : b z = a₁ z := by simp [hb_def, maxDensity, hc]
            have e2 : maxDensity u₁ u₂ A₁ A₂ z = A₁ z := by simp [maxDensity, hc]
            rw [e1, e2, abs_sub_comm, ← Real.norm_eq_abs]
            exact le_add_of_nonneg_right (norm_nonneg _)
          · have e1 : b z = a₂ z := by simp [hb_def, maxDensity, hc]
            have e2 : maxDensity u₁ u₂ A₁ A₂ z = A₂ z := by simp [maxDensity, hc]
            rw [e1, e2, abs_sub_comm, ← Real.norm_eq_abs]
            exact le_add_of_nonneg_left (norm_nonneg _)
        calc φ.toCylinder z * (b z - maxDensity u₁ u₂ A₁ A₂ z)
            ≤ |φ.toCylinder z * (b z - maxDensity u₁ u₂ A₁ A₂ z)| := le_abs_self _
          _ = |φ.toCylinder z| * |b z - maxDensity u₁ u₂ A₁ A₂ z| := abs_mul _ _
          _ ≤ |M| * (‖A₁ z - a₁ z‖ + ‖A₂ z - a₂ z‖) := by
              rw [← Real.norm_eq_abs (φ.toCylinder z)] at *
              exact mul_le_mul hz hbd (abs_nonneg _) (abs_nonneg _)
      linarith
    have hlim' : Tendsto (fun n => (∫ z, φ.toCylinder z * b z ∂μ) - |M| * ε (k n)) atTop
        (𝓝 ((∫ z, φ.toCylinder z * b z ∂μ) - |M| * 0)) :=
      tendsto_const_nhds.sub (hεk.const_mul _)
    rw [mul_zero, sub_zero] at hlim'
    exact le_of_tendsto_of_tendsto' hlim' (hlim φ hφ) hineq
  -- the measure inequality
  set wd := μ.withDensityᵥ b with hwd
  have hσsupp : σ.variation (openCylinder d T)ᶜ = 0 := hσ.2.2.2.1
  let σ' : SignedMeasure (ℝ × UnitAddTorus (Fin d)) := σ + (-1 : ℝ) • wd
  have hσ'supp : σ'.variation (openCylinder d T)ᶜ = 0 := by
    have h1 : σ'.variation ≤ σ.variation + ((-1 : ℝ) • wd).variation :=
      VectorMeasure.variation_add_le
    have hwdsupp : wd.variation (openCylinder d T)ᶜ = 0 := withDensityᵥ_variation_null hb
    refine le_antisymm ((h1 _).trans ?_) zero_le
    simp [VectorMeasure.variation_smul, hσsupp, hwdsupp]
  have hnn : 0 ≤ σ' := by
    refine AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg hT σ'
      hσ'supp fun φ hφ hφ0 => ?_
    obtain ⟨M, hM⟩ := exists_bound_toCylinder φ T
    have hφb : ∀ᵐ z ∂μ, ‖φ.toCylinder z‖ ≤ |M| := hae.mono fun z hz =>
      (hM z ⟨hz.1.le, hz.2.le⟩).trans (le_abs_self _)
    have hφm : AEStronglyMeasurable φ.toCylinder μ := (continuous_toCylinder φ).aestronglyMeasurable
    have hiσ : σ.Integrable φ.toCylinder := (hσ.2.2.2.2.1 φ hφ).1
    have hiwd : wd.Integrable φ.toCylinder := integrable_withDensityᵥ_bounded hb hφm hφb
    have hs : ((-1 : ℝ) • wd).Integrable φ.toCylinder := hiwd.smul_vectorMeasure (-1)
    change 0 ≤ ∫ᵛ z, φ.toCylinder z ∂•(σ + (-1 : ℝ) • wd)
    rw [VectorMeasure.integral_add_vectorMeasure hiσ hs,
      VectorMeasure.integral_smul_vectorMeasure,
      show (∫ᵛ z, φ.toCylinder z ∂•wd) = ∫ z, φ.toCylinder z * b z ∂μ from
        integral_withDensityᵥ_bounded hb hφm hφb]
    simp only [smul_eq_mul]
    linarith [key φ hφ hφ0]
  intro A hA
  have := hnn A hA
  simp only [σ', add_apply, smul_apply, smul_eq_mul, zero_apply] at this
  linarith

/-- **The singular part of the time measure of a maximum is nonnegative.** -/
theorem HasAnisotropicBV.max_singularPart_nonneg (h₁ : HasAnisotropicBV T u₁ g₁ τ₁)
    (h₂ : HasAnisotropicBV T u₂ g₂ τ₂)
    (hs₁ : ∀ A, MeasurableSet A → 0 ≤ τ₁.singularPart (cylinderMeasure d T) A)
    (hs₂ : ∀ A, MeasurableSet A → 0 ≤ τ₂.singularPart (cylinderMeasure d T) A) :
    ∃ τm : SignedMeasure (ℝ × UnitAddTorus (Fin d)),
      HasAnisotropicBV T (fun z => max (u₁ z) (u₂ z)) (maxGrad u₁ u₂ g₁ g₂) τm ∧
      (∀ A, MeasurableSet A → 0 ≤ τm.singularPart (cylinderMeasure d T) A) ∧
      ∀ᵐ z ∂cylinderMeasure d T,
        maxDensity u₁ u₂ (τ₁.rnDeriv (cylinderMeasure d T)) (τ₂.rnDeriv (cylinderMeasure d T)) z ≤
          τm.rnDeriv (cylinderMeasure d T) z := by
  obtain ⟨τm, hτm, hle⟩ := HasAnisotropicBV.max_ge h₁ h₂ hs₁ hs₂
  have hb := integrable_maxDensity h₁.2.1 h₂.2.1 (SignedMeasure.integrable_rnDeriv τ₁ _)
    (SignedMeasure.integrable_rnDeriv τ₂ _)
  obtain ⟨h1, h2⟩ := singularPart_nonneg_and_le_rnDeriv τm hb hle
  exact ⟨τm, hτm, h1, h2⟩

end Lower

end

end AnalysisBase.BoundedVariation
