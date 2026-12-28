/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVDensity
import AnalysisBase.BoundedVariation.CylinderLinear
import AnalysisBase.BoundedVariation.CylinderSobolevBridge
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import AnalysisBase.BoundedVariation.CylinderMeasureLimit

/-!
# The product of an anisotropic BV function with a `C¹` function of time

For `u` with anisotropic BV structure `(g, τ)` on `(0,T) × 𝕋ᵈ` and `χ : ℝ → ℝ` of class `C¹`, the
function `χ(t) u` has anisotropic BV structure with gradient `χ(t) g` and time measure
`χ τ + χ'(t) u dz`. This is the BV product rule `(χ u)_t = χ u_t + χ' u` used by Gomes–Üçer in
the proof of `hjb-sub-under-value` (`main.tex` 3109-3250), with `χ = λ` a smooth cutoff.

The Lebesgue decomposition of the new time measure is also recorded: its singular part is the
singular part of `τ` multiplied by `χ`, and its absolutely continuous density is
`χ τ^{ac} + χ' u`.

Auxiliary results on a finite signed measure `σ` with `σ.variation N = 0`.

* `AnalysisBase.BoundedVariation.withDensity_apply_eq_zero`
* `AnalysisBase.BoundedVariation.variation_withDensity_eq_zero`
* `AnalysisBase.BoundedVariation.mutuallySingular_withDensity`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section SignedAux

variable {X : Type*} [MeasurableSpace X]

/-- Restricting a signed measure to a set all of whose measurable subsets are null gives `0`. -/
theorem restrict_eq_zero_of_null (σ : SignedMeasure X) {t : Set X} (ht : MeasurableSet t)
    (h : ∀ A : Set X, A ⊆ t → MeasurableSet A → σ A = 0) : σ.restrict t = 0 := by
  ext A hA
  rw [VectorMeasure.restrict_apply _ ht hA]
  exact h _ inter_subset_right (hA.inter ht)

/-- If all measurable subsets of a measurable `t` are `σ`-null, `f σ` gives `t` mass zero. -/
theorem withDensity_apply_eq_zero (σ : SignedMeasure X) {f : X → ℝ} (hf : σ.Integrable f)
    {t : Set X} (ht : MeasurableSet t) (h : ∀ A : Set X, A ⊆ t → MeasurableSet A → σ A = 0) :
    VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ) t = 0 := by
  rw [VectorMeasure.withDensity_apply hf, restrict_eq_zero_of_null σ ht h]
  exact VectorMeasure.integral_zero_vectorMeasure

/-- If `σ.variation N = 0` then `(f σ).variation N = 0`. -/
theorem variation_withDensity_eq_zero (σ : SignedMeasure X) {f : X → ℝ} (hf : σ.Integrable f)
    {N : Set X} (hN : MeasurableSet N) (h : σ.variation N = 0) :
    (VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ)).variation N = 0 := by
  rw [VectorMeasure.variation_apply_eq_zero hN]
  intro t htN ht
  refine withDensity_apply_eq_zero σ hf ht fun A hAt hA => ?_
  exact (VectorMeasure.variation_apply_eq_zero hN).mp h A (hAt.trans htN) hA

/-- Multiplying a singular signed measure by a function keeps it singular. -/
theorem mutuallySingular_withDensity (σ : SignedMeasure X) (μ : Measure X) {f : X → ℝ}
    (hf : σ.Integrable f) (h : σ ⟂ᵥ μ.toENNRealVectorMeasure) :
    VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ) ⟂ᵥ
      μ.toENNRealVectorMeasure := by
  obtain ⟨S, hS, h1, h2⟩ := h
  refine ⟨S, hS, fun t ht => ?_, h2⟩
  by_cases hmt : MeasurableSet t
  · exact withDensity_apply_eq_zero σ hf hmt fun A hA _ => h1 A (hA.trans ht)
  · exact VectorMeasure.not_measurable _ hmt

end SignedAux

section Clamp

variable {d : ℕ} {T : ℝ}

/-- Clamping a time to `[0,T]`. It lets a function that is only controlled on the cylinder be
used as a bounded multiplier. -/
def clampT (T t : ℝ) : ℝ := max 0 (min t T)

theorem clampT_mem (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampT_of_mem {t : ℝ} (ht : t ∈ Icc 0 T) : clampT T t = t := by
  unfold clampT
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem ae_mem_Ioo_cyl (d : ℕ) (T : ℝ) : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T := by
  have := measure_eq_zero_iff_ae_notMem.mp (cylinderMeasure_compl_openCylinder d T)
  filter_upwards [this] with z hz
  have : z ∈ openCylinder d T := not_not.mp hz
  exact this.1

/-- A signed measure carried by the open cylinder has `z.1 ∈ (0,T)` almost everywhere for its
variation. -/
theorem ae_mem_Ioo_variation {σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (h : σ.variation (openCylinder d T)ᶜ = 0) : ∀ᵐ z ∂σ.variation, z.1 ∈ Ioo 0 T := by
  have := measure_eq_zero_iff_ae_notMem.mp h
  filter_upwards [this] with z hz
  have : z ∈ openCylinder d T := not_not.mp hz
  exact this.1

end Clamp

section Product

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- **The time measure of `χ(t) u`.** If `u` has time measure `τ = τ^s + n dz` (Lebesgue
decomposition with respect to the cylinder measure), then `χ u` has time measure
`χ τ^s + (χ n + χ' u) dz`. The multiplier `χ` is evaluated at `clampT T t` so that it is bounded;
this changes nothing on `(0,T)`. -/
def timeProductMeasure (T : ℝ) (χ : ℝ → ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) : SignedMeasure (ℝ × UnitAddTorus (Fin d)) :=
  VectorMeasure.withDensity (τ.singularPart (cylinderMeasure d T))
      (fun z => χ (clampT T z.1)) (ContinuousLinearMap.lsmul ℝ ℝ) +
    (cylinderMeasure d T).withDensityᵥ
      (fun z => χ (clampT T z.1) * τ.rnDeriv (cylinderMeasure d T) z +
        deriv χ (clampT T z.1) * u z)

theorem exists_bound_clamp (hT : 0 ≤ T) {F : ℝ → ℝ} (hF : Continuous F) :
    ∃ L : ℝ, ∀ z : ℝ × UnitAddTorus (Fin d), ‖F (clampT T z.1)‖ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨L, fun z => hL _ (clampT_mem hT z.1)⟩

theorem measurable_clamp {F : ℝ → ℝ} (hF : Continuous F) :
    Measurable (fun z : ℝ × UnitAddTorus (Fin d) => F (clampT T z.1)) :=
  (hF.comp ((continuous_clampT T).comp continuous_fst)).measurable

/-- The singular part of `τ` is carried by the open cylinder. -/
theorem singularPart_variation_null
    (hτ0 : τ.variation (openCylinder d T)ᶜ = 0) :
    (τ.singularPart (cylinderMeasure d T)).variation (openCylinder d T)ᶜ = 0 := by
  have hN := measurableSet_openCylinder_compl d T
  rw [VectorMeasure.variation_apply_eq_zero hN]
  intro A hAN hA
  have hdec := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ)
    (μ := cylinderMeasure d T)
  have h1 : τ A = 0 := (VectorMeasure.variation_apply_eq_zero hN).mp hτ0 A hAN hA
  have h2 : ((cylinderMeasure d T).withDensityᵥ (τ.rnDeriv (cylinderMeasure d T))) A = 0 := by
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv τ _) hA]
    exact setIntegral_measure_zero _
      (measure_mono_null hAN (cylinderMeasure_compl_openCylinder d T))
  have := congrArg (fun s : SignedMeasure (ℝ × UnitAddTorus (Fin d)) => s A) hdec
  simp only [VectorMeasure.add_apply] at this
  linarith

theorem integrable_density {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) :
    Integrable (fun z => χ (clampT T z.1) * τ.rnDeriv (cylinderMeasure d T) z +
        deriv χ (clampT T z.1) * u z) (cylinderMeasure d T) := by
  obtain ⟨L, hL⟩ := exists_bound_clamp (d := d) hT.le hχ.continuous
  obtain ⟨L', hL'⟩ := exists_bound_clamp (d := d) hT.le (hχ.continuous_deriv le_rfl)
  exact ((SignedMeasure.integrable_rnDeriv τ _).bdd_mul
    (measurable_clamp hχ.continuous).aestronglyMeasurable (Eventually.of_forall hL)).add
    (hu.bdd_mul (measurable_clamp (hχ.continuous_deriv le_rfl)).aestronglyMeasurable
      (Eventually.of_forall hL'))

theorem integrable_singular_clamp {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ) :
    (τ.singularPart (cylinderMeasure d T)).Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      χ (clampT T z.1)) := by
  obtain ⟨L, hL⟩ := exists_bound_clamp (d := d) hT.le hχ.continuous
  exact integrable_of_bounded_signed _ (measurable_clamp hχ.continuous).aestronglyMeasurable
    (Eventually.of_forall hL)

/-- The new time measure is carried by the open cylinder. -/
theorem timeProductMeasure_variation_null {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) (hτ0 : τ.variation (openCylinder d T)ᶜ = 0) :
    (timeProductMeasure T χ u τ).variation (openCylinder d T)ᶜ = 0 := by
  have hN := measurableSet_openCylinder_compl d T
  have h1 := variation_withDensity_eq_zero _ (integrable_singular_clamp (τ := τ) hT hχ) hN
    (singularPart_variation_null hτ0)
  have hh := integrable_density (τ := τ) hT hχ hu
  have h2 : ((cylinderMeasure d T).withDensityᵥ (fun z => χ (clampT T z.1) *
      τ.rnDeriv (cylinderMeasure d T) z + deriv χ (clampT T z.1) * u z)).variation
        (openCylinder d T)ᶜ = 0 := by
    rw [Measure.variation_withDensityᵥ hh, withDensity_apply _ hN,
      Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
    simp
  have h3 := VectorMeasure.variation_add_le (μ := VectorMeasure.withDensity
    (τ.singularPart (cylinderMeasure d T)) (fun z => χ (clampT T z.1))
      (ContinuousLinearMap.lsmul ℝ ℝ)) (ν := (cylinderMeasure d T).withDensityᵥ
        (fun z => χ (clampT T z.1) * τ.rnDeriv (cylinderMeasure d T) z +
          deriv χ (clampT T z.1) * u z))
  refine le_antisymm ((h3 _).trans ?_) zero_le
  simp [h1, h2]

/-- Splitting the integral of a test against `τ` into its singular and absolutely continuous
parts. -/
theorem integral_split (hτ0 : τ.variation (openCylinder d T)ᶜ = 0)
    {ψ : ℝ × UnitAddTorus (Fin d) → ℝ} (hψm : Measurable ψ) {M : ℝ}
    (hM : ∀ z : ℝ × UnitAddTorus (Fin d), z.1 ∈ Ioo 0 T → ‖ψ z‖ ≤ M) :
    ∫ᵛ z, ψ z ∂•τ = (∫ᵛ z, ψ z ∂•(τ.singularPart (cylinderMeasure d T))) +
      ∫ z, ψ z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
  have hn := SignedMeasure.integrable_rnDeriv τ (cylinderMeasure d T)
  have hs := singularPart_variation_null hτ0
  have hi1 : (τ.singularPart (cylinderMeasure d T)).Integrable ψ :=
    integrable_of_bounded_signed _ hψm.aestronglyMeasurable (by
      filter_upwards [ae_mem_Ioo_variation hs] with z hz using hM z hz)
  have hi2 : ((cylinderMeasure d T).withDensityᵥ (τ.rnDeriv (cylinderMeasure d T))).Integrable ψ :=
    integrable_withDensityᵥ_bounded hn hψm.aestronglyMeasurable (by
      filter_upwards [ae_mem_Ioo_cyl d T] with z hz using hM z hz)
  have hdec : τ = τ.singularPart (cylinderMeasure d T) +
      (cylinderMeasure d T).withDensityᵥ (τ.rnDeriv (cylinderMeasure d T)) :=
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ)
      (μ := cylinderMeasure d T)).symm
  conv_lhs => rw [hdec]
  rw [VectorMeasure.integral_add_vectorMeasure hi1 hi2,
    integral_withDensityᵥ_bounded hn hψm.aestronglyMeasurable (by
      filter_upwards [ae_mem_Ioo_cyl d T] with z hz using hM z hz)]

/-- **The time-derivative identity for the product.** -/
theorem timeProductMeasure_test {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) (hτ0 : τ.variation (openCylinder d T)ᶜ = 0)
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      τ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•τ) = -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))
    (φ : C1PeriodicTest d) (hφ : φ.InteriorTime T) :
    (timeProductMeasure T χ u τ).Integrable φ.toCylinder ∧
    Integrable (fun z => (χ z.1 * u z) * φ.timeDeriv z) (cylinderMeasure d T) ∧
    (∫ᵛ z, φ.toCylinder z ∂•(timeProductMeasure T χ u τ)) =
      -(∫ z, (χ z.1 * u z) * φ.timeDeriv z ∂cylinderMeasure d T) := by
  set cyl := cylinderMeasure d T with hcyl
  set τs := τ.singularPart cyl with hτs
  set n := τ.rnDeriv cyl with hn
  set f : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => χ (clampT T z.1) with hf
  set f' : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => deriv χ (clampT T z.1) with hf'
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := exists_bound_clamp (d := d) hT.le hχ.continuous
  obtain ⟨L', hL'⟩ := exists_bound_clamp (d := d) hT.le hχ'
  have hfm : Measurable f := measurable_clamp hχ.continuous
  have hf'm : Measurable f' := measurable_clamp hχ'
  have hnint : Integrable n cyl := SignedMeasure.integrable_rnDeriv τ cyl
  have hh : Integrable (fun z => f z * n z + f' z * u z) cyl := integrable_density hT hχ hu
  have hslab := ae_mem_Ioo_cyl d T
  -- the clamped test and the cut-off test
  obtain ⟨M, hM0, hM⟩ := test_bound φ T
  set Φ : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => φ.toCylinder (clampT T z.1, z.2) with hΦ
  have hΦm : Measurable Φ :=
    ((continuous_toCylinder φ).comp ((continuous_clampT T).comp continuous_fst |>.prodMk
      continuous_snd)).measurable
  have hΦb : ∀ z, ‖Φ z‖ ≤ M := fun z => by
    rw [Real.norm_eq_abs]; exact hM _ (clampT_mem hT.le _) z.2
  have hΦeq : ∀ z : ℝ × UnitAddTorus (Fin d), z.1 ∈ Ioo 0 T → Φ z = φ.toCylinder z := by
    intro z hz
    simp only [hΦ]
    rw [clampT_of_mem ⟨hz.1.le, hz.2.le⟩]
  have hfeq : ∀ z : ℝ × UnitAddTorus (Fin d), z.1 ∈ Ioo 0 T → f z = χ z.1 := by
    intro z hz; simp only [hf]; rw [clampT_of_mem ⟨hz.1.le, hz.2.le⟩]
  have hf'eq : ∀ z : ℝ × UnitAddTorus (Fin d), z.1 ∈ Ioo 0 T → f' z = deriv χ z.1 := by
    intro z hz; simp only [hf']; rw [clampT_of_mem ⟨hz.1.le, hz.2.le⟩]
  set ψ := cutTest φ χ hχ with hψ
  have hψt : ψ.InteriorTime T := ⟨fun x => by
      show χ 0 * φ (0, x) = 0
      rw [hφ.1 x, mul_zero], fun x => by
      show χ T * φ (T, x) = 0
      rw [hφ.2 x, mul_zero]⟩
  obtain ⟨-, i2, i3⟩ := htime ψ hψt
  -- bounds for the time derivative of `φ`
  obtain ⟨Kt, hKt⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T (d := d))
  have hφtm : AEStronglyMeasurable φ.timeDeriv cyl := (φ.timeDeriv_memLp_top T).aestronglyMeasurable
  -- integrability of the pieces of `u ψ_t`
  have hP1 : Integrable (fun z => u z * (f' z * Φ z)) cyl :=
    hu.mul_bdd (c := L' * M) (hf'm.mul hΦm).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hL' z) (hΦb z) (norm_nonneg _) ((norm_nonneg _).trans (hL' z)))
  have hP2 : Integrable (fun z => u z * (f z * φ.timeDeriv z)) cyl :=
    hu.mul_bdd (c := L * Kt) (hfm.aestronglyMeasurable.mul hφtm) (by
      filter_upwards [hKt] with z hz
      rw [norm_mul]
      exact mul_le_mul (hL z) hz (norm_nonneg _) ((norm_nonneg _).trans (hL z)))
  have e1 : (fun z => u z * (f' z * Φ z)) =ᵐ[cyl]
      (fun z => u z * (deriv χ z.1 * φ.toCylinder z)) := by
    filter_upwards [hslab] with z hz
    rw [hf'eq z hz, hΦeq z hz]
  have e2 : (fun z => u z * (f z * φ.timeDeriv z)) =ᵐ[cyl]
      (fun z => (χ z.1 * u z) * φ.timeDeriv z) := by
    filter_upwards [hslab] with z hz
    rw [hfeq z hz]; ring
  have hu1 : Integrable (fun z => u z * (deriv χ z.1 * φ.toCylinder z)) cyl := hP1.congr e1
  have hu2 : Integrable (fun z => (χ z.1 * u z) * φ.timeDeriv z) cyl := hP2.congr e2
  have hX : ∫ z, u z * ψ.timeDeriv z ∂cyl =
      (∫ z, u z * (deriv χ z.1 * φ.toCylinder z) ∂cyl) +
        ∫ z, (χ z.1 * u z) * φ.timeDeriv z ∂cyl := by
    have : (fun z => u z * ψ.timeDeriv z) = fun z => u z * (deriv χ z.1 * φ.toCylinder z) +
        (χ z.1 * u z) * φ.timeDeriv z := by
      funext z; rw [hψ, cutTest_timeDeriv]; ring
    rw [this, integral_add hu1 hu2]
  -- the integral of `Ψ = f Φ` against `τ`
  set Ψ : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => f z * Φ z with hΨ
  have hΨm : Measurable Ψ := hfm.mul hΦm
  have hΨb : ∀ z, ‖Ψ z‖ ≤ L * M := fun z => by
    rw [hΨ, norm_mul]
    exact mul_le_mul (hL z) (hΦb z) (norm_nonneg _) ((norm_nonneg _).trans (hL z))
  have hsplit := integral_split hτ0 hΨm (M := L * M) (fun z _ => hΨb z)
  have hΨψ : ∫ᵛ z, Ψ z ∂•τ = ∫ᵛ z, ψ.toCylinder z ∂•τ := by
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_variation hτ0] with z hz
    show f z * Φ z = ψ.toCylinder z
    rw [hψ, cutTest_toCylinder, hfeq z hz, hΦeq z hz]
  -- the integral of `Φ` against the new measure
  obtain ⟨hAi, hAeq⟩ := integral_withDensity_signed τs hfm hΦm hL hΦb
  have hBi : ((cyl).withDensityᵥ (fun z => f z * n z + f' z * u z)).Integrable Φ :=
    integrable_withDensityᵥ_bounded hh hΦm.aestronglyMeasurable (Eventually.of_forall hΦb)
  have hBeq := integral_withDensityᵥ_bounded hh hΦm.aestronglyMeasurable
    (Eventually.of_forall hΦb)
  have hPdef : timeProductMeasure T χ u τ =
      VectorMeasure.withDensity τs f (ContinuousLinearMap.lsmul ℝ ℝ) +
        (cyl).withDensityᵥ (fun z => f z * n z + f' z * u z) := rfl
  have hPint : (timeProductMeasure T χ u τ).Integrable Φ := by
    rw [hPdef]; exact hAi.add_vectorMeasure hBi
  have hPeq : ∫ᵛ z, Φ z ∂•(timeProductMeasure T χ u τ) =
      (∫ᵛ z, f z * Φ z ∂•τs) + ∫ z, Φ z * (f z * n z + f' z * u z) ∂cyl := by
    rw [hPdef, VectorMeasure.integral_add_vectorMeasure hAi hBi, hAeq, hBeq]
  have hs1 : Integrable (fun z => Ψ z * n z) cyl :=
    hnint.bdd_mul (c := L * M) hΨm.aestronglyMeasurable (Eventually.of_forall hΨb)
  have hsum : ∫ z, Φ z * (f z * n z + f' z * u z) ∂cyl =
      (∫ z, Ψ z * n z ∂cyl) + ∫ z, u z * (f' z * Φ z) ∂cyl := by
    rw [← integral_add hs1 hP1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hΨ]; ring
  have hY : ∫ z, u z * (f' z * Φ z) ∂cyl =
      ∫ z, u z * (deriv χ z.1 * φ.toCylinder z) ∂cyl := integral_congr_ae e1
  -- conclusion for `Φ`
  have hmain : ∫ᵛ z, Φ z ∂•(timeProductMeasure T χ u τ) =
      -(∫ z, (χ z.1 * u z) * φ.timeDeriv z ∂cyl) := by
    rw [hPeq, hsum, hY]
    have h3 : ∫ᵛ z, ψ.toCylinder z ∂•τ = -(∫ z, u z * ψ.timeDeriv z ∂cyl) := i3
    rw [hX] at h3
    have h4 : ∫ᵛ z, Ψ z ∂•τ = (∫ᵛ z, Ψ z ∂•τs) + ∫ z, Ψ z * n z ∂cyl := hsplit
    rw [hΨψ, h3] at h4
    simp only [hΨ] at h4 ⊢
    linarith
  -- transfer from `Φ` to `φ`
  have hPnull := timeProductMeasure_variation_null (τ := τ) hT hχ hu hτ0
  have hPae : Φ =ᵐ[(timeProductMeasure T χ u τ).variation] φ.toCylinder := by
    filter_upwards [ae_mem_Ioo_variation hPnull] with z hz using hΦeq z hz
  refine ⟨?_, hu2, ?_⟩
  · change Integrable φ.toCylinder (timeProductMeasure T χ u τ).variation
    exact (show Integrable Φ (timeProductMeasure T χ u τ).variation from hPint).congr hPae
  · rw [← hmain]
    exact (VectorMeasure.integral_congr_ae hPae).symm

/-- The spatial derivatives of the cut-off test `χ(t) φ`. -/
theorem cutTest_spaceDeriv (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (i : Fin d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (cutTest φ χ hχ).spaceDeriv i z = χ z.1 * φ.spaceDeriv i z := by
  have hp : DifferentiableAt ℝ φ (z.1, torusSection d z.2) :=
    φ.contDiff.differentiable (by norm_num) _
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1)
      (deriv χ z.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
      (z.1, torusSection d z.2) :=
    ((hχ.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt (z.1, torusSection d z.2)
      hasFDerivAt_fst
  have h2 := h1.mul hp.hasFDerivAt
  change fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1 * φ p)
    (z.1, torusSection d z.2) (0, EuclideanSpace.single i 1) =
      χ z.1 * fderiv ℝ φ (z.1, torusSection d z.2) (0, EuclideanSpace.single i 1)
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1 * φ p) =
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1) * φ.toFun from rfl, h2.fderiv]
  simp

/-- **Product rule for anisotropic BV.** If `u ∈ BV` with gradient `g` and time measure `τ`, and
`χ` is `C¹`, then `χ(t) u` has anisotropic BV structure with gradient `χ(t) g` and time measure
`timeProductMeasure T χ u τ`, that is `χ τ + χ' u dz`. -/
theorem HasAnisotropicBV.mulTime {χ : ℝ → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hχ : ContDiff ℝ 1 χ)
    (h : HasAnisotropicBV T u g τ) :
    HasAnisotropicBV T (fun z => χ z.1 * u z) (fun z => χ z.1 • g z)
      (timeProductMeasure T χ u τ) := by
  obtain ⟨hT, hu, hg, hτ0, htime, hspace⟩ := h
  obtain ⟨L, hL⟩ := exists_bound_clamp (d := d) hT.le hχ.continuous
  have hfm := measurable_clamp (d := d) (T := T) hχ.continuous
  have hslab := ae_mem_Ioo_cyl d T
  have hbd : ∀ᵐ z ∂cylinderMeasure d T, ‖χ z.1‖ ≤ L := by
    filter_upwards [hslab] with z hz
    have := hL z
    rwa [clampT_of_mem ⟨hz.1.le, hz.2.le⟩] at this
  have hχm : AEStronglyMeasurable (fun z : ℝ × UnitAddTorus (Fin d) => χ z.1)
      (cylinderMeasure d T) := (hχ.continuous.comp continuous_fst).aestronglyMeasurable
  have hint : ∀ {w : ℝ × UnitAddTorus (Fin d) → ℝ}, Integrable w (cylinderMeasure d T) →
      Integrable (fun z => χ z.1 * w z) (cylinderMeasure d T) := fun hw =>
    hw.bdd_mul hχm hbd
  refine ⟨hT, hint hu, ?_, timeProductMeasure_variation_null hT hχ hu hτ0,
    fun φ hφ => timeProductMeasure_test hT hχ hu hτ0 htime φ hφ, fun i => ?_⟩
  · refine (hg.norm.const_mul L).mono' (hχm.smul hg.1) ?_
    filter_upwards [hbd] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · obtain ⟨i1, i2, i3⟩ := hspace i
    have hcoord : (fun z : ℝ × UnitAddTorus (Fin d) => (χ z.1 • g z) i) =
        fun z => χ z.1 * g z i := by
      funext z; simp
    rw [hcoord]
    refine ⟨hint i1, hint i2, fun φ => ?_⟩
    have h3 := i3 (cutTest φ χ hχ)
    simp only [cutTest_toCylinder, cutTest_spaceDeriv] at h3
    have e1 : (fun z => (χ z.1 * g z i) * φ.toCylinder z) =
        fun z => g z i * (χ z.1 * φ.toCylinder z) := by funext z; ring
    have e2 : (fun z => (χ z.1 * u z) * φ.spaceDeriv i z) =
        fun z => u z * (χ z.1 * φ.spaceDeriv i z) := by funext z; ring
    rw [e1, e2]
    exact h3

/-- **Lebesgue decomposition of the new time measure: singular part.** -/
theorem timeProductMeasure_singularPart {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) :
    (timeProductMeasure T χ u τ).singularPart (cylinderMeasure d T) =
      VectorMeasure.withDensity (τ.singularPart (cylinderMeasure d T))
        (fun z => χ (clampT T z.1)) (ContinuousLinearMap.lsmul ℝ ℝ) :=
  (SignedMeasure.eq_singularPart _ _
    (mutuallySingular_withDensity _ _ (integrable_singular_clamp (τ := τ) hT hχ)
      (SignedMeasure.mutuallySingular_singularPart τ _)) rfl).symm

/-- **Lebesgue decomposition of the new time measure: density.** The absolutely continuous
part of `(χ u)_t` is `χ u_t^{ac} + χ' u`. -/
theorem timeProductMeasure_rnDeriv {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T, (timeProductMeasure T χ u τ).rnDeriv (cylinderMeasure d T) z =
      χ z.1 * τ.rnDeriv (cylinderMeasure d T) z + deriv χ z.1 * u z := by
  have h := SignedMeasure.eq_rnDeriv (s := timeProductMeasure T χ u τ)
    (μ := cylinderMeasure d T) _ _ (integrable_density (τ := τ) hT hχ hu)
    (mutuallySingular_withDensity _ _ (integrable_singular_clamp (τ := τ) hT hχ)
      (SignedMeasure.mutuallySingular_singularPart τ _)) rfl
  filter_upwards [h.symm, ae_mem_Ioo_cyl d T] with z hz hz1
  rw [hz]
  simp only [clampT_of_mem (T := T) ⟨hz1.1.le, hz1.2.le⟩]

/-- The singular part of `χ τ` is `χ` times the singular part of `τ`, set by set. -/
theorem timeProductMeasure_singularPart_apply {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) (hτ0 : τ.variation (openCylinder d T)ᶜ = 0)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    (timeProductMeasure T χ u τ).singularPart (cylinderMeasure d T) A =
      ∫ᵛ z in A, χ z.1 ∂•(τ.singularPart (cylinderMeasure d T)) := by
  rw [timeProductMeasure_singularPart hT hχ hu,
    VectorMeasure.withDensity_apply (integrable_singular_clamp (τ := τ) hT hχ)]
  refine VectorMeasure.integral_congr_ae ?_
  rw [VectorMeasure.variation_restrict hA]
  have := ae_mem_Ioo_variation (singularPart_variation_null hτ0)
  filter_upwards [ae_restrict_of_ae this] with z hz
  simp only [clampT_of_mem (T := T) ⟨hz.1.le, hz.2.le⟩]

/-- A nonnegative function integrates to a nonnegative number against a nonnegative finite signed
measure. -/
theorem integral_nonneg_of_nonneg_signed {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    (hσ : 0 ≤ σ) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ ∫ᵛ x, φ x ∂•σ := by
  have h0 : 0 ≤[Set.univ] σ := (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2
    fun A _ _ => (VectorMeasure.le_iff.mp hσ) A (by assumption)
  set ν := σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0 with hν
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ MeasurableSet.univ]
    exact ENNReal.coe_lt_top
  have hσν : ν.toSignedMeasure = σ := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure σ h0
  rw [← hσν]
  have h := VectorMeasure.integral_toSignedMeasure (μ := ν) (f := φ)
  rw [← lsmul_real_flip, h]
  exact integral_nonneg hφ

variable {X : Type*} [MeasurableSpace X] in
/-- `∫ φ τ^ac dz ≤ ∫ φ dτ` for `φ ≥ 0` bounded and measurable, when the singular part of `τ` is
nonnegative. -/
theorem integral_mul_rnDeriv_le (μ : Measure X) [IsFiniteMeasure μ] (τ : SignedMeasure X)
    (hs : ∀ A : Set X, MeasurableSet A → 0 ≤ τ.singularPart μ A) {φ : X → ℝ}
    (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x) {C : ℝ} (hC : ∀ x, φ x ≤ C) :
    (∫ x, φ x * τ.rnDeriv μ x ∂μ) ≤ ∫ᵛ x, φ x ∂•τ := by
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hbd : ∀ x, ‖φ x‖ ≤ C := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ x)]; exact hC x
  have hsing : 0 ≤ τ.singularPart μ := VectorMeasure.le_iff.mpr fun A hA => by
    simpa using hs A hA
  have hi1 : (τ.singularPart μ).Integrable φ :=
    integrable_of_bounded_signed _ hφm.aestronglyMeasurable (Eventually.of_forall hbd)
  have hi2 : (μ.withDensityᵥ (τ.rnDeriv μ)).Integrable φ :=
    integrable_withDensityᵥ_bounded hrn hφm.aestronglyMeasurable (Eventually.of_forall hbd)
  have hdec : τ = τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) :=
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)).symm
  have hi : τ.Integrable φ := by rw [hdec]; exact hi1.add_vectorMeasure hi2
  have h1 : ∫ᵛ x, φ x ∂•τ = (∫ᵛ x, φ x ∂•(τ.singularPart μ)) +
      ∫ᵛ x, φ x ∂•(μ.withDensityᵥ (τ.rnDeriv μ)) := by
    conv_lhs => rw [hdec]
    exact VectorMeasure.integral_add_vectorMeasure hi1 hi2
  rw [h1, integral_withDensityᵥ_bounded hrn hφm.aestronglyMeasurable (Eventually.of_forall hbd)]
  have := integral_nonneg_of_nonneg_signed _ hsing hφ
  linarith

/-- **Nonnegative singular part is preserved by a nonnegative multiplier.** -/
theorem timeProductMeasure_singularPart_nonneg {χ : ℝ → ℝ} (hT : 0 < T) (hχ : ContDiff ℝ 1 χ)
    (hu : Integrable u (cylinderMeasure d T)) (hτ0 : τ.variation (openCylinder d T)ᶜ = 0)
    (hχ0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ χ t)
    (hs : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    0 ≤ (timeProductMeasure T χ u τ).singularPart (cylinderMeasure d T) A := by
  rw [timeProductMeasure_singularPart_apply hT hχ hu hτ0 hA]
  have hrestrict : 0 ≤ (τ.singularPart (cylinderMeasure d T)).restrict A := by
    refine VectorMeasure.le_iff.mpr fun B hB => ?_
    rw [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.restrict_apply _ hA hB]
    exact hs _ (hB.inter hA)
  have hnn : ∀ᵐ z ∂(τ.singularPart (cylinderMeasure d T)).variation, 0 ≤ χ z.1 := by
    filter_upwards [ae_mem_Ioo_variation (singularPart_variation_null hτ0)] with z hz
    exact hχ0 _ ⟨hz.1.le, hz.2.le⟩
  have hnn' : ∀ᵐ z ∂((τ.singularPart (cylinderMeasure d T)).restrict A).variation, 0 ≤ χ z.1 := by
    rw [VectorMeasure.variation_restrict hA]
    exact ae_restrict_of_ae hnn
  have : ∫ᵛ z in A, χ z.1 ∂•(τ.singularPart (cylinderMeasure d T)) =
      ∫ᵛ z, max (χ z.1) 0 ∂•((τ.singularPart (cylinderMeasure d T)).restrict A) := by
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [hnn'] with z hz
    rw [max_eq_left hz]
  rw [this]
  exact integral_nonneg_of_nonneg_signed _ hrestrict fun z => le_max_right _ _

end Product

end

end AnalysisBase.BoundedVariation
