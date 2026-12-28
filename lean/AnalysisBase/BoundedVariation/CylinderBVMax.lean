/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVMaxSpace
import AnalysisBase.BoundedVariation.CylinderBVMaxOrder
import AnalysisBase.BoundedVariation.CylinderBVSliceLower
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.Sobolev.CylinderPositivity

/-!
# The maximum of two anisotropic BV functions on the cylinder

For `u₁, u₂` with `HasAnisotropicBV` the maximum `max u₁ u₂` has `HasAnisotropicBV`, with spatial
gradient `maxGrad` (that of `u₁` where `u₂ < u₁` and that of `u₂` elsewhere) and a time measure
obtained as the weak limit of the forward difference quotients of the maximum.

If the time measures of `u₁` and `u₂` have nonnegative singular parts, the time measure `τ̃` of the
maximum satisfies `τ̃ ≥ b dz` with `b = a₁` on `{u₂ < u₁}` and `b = a₂` elsewhere, where `a_i` is
the density of the absolutely continuous part of `τ_i`. This gives that the singular part of `τ̃` is
nonnegative and `ã ≥ b` almost everywhere (`cor:bv-chain` of Gomes and Üçer, in the form used by
`max-of-subsolutions`).

* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_exists`
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_ge`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Limit

variable {d : ℕ} {T : ℝ}

theorem measure_openCylinder_compl (d : ℕ) (T : ℝ) :
    cylinderMeasure d T (openCylinder d T)ᶜ = 0 := by
  unfold openCylinder
  rw [cylinderMeasure_eq_restrict, Measure.restrict_apply (measurableSet_Ioo.prod
    MeasurableSet.univ).compl, compl_inter_self]
  exact measure_empty

theorem withDensityᵥ_variation_null {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    ((cylinderMeasure d T).withDensityᵥ f).variation (openCylinder d T)ᶜ = 0 := by
  have hm : MeasurableSet (openCylinder d T)ᶜ :=
    (measurableSet_Ioo.prod MeasurableSet.univ).compl
  rw [Measure.variation_withDensityᵥ hf, withDensity_apply _ hm,
    Measure.restrict_eq_zero.mpr (measure_openCylinder_compl d T), lintegral_zero_measure]

theorem withDensityᵥ_variation_univ {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    (((cylinderMeasure d T).withDensityᵥ f).variation univ).toReal =
      ∫ z, ‖f z‖ ∂cylinderMeasure d T := by
  rw [Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_norm_eq_lintegral_enorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun z => norm_nonneg _)]

/-- **A weak limit of difference quotients.** If the `L¹` norms of the forward difference
quotients of `w` are bounded, then along a sequence `h_n → 0⁺` the quotients converge, against
every test vanishing on the time faces, to a signed measure carried by the open cylinder. -/
theorem exists_measure_limit_of_quot (hT : 0 < T) {w : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw : Integrable w (cylinderMeasure d T)) {C : ℝ}
    (hC : ∀ h : ℝ, 0 < h → ∫ z, ‖timeQuot T h w z‖ ∂cylinderMeasure d T ≤ C) :
    ∃ (k : ℕ → ℝ) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))), (∀ n, 0 < k n) ∧
      Tendsto k atTop (𝓝 0) ∧ σ.variation (openCylinder d T)ᶜ = 0 ∧
      ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        σ.Integrable φ.toCylinder ∧
        Tendsto (fun n => ∫ z, φ.toCylinder z * timeQuot T (k n) w z ∂cylinderMeasure d T)
          atTop (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)) := by
  set c : ℝ := min T 1 with hc
  have hc0 : 0 < c := lt_min hT one_pos
  let h : ℕ → ℝ := fun n => c / ((n : ℝ) + 2)
  have hh0 : ∀ n, 0 < h n := fun n => by positivity
  have hhlim : Tendsto h atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun n => ?_
    simp [h]
  let ρ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)) := fun n =>
    (cylinderMeasure d T).withDensityᵥ (timeQuot T (h n) w)
  have hρi : ∀ n, Integrable (timeQuot T (h n) w) (cylinderMeasure d T) := fun n =>
    timeQuot_integrable hw (hh0 n)
  obtain ⟨k, σ, hk, hσ, hlim⟩ := exists_subseq_measure_limit hT ρ (C := C)
    (fun n => withDensityᵥ_variation_null (hρi n))
    (fun n => (withDensityᵥ_variation_univ (hρi n)).trans_le (hC _ (hh0 n)))
  refine ⟨fun n => h (k n), σ, fun n => hh0 _, hhlim.comp hk.tendsto_atTop, hσ, fun φ hφ => ?_⟩
  obtain ⟨hint, htend⟩ := hlim φ hφ
  refine ⟨hint, htend.congr fun n => ?_⟩
  obtain ⟨M, hM⟩ := exists_bound_toCylinder φ T
  have hae : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  exact integral_withDensityᵥ_bounded (hρi (k n)) (continuous_toCylinder φ).aestronglyMeasurable
    (C := M) (hae.mono fun z hz => hM z ⟨hz.1.le, hz.2.le⟩)

end Limit

section Existence

variable {d : ℕ} {T : ℝ} {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ₁ τ₂ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The difference quotient of a maximum is bounded by the sum of the difference quotients. -/
theorem norm_timeQuot_max_le (T h : ℝ) (u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ) (hh : 0 < h)
    (z : ℝ × UnitAddTorus (Fin d)) :
    ‖timeQuot T h (fun z => max (u₁ z) (u₂ z)) z‖ ≤
      ‖timeQuot T h u₁ z‖ + ‖timeQuot T h u₂ z‖ := by
  unfold timeQuot
  by_cases hz : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))
  · simp only [indicator_of_mem hz, Real.norm_eq_abs, abs_div, abs_of_pos hh]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have := abs_max_sub_max_le_max (u₁ (z.1 + h, z.2)) (u₂ (z.1 + h, z.2)) (u₁ z) (u₂ z)
    exact this.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))
  · simp [indicator_of_notMem hz]

/-- The forward difference quotient of a maximum dominates that of the larger function. -/
theorem timeQuot_max_ge (T h : ℝ) (u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ) (hh : 0 < h)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (if u₂ z < u₁ z then timeQuot T h u₁ z else timeQuot T h u₂ z) ≤
      timeQuot T h (fun z => max (u₁ z) (u₂ z)) z := by
  unfold timeQuot
  by_cases hz : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))
  · simp only [indicator_of_mem hz]
    by_cases hlt : u₂ z < u₁ z
    · simp only [hlt, ite_true]
      refine div_le_div_of_nonneg_right ?_ hh.le
      rw [max_eq_left hlt.le]
      linarith [le_max_left (u₁ (z.1 + h, z.2)) (u₂ (z.1 + h, z.2))]
    · simp only [hlt, ite_false]
      refine div_le_div_of_nonneg_right ?_ hh.le
      rw [max_eq_right (not_lt.mp hlt)]
      linarith [le_max_right (u₁ (z.1 + h, z.2)) (u₂ (z.1 + h, z.2))]
  · simp [indicator_of_notMem hz]

theorem aestronglyMeasurable_maxGrad (hu₁ : AEMeasurable u₁ (cylinderMeasure d T))
    (hu₂ : AEMeasurable u₂ (cylinderMeasure d T))
    (hg₁ : AEStronglyMeasurable g₁ (cylinderMeasure d T))
    (hg₂ : AEStronglyMeasurable g₂ (cylinderMeasure d T)) :
    AEStronglyMeasurable (maxGrad u₁ u₂ g₁ g₂) (cylinderMeasure d T) := by
  classical
  have hs : NullMeasurableSet {z | u₂ z < u₁ z} (cylinderMeasure d T) :=
    nullMeasurableSet_lt hu₂ hu₁
  have := AEStronglyMeasurable.piecewise hs hg₁.restrict hg₂.restrict
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp [Set.piecewise, maxGrad]

theorem integrable_maxGrad (hu₁ : Integrable u₁ (cylinderMeasure d T))
    (hu₂ : Integrable u₂ (cylinderMeasure d T)) (hg₁ : Integrable g₁ (cylinderMeasure d T))
    (hg₂ : Integrable g₂ (cylinderMeasure d T)) :
    Integrable (maxGrad u₁ u₂ g₁ g₂) (cylinderMeasure d T) := by
  refine (hg₁.norm.add hg₂.norm).mono' (aestronglyMeasurable_maxGrad hu₁.aemeasurable
    hu₂.aemeasurable hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rcases maxGrad_eq_or (u₁ := u₁) (u₂ := u₂) g₁ g₂ z with h | h
  · rw [h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- **Existence of the time measure of a maximum**, with the sequence of difference quotients
that produces it. -/
theorem HasAnisotropicBV.max_exists_aux (h₁ : HasAnisotropicBV T u₁ g₁ τ₁)
    (h₂ : HasAnisotropicBV T u₂ g₂ τ₂) :
    ∃ (k : ℕ → ℝ) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))), (∀ n, 0 < k n) ∧
      Tendsto k atTop (𝓝 0) ∧
      HasAnisotropicBV T (fun z => max (u₁ z) (u₂ z)) (maxGrad u₁ u₂ g₁ g₂) σ ∧
      ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        Tendsto (fun n => ∫ z, φ.toCylinder z *
          timeQuot T (k n) (fun z => max (u₁ z) (u₂ z)) z ∂cylinderMeasure d T) atTop
          (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)) := by
  obtain ⟨hT, hu₁, hg₁, hτ₁, ht₁, hs₁⟩ := h₁
  obtain ⟨-, hu₂, hg₂, hτ₂, ht₂, hs₂⟩ := h₂
  have hw : Integrable (fun z => max (u₁ z) (u₂ z)) (cylinderMeasure d T) := hu₁.sup hu₂
  have hq : ∀ {h : ℝ}, 0 < h → ∫ z, ‖timeQuot T h (fun z => max (u₁ z) (u₂ z)) z‖
      ∂cylinderMeasure d T ≤ (τ₁.variation univ).toReal + (τ₂.variation univ).toReal :=
    fun {h} hh => by
    have b1 := timeQuot_l1_le hT hu₁ hτ₁ ht₁ hh
    have b2 := timeQuot_l1_le hT hu₂ hτ₂ ht₂ hh
    have i1 := (timeQuot_integrable hu₁ hh).norm
    have i2 := (timeQuot_integrable hu₂ hh).norm
    calc ∫ z, ‖timeQuot T h (fun z => max (u₁ z) (u₂ z)) z‖ ∂cylinderMeasure d T
        ≤ ∫ z, (‖timeQuot T h u₁ z‖ + ‖timeQuot T h u₂ z‖) ∂cylinderMeasure d T :=
          integral_mono (timeQuot_integrable hw hh).norm (i1.add i2)
            (fun z => norm_timeQuot_max_le T h u₁ u₂ hh z)
      _ = ∫ z, ‖timeQuot T h u₁ z‖ ∂cylinderMeasure d T +
            ∫ z, ‖timeQuot T h u₂ z‖ ∂cylinderMeasure d T := integral_add i1 i2
      _ ≤ _ := add_le_add b1 b2
  obtain ⟨k, σ, hk0, hklim, hσ, hlim⟩ := exists_measure_limit_of_quot hT hw (fun h hh => hq hh)
  refine ⟨k, σ, hk0, hklim, ⟨hT, hw, integrable_maxGrad hu₁ hu₂ hg₁ hg₂, hσ, ?_,
    hasWeakSpaceDeriv_max_grad hs₁ hs₂⟩, fun φ hφ => (hlim φ hφ).2⟩
  intro φ hφ
  obtain ⟨hint, htend⟩ := hlim φ hφ
  have hpair := (tendsto_integral_timeQuot_mul hT hw φ hφ).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hklim, Eventually.of_forall hk0⟩)
  exact ⟨hint, AnalysisBase.Sobolev.Cylinder.integrable_mul_test hw (φ.timeDeriv_memLp_top T),
    tendsto_nhds_unique htend hpair⟩

/-- **The maximum of two anisotropic BV functions is anisotropic BV.** -/
theorem HasAnisotropicBV.max_exists (h₁ : HasAnisotropicBV T u₁ g₁ τ₁)
    (h₂ : HasAnisotropicBV T u₂ g₂ τ₂) :
    ∃ τm : SignedMeasure (ℝ × UnitAddTorus (Fin d)),
      HasAnisotropicBV T (fun z => max (u₁ z) (u₂ z)) (maxGrad u₁ u₂ g₁ g₂) τm := by
  obtain ⟨-, σ, -, -, hσ, -⟩ := HasAnisotropicBV.max_exists_aux h₁ h₂
  exact ⟨σ, hσ⟩

end Existence

end

end AnalysisBase.BoundedVariation
