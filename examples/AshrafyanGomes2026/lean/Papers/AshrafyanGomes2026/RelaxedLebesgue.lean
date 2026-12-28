/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RelaxedRepresent

/-!
# The Lebesgue decomposition of the relaxed energy

* `energyB_lebesgue` (lines 1146–1155 of `main_lipschitz_final.tex`): if the measure `μ`
  representing `TD²ψ` splits as `g ℒ² ⌊Ω + μˢ` with `g ∈ L¹(Ω; ℝ²)` and `μˢ` singular with respect
  to Lebesgue measure, then `𝒥[ψ] = π⁻¹ ∫_Ω |g| + π⁻¹ |μˢ|(Ω)`.

The proof splits the plane along a Lebesgue-null set `S` that carries `|μˢ|`: on `S` the measure
`μ` agrees with `μˢ`, off `S` with `g ℒ² ⌊Ω`, so the total variations add.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory

namespace Lebesgue

/-- The field `p ↦ (g₁ p, g₂ p)` written through `toPlane` is `Relaxed.fld g₁ g₂`. -/
theorem toPlane_eq_fld (g₁ g₂ : ℝ × ℝ → ℝ) :
    (fun p => toPlane (g₁ p, g₂ p)) = Relaxed.fld g₁ g₂ := by
  funext p
  ext i
  fin_cases i <;> simp [toPlane]

/-- If two vector measures agree on every measurable subset of a measurable set `s`, their total
variations agree on `s`. -/
theorem variation_eq_of_agree {μ ν : VectorMeasure (ℝ × ℝ) Plane} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (h : ∀ t, MeasurableSet t → μ (t ∩ s) = ν (t ∩ s)) :
    μ.variation s = ν.variation s := by
  have hr : μ.restrict s = ν.restrict s := by
    ext t ht
    rw [VectorMeasure.restrict_apply _ hs ht, VectorMeasure.restrict_apply _ hs ht, h t ht]
  have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m Set.univ)
    (VectorMeasure.variation_restrict (μ := μ) hs)
  have h2 := congrArg (fun m : Measure (ℝ × ℝ) => m Set.univ)
    (VectorMeasure.variation_restrict (μ := ν) hs)
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1 h2
  rw [← h1, ← h2, hr]

/-- A vector measure whose total variation vanishes on `s` vanishes on subsets of `s`. -/
theorem apply_inter_eq_zero {μ : VectorMeasure (ℝ × ℝ) Plane} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (h0 : μ.variation s = 0) (t : Set (ℝ × ℝ)) (ht : MeasurableSet t) :
    μ (t ∩ s) = 0 :=
  (VectorMeasure.variation_apply_eq_zero hs).1 h0 _ Set.inter_subset_right (ht.inter hs)

/-- The total variation of `g ℒ² ⌊Ω` is `∫_Ω |g|`. -/
theorem variation_densityMeasure_univ {Ω : Set (ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) :
    (Relaxed.densityMeasure Ω g₁ g₂).variation Set.univ =
      ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) := by
  rw [Relaxed.variation_densityMeasure h₁ h₂ _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_norm_eq_lintegral_enorm (Relaxed.integrable_fld h₁ h₂)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [← Real.sqrt_sq (norm_nonneg (Relaxed.fld g₁ g₂ p)), Relaxed.norm_fld_sq]

end Lebesgue

/-- **Section 5.1**, lines 1146–1155, the Lebesgue decomposition of the relaxed energy: if the
measure `μ` representing `TD²ψ` is `g ℒ² ⌊Ω + μˢ` with `g = (g₁, g₂) ∈ L¹(Ω; ℝ²)` and `μˢ`
singular with respect to Lebesgue measure, then
`𝒥[ψ] = π⁻¹ ∫_Ω |g| + π⁻¹ |μˢ|(Ω)`. -/
theorem energyB_lebesgue {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : MemW11 Ω ψ)
    {μ μs : VectorMeasure (ℝ × ℝ) Plane} {g₁ g₂ : ℝ × ℝ → ℝ} (hμ : RepresentsTD2 Ω ψ μ)
    (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hdec : μ = (volume.restrict Ω).withDensityᵥ (fun p => toPlane (g₁ p, g₂ p)) + μs)
    (hs : μs.variation ⟂ₘ volume) :
    energyB Ω ψ = ENNReal.ofReal π⁻¹ *
      (ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) + μs.variation Set.univ) := by
  set ν := Relaxed.densityMeasure Ω g₁ g₂ with hν
  have hdec' : μ = ν + μs := by
    rw [hdec, Lebesgue.toPlane_eq_fld]
    rfl
  obtain ⟨T, hT, hμsT, hvolT⟩ := hs
  -- `S = Tᶜ` is Lebesgue-null and carries `|μˢ|`.
  have hS : MeasurableSet Tᶜ := hT.compl
  have hνS : ν.variation Tᶜ = 0 := by
    rw [hν, Relaxed.variation_densityMeasure hg₁ hg₂ _ hS]
    refine setLIntegral_measure_zero _ _ ?_
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hvolT.le) bot_le
  have hμS : μ.variation Tᶜ = μs.variation Tᶜ := by
    refine Lebesgue.variation_eq_of_agree hS fun t ht => ?_
    rw [hdec', add_apply, Lebesgue.apply_inter_eq_zero hS hνS t ht, zero_add]
  have hμT : μ.variation T = ν.variation T := by
    refine Lebesgue.variation_eq_of_agree hT fun t ht => ?_
    rw [hdec', add_apply, Lebesgue.apply_inter_eq_zero hT hμsT t ht, add_zero]
  have hμs_univ : μs.variation Set.univ = μs.variation Tᶜ := by
    rw [← measure_add_measure_compl hT, hμsT, zero_add]
  have hν_univ : ν.variation Set.univ = ν.variation T := by
    rw [← measure_add_measure_compl hT, hνS, add_zero]
  have hμ_univ : μ.variation Set.univ = ν.variation Set.univ + μs.variation Set.univ := by
    rw [← measure_add_measure_compl hT, hμT, hμS, hμs_univ, hν_univ]
  rw [energyB, ← (representsTD2_iff hΩ hψ).2.1 μ hμ, hμ_univ,
    Lebesgue.variation_densityMeasure_univ hg₁ hg₂]

end CrowdCollision
