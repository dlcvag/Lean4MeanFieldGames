/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceCutoff

/-! # The Green pairing of a cutoff field

The pairing `Bᵢⱼ(Φ) = ∫_Ω ½ (uᵢ ∂ⱼΦ + uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ` of a field `u` with symmetric gradient
`ε` on `Ω` is defined for every smooth `Φ` with compact support, and the product rule of
`DeformationTraceCutoff` becomes `Bᵢⱼ^{χ u}(Φ) = Bᵢⱼ^{u}(χ Φ)`: the pairing of the cutoff field
`χ u`, read on an open set `Ω'` that agrees with `Ω` near `tsupport χ`, with `Φ`, is the pairing
of `u` with `χ Φ` (Temam and Strang, *Functions of bounded deformation* (1980), step (1) of the
proof of Theorem 1.1, localized by a cutoff).

* `strainPairing Ω u ε i j Φ`: the pairing `Bᵢⱼ(Φ)`.
* `HasBDDerivative.cutoff_pairing`: `Bᵢⱼ^{χ u}(Φ) = Bᵢⱼ^{u}(χ Φ)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The Green pairing `∫_Ω ½ (uᵢ ∂ⱼΦ + uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ`. -/
def strainPairing (Ω : Set (E d)) (u : E d → E d) (ε : Fin d → Fin d → SignedMeasure (E d))
    (i j : Fin d) (Φ : E d → ℝ) : ℝ :=
  (∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) + ∫ᵛ x, Φ x ∂• ε i j

/-- **The pairing of a cutoff field is the pairing of the field with the cutoff test.** -/
theorem HasBDDerivative.cutoff_pairing {Ω Ω' W : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (hε : HasBDDerivative Ω u ε)
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hW : Ω ∩ W = Ω' ∩ W) {χ : E d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W)
    {Φ : E d → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (i j : Fin d) :
    strainPairing Ω' (fun x => χ x • u x) (cutoffStrain Ω χ u ε) i j Φ =
      strainPairing Ω u ε i j (fun x => χ x * Φ x) := by
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hχm : Measurable χ := hχ.continuous.measurable
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  obtain ⟨Bχ, hBχ⟩ := hχ.continuous.norm.bounded_above_of_compact_support hχc.norm
  obtain ⟨BΦ, hBΦ⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
  have hBχ' : ∀ x, ‖χ x‖ ≤ Bχ := fun x => by simpa using hBχ x
  have hBΦ' : ∀ x, ‖Φ x‖ ≤ BΦ := fun x => by simpa using hBΦ x
  have hΩK : Ω' ∩ K = Ω ∩ K := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have : x ∈ Ω' ∩ W := ⟨hx1, hχW hx2⟩
      rw [← hW] at this
      exact ⟨this.1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      have : x ∈ Ω ∩ W := ⟨hx1, hχW hx2⟩
      rw [hW] at this
      exact ⟨this.1, hx2⟩
  have hfin : volume (Ω ∩ K) < ⊤ := (measure_mono inter_subset_right).trans_lt hKc.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω ∩ K)) := ⟨by simpa using hfin⟩
  have hu1 := hε.1
  have hdχm : ∀ j, Measurable (coordDeriv χ j) := fun j =>
    (continuous_coordDeriv_of_contDiff hχ1 j).measurable
  have hgint : ∀ i j, Integrable (cutoffGradient χ u i j) (volume.restrict (Ω ∩ K)) := by
    intro i j
    have hΩint : Integrable u (volume.restrict (Ω ∩ K)) := hu1.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
    obtain ⟨Bj, -, hBj⟩ := exists_bound_coordDeriv hχ hχc j
    obtain ⟨Bi, -, hBi⟩ := exists_bound_coordDeriv hχ hχc i
    have h1 := integrable_component_mul hΩint i (hdχm j) hBj
    have h2 := integrable_component_mul hΩint j (hdχm i) hBi
    exact (h1.add h2).div_const 2
  unfold strainPairing
  obtain ⟨hI1, hE1⟩ := integral_withDensity_signed (ε i j) hχm hΦm hBχ' hBΦ'
  have hI2 : ((volume.restrict (Ω ∩ K)).withDensityᵥ (cutoffGradient χ u i j)).Integrable Φ :=
    integrable_withDensityᵥ_bounded (hgint i j) hΦm.aestronglyMeasurable
      (Eventually.of_forall hBΦ')
  have hE2 := integral_withDensityᵥ_bounded (hgint i j) hΦm.aestronglyMeasurable
    (Eventually.of_forall hBΦ')
  unfold cutoffStrain
  rw [VectorMeasure.integral_add_vectorMeasure hI1 hI2, hE1, hE2]
  obtain ⟨Bi, -, hBi⟩ := exists_bound_coordDeriv hχ hχc i
  obtain ⟨Bj, -, hBj⟩ := exists_bound_coordDeriv hχ hχc j
  obtain ⟨Bi', -, hBi'⟩ := exists_bound_coordDeriv hΦ hΦc i
  obtain ⟨Bj', -, hBj'⟩ := exists_bound_coordDeriv hΦ hΦc j
  have hΦdm : ∀ k, Measurable (coordDeriv Φ k) := fun k =>
    (continuous_coordDeriv_of_contDiff hΦ1 k).measurable
  set F : E d → ℝ := fun x => (u x i * (χ x * coordDeriv Φ j x) +
    u x j * (χ x * coordDeriv Φ i x)) / 2 with hF
  set G : E d → ℝ := fun x => (u x i * (Φ x * coordDeriv χ j x) +
    u x j * (Φ x * coordDeriv χ i x)) / 2 with hG
  have hFint : Integrable F (volume.restrict Ω) := by
    have h1 := integrable_component_mul hu1 i ((hχm.mul (hΦdm j)))
      (B := Bχ * Bj') (fun x => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (by simpa using hBχ' x) (hBj' x) (abs_nonneg _) ((norm_nonneg _).trans
          (hBχ' x)))
    have h2 := integrable_component_mul hu1 j ((hχm.mul (hΦdm i)))
      (B := Bχ * Bi') (fun x => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (by simpa using hBχ' x) (hBi' x) (abs_nonneg _) ((norm_nonneg _).trans
          (hBχ' x)))
    exact (h1.add h2).div_const 2
  have hGint : Integrable G (volume.restrict Ω) := by
    have h1 := integrable_component_mul hu1 i ((hΦm.mul (hdχm j)))
      (B := BΦ * Bj) (fun x => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (by simpa using hBΦ' x) (hBj x) (abs_nonneg _) ((norm_nonneg _).trans
          (hBΦ' x)))
    have h2 := integrable_component_mul hu1 j ((hΦm.mul (hdχm i)))
      (B := BΦ * Bi) (fun x => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (by simpa using hBΦ' x) (hBi x) (abs_nonneg _) ((norm_nonneg _).trans
          (hBΦ' x)))
    exact (h1.add h2).div_const 2
  have hF0 : ∀ x, x ∉ K → F x = 0 := fun x hx => by
    simp [hF, image_eq_zero_of_notMem_tsupport hx]
  have hG0 : ∀ x, x ∉ K → Φ x * cutoffGradient χ u i j x = 0 := fun x hx => by
    simp [cutoffGradient_eq_zero u i j hx]
  have hset : ∀ (S T : Set (E d)), MeasurableSet S → MeasurableSet T → S ∩ K = T ∩ K →
      ∀ H : E d → ℝ, (∀ x, x ∉ K → H x = 0) → ∫ x in S, H x = ∫ x in T, H x := by
    intro S T hS hT hST H hH
    rw [← integral_indicator hS, ← integral_indicator hT]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · have hiff : x ∈ S ↔ x ∈ T := by
        constructor
        · intro h
          have : x ∈ S ∩ K := ⟨h, hx⟩
          rw [hST] at this
          exact this.1
        · intro h
          have : x ∈ T ∩ K := ⟨h, hx⟩
          rw [← hST] at this
          exact this.1
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem (hiff.1 hxS)]
      · rw [indicator_of_notMem hxS, indicator_of_notMem (fun h => hxS (hiff.2 h))]
    · simp [indicator, hH x hx]
  have hLF : ∀ x, ((χ x • u x) i * coordDeriv Φ j x +
      (χ x • u x) j * coordDeriv Φ i x) / 2 = F x := fun x => by
    simp only [hF, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hLF]
  rw [hset Ω' Ω hΩ'.measurableSet hΩ.measurableSet hΩK F hF0]
  have hsplit : ∫ x in Ω, (u x i * coordDeriv (fun y => χ y * Φ y) j x +
      u x j * coordDeriv (fun y => χ y * Φ y) i x) / 2 = (∫ x in Ω, F x) + ∫ x in Ω, G x := by
    rw [← integral_add hFint hGint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e1 := coordDeriv_cutoff_mul hχ1 hΦ1 j x
    have e2 := coordDeriv_cutoff_mul hχ1 hΦ1 i x
    simp only [hF, hG, e1, e2]
    ring
  have hGeq : ∫ x in Ω ∩ K, Φ x * cutoffGradient χ u i j x = ∫ x in Ω, G x := by
    rw [hset (Ω ∩ K) Ω (hΩ.measurableSet.inter hKm) hΩ.measurableSet
      (by rw [inter_assoc, inter_self]) _ hG0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hG, cutoffGradient]
    ring
  rw [hGeq, hsplit]
  ring

end

end AnalysisBase.BoundedVariation
