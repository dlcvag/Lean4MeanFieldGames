/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationCutoff
import AnalysisBase.BoundedVariation.CylinderBVDensity
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.BoundedVariation.SignedIntegral

/-! # The product rule for the strain measure of a cutoff field

If `u` has symmetric gradient the measures `εᵢⱼ` on an open set `Ω`, and `χ` is smooth with compact
support, then `χ u` has symmetric gradient
`χ εᵢⱼ + ½ (uᵢ ∂ⱼχ + uⱼ ∂ᵢχ) dx` (the second term restricted to `Ω ∩ tsupport χ`). Moreover the
result may be read on another open set `Ω'` that agrees with `Ω` on an open set `W` containing
`tsupport χ`: the cutoff only sees the neighbourhood of its support (Temam and Strang, *Functions
of bounded deformation* (1980), the localization to a chart in step (1) of the proof of
Theorem 1.1).

* `cutoffStrain`: the measure `χ εᵢⱼ + ½ (uᵢ ∂ⱼχ + uⱼ ∂ᵢχ) dx`.
* `HasBDDerivative.cutoff`: `χ u` has strain `cutoffStrain` on `Ω'`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The coordinate derivatives of a smooth function of compact support are bounded. -/
theorem exists_bound_coordDeriv {χ : E d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (j : Fin d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |coordDeriv χ j x| ≤ K := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨K, hK⟩ := (continuous_coordDeriv_of_contDiff hχ1 j).bounded_above_of_compact_support
    (hχc.fderiv_apply ℝ _)
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  have := hK x
  simp only [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The coordinate derivative of a function vanishes off its topological support. -/
theorem coordDeriv_eq_zero_of_notMem_tsupport_cutoff {χ : E d → ℝ} {x : E d} (hx : x ∉ tsupport χ)
    (j : Fin d) : coordDeriv χ j x = 0 := by
  unfold coordDeriv
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

/-- A signed measure carried by `Ω` gives no mass to `{f ≠ 0}` outside `Ω`: the measure with
density `f` vanishes on `A` if `f = 0` on `Ω ∩ A`. -/
theorem signedWithDensity_apply_eq_zero {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hσ : ∀ B, MeasurableSet B → Disjoint B Ω → σ B = 0) {f : X → ℝ}
    (hfm : Measurable f) {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) {A : Set X} (hA : MeasurableSet A)
    (hfz : ∀ x ∈ Ω, x ∈ A → f x = 0) :
    VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ) A = 0 := by
  set j := σ.toJordanDecomposition with hj
  haveI := j.posPart_finite
  haveI := j.negPart_finite
  have hσj : σ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
    rfl
  have hf1 : Integrable f j.posPart :=
    Integrable.of_bound hfm.aestronglyMeasurable L (Eventually.of_forall hL)
  have hf2 : Integrable f j.negPart :=
    Integrable.of_bound hfm.aestronglyMeasurable L (Eventually.of_forall hL)
  have i1 : j.posPart.toSignedMeasure.Integrable f := by
    change Integrable f j.posPart.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact hf1
  have i2 : j.negPart.toSignedMeasure.Integrable f := by
    change Integrable f j.negPart.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact hf2
  obtain ⟨hP, hN⟩ := jordan_compl_eq_zero hΩ hσ
  have hz : ∀ ν : Measure X, ν Ωᶜ = 0 → ∫ x in A, f x ∂ν = 0 := by
    intro ν hν
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have : ∀ᵐ x ∂ν, x ∈ Ω := by
      rw [ae_iff]; exact hν
    filter_upwards [this] with x hx hxA using hfz x hx hxA
  rw [hσj, withDensity_sub _ _ i1 i2, withDensity_toSignedMeasure _ hf1,
    withDensity_toSignedMeasure _ hf2, sub_apply, withDensityᵥ_apply hf1 hA,
    withDensityᵥ_apply hf2 hA, hz _ hP, hz _ hN, sub_zero]

/-- The off-diagonal part of the strain of a cutoff field: `½ (uᵢ ∂ⱼχ + uⱼ ∂ᵢχ)`. -/
def cutoffGradient (χ : E d → ℝ) (u : E d → E d) (i j : Fin d) (x : E d) : ℝ :=
  (u x i * coordDeriv χ j x + u x j * coordDeriv χ i x) / 2

/-- **The strain measure of a cutoff field**: `χ εᵢⱼ + ½ (uᵢ ∂ⱼχ + uⱼ ∂ᵢχ) dx`, the second term
restricted to `Ω ∩ tsupport χ`. -/
def cutoffStrain (Ω : Set (E d)) (χ : E d → ℝ) (u : E d → E d)
    (ε : Fin d → Fin d → SignedMeasure (E d)) (i j : Fin d) : SignedMeasure (E d) :=
  VectorMeasure.withDensity (ε i j) χ (ContinuousLinearMap.lsmul ℝ ℝ) +
    (volume.restrict (Ω ∩ tsupport χ)).withDensityᵥ (cutoffGradient χ u i j)

theorem cutoffGradient_comm (χ : E d → ℝ) (u : E d → E d) (i j : Fin d) :
    cutoffGradient χ u i j = cutoffGradient χ u j i := by
  funext x
  unfold cutoffGradient
  ring

theorem cutoffGradient_eq_zero {χ : E d → ℝ} (u : E d → E d) (i j : Fin d) {x : E d}
    (hx : x ∉ tsupport χ) : cutoffGradient χ u i j x = 0 := by
  unfold cutoffGradient
  simp [coordDeriv_eq_zero_of_notMem_tsupport_cutoff hx]

/-- A signed measure whose variation vanishes off `Ω` gives no mass to sets disjoint from `Ω`. -/
theorem signed_apply_eq_zero_of_variation {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {Ω B : Set X} (h : σ.variation Ωᶜ = 0) (hB : MeasurableSet B) (hBΩ : Disjoint B Ω) :
    σ B = 0 := by
  have h1 := σ.enorm_measure_le_variation B
  have h2 : σ.variation B ≤ σ.variation Ωᶜ :=
    measure_mono fun x hx => Set.disjoint_left.1 hBΩ hx
  rw [h] at h2
  exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1 (h1.trans h2))

/-- The component `uᵢ` of an integrable field times a bounded measurable function is integrable. -/
theorem integrable_component_mul {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (i : Fin d) {h : E d → ℝ} (hh : Measurable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    Integrable (fun x => u x i * h x) (volume.restrict Ω) := by
  have hui : Integrable (fun x => u x i) (volume.restrict Ω) :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp hu
  exact hui.mul_bdd hh.aestronglyMeasurable (c := B)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-- **The product rule for the strain measure.** If `u` has symmetric gradient `ε` on `Ω`, `χ` is
smooth with compact support inside an open set `W`, and `Ω'` is an open set that agrees with `Ω`
on `W`, then `χ u` has symmetric gradient `cutoffStrain Ω χ u ε`
(`χ εᵢⱼ + ½ (uᵢ ∂ⱼχ + uⱼ ∂ᵢχ) dx`) on `Ω'`. -/
theorem HasBDDerivative.cutoff {Ω Ω' W : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (hε : HasBDDerivative Ω u ε)
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hW : Ω ∩ W = Ω' ∩ W) {χ : E d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W) :
    HasBDDerivative Ω' (fun x => χ x • u x) (cutoffStrain Ω χ u ε) := by
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hχm : Measurable χ := hχ.continuous.measurable
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨Bχ, hBχ⟩ := hχ.continuous.norm.bounded_above_of_compact_support hχc.norm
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
  haveI : IsFiniteMeasure (volume.restrict (Ω ∩ K)) := ⟨by simpa using hfin⟩
  have hu1 := hε.1
  -- bounds for the coordinate derivatives of `χ`
  have hdχ : ∀ j, ∃ B, 0 ≤ B ∧ ∀ x, |coordDeriv χ j x| ≤ B := fun j =>
    exists_bound_coordDeriv hχ hχc j
  have hdχm : ∀ j, Measurable (coordDeriv χ j) := fun j =>
    (continuous_coordDeriv_of_contDiff hχ1 j).measurable
  -- the gradient density is integrable on `Ω ∩ K`
  have hgint : ∀ i j, Integrable (cutoffGradient χ u i j) (volume.restrict (Ω ∩ K)) := by
    intro i j
    have hΩint : Integrable u (volume.restrict (Ω ∩ K)) := hu1.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
    obtain ⟨Bj, -, hBj⟩ := hdχ j
    obtain ⟨Bi, -, hBi⟩ := hdχ i
    have h1 := integrable_component_mul hΩint i (hdχm j) hBj
    have h2 := integrable_component_mul hΩint j (hdχm i) hBi
    exact (h1.add h2).div_const 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- integrability on `Ω'`
    have h1 : Integrable (fun x => χ x • u x) (volume.restrict Ω) := by
      refine Integrable.mono' (hu1.norm.const_mul Bχ)
        (hχ.continuous.aestronglyMeasurable.smul hu1.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa using hBχ x) (norm_nonneg _)
    have h2 : IntegrableOn (fun x => χ x • u x) Ω' volume := by
      refine IntegrableOn.of_forall_sdiff_eq_zero h1 hΩ'.measurableSet fun x hx => ?_
      by_cases hxK : x ∈ K
      · exfalso
        have : x ∈ Ω ∩ K := by rw [← hΩK]; exact ⟨hx.1, hxK⟩
        exact hx.2 this.1
      · rw [image_eq_zero_of_notMem_tsupport hxK, zero_smul]
    exact h2
  · intro i j
    unfold cutoffStrain
    rw [hε.2.1 i j, cutoffGradient_comm χ u i j]
  · intro i j
    haveI := isFiniteMeasure_variation_signed (cutoffStrain Ω χ u ε i j)
    exact measure_lt_top _ _
  · intro i j
    refine variation_compl_eq_zero hΩ'.measurableSet fun A hA hAΩ' => ?_
    unfold cutoffStrain
    rw [add_apply]
    have hσ : ∀ B, MeasurableSet B → Disjoint B Ω → ε i j B = 0 := fun B hB hBΩ =>
      signed_apply_eq_zero_of_variation (ε i j) (hε.2.2.2.1 i j) hB hBΩ
    have e1 : VectorMeasure.withDensity (ε i j) χ (ContinuousLinearMap.lsmul ℝ ℝ) A = 0 := by
      refine signedWithDensity_apply_eq_zero (ε i j) hΩ.measurableSet hσ hχm
        (L := Bχ) (fun x => by simpa using hBχ x) hA fun x hxΩ hxA => ?_
      by_contra hne
      have hxK : x ∈ K := by
        by_contra hxK; exact hne (image_eq_zero_of_notMem_tsupport hxK)
      have : x ∈ Ω' := by
        have : x ∈ Ω ∩ K := ⟨hxΩ, hxK⟩
        rw [← hΩK] at this
        exact this.1
      exact (Set.disjoint_left.1 hAΩ') hxA this
    have e2 : ((volume.restrict (Ω ∩ K)).withDensityᵥ (cutoffGradient χ u i j)) A = 0 := by
      rw [withDensityᵥ_apply (hgint i j) hA, Measure.restrict_restrict hA]
      have : A ∩ (Ω ∩ K) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have : x ∈ Ω' := by
          have : x ∈ Ω ∩ K := hx.2
          rw [← hΩK] at this
          exact this.1
        exact (Set.disjoint_left.1 hAΩ') hx.1 this
      rw [this]
      simp
    rw [e1, e2, add_zero]
  · intro φ i j
    have hφ1 : ContDiff ℝ 1 φ.val := φ.smooth.of_le (by simp)
    have hφm : Measurable φ.val := φ.smooth.continuous.measurable
    obtain ⟨Bφ, hBφ⟩ := φ.smooth.continuous.norm.bounded_above_of_compact_support φ.compact.norm
    have hBφ' : ∀ x, ‖φ.val x‖ ≤ Bφ := fun x => by simpa using hBφ x
    have hBχ' : ∀ x, ‖χ x‖ ≤ Bχ := fun x => by simpa using hBχ x
    -- the test function `χ φ` of `Ω`
    let ψ : SmoothTest d Ω :=
      { val := fun x => χ x * φ.val x
        smooth := hχ.mul φ.smooth
        compact := φ.compact.mul_left
        inside := by
          intro x hx
          have h1 : x ∈ K := tsupport_mul_subset_left hx
          have h2 : x ∈ tsupport φ.val := tsupport_mul_subset_right hx
          have : x ∈ Ω' ∩ K := ⟨φ.inside h2, h1⟩
          rw [hΩK] at this
          exact this.1 }
    obtain ⟨hψint, hψeq⟩ := hε.2.2.2.2 ψ i j
    obtain ⟨hI1, hE1⟩ := integral_withDensity_signed (ε i j) hχm hφm hBχ' hBφ'
    have hI2 : ((volume.restrict (Ω ∩ K)).withDensityᵥ (cutoffGradient χ u i j)).Integrable
        φ.val := integrable_withDensityᵥ_bounded (hgint i j) hφm.aestronglyMeasurable
          (Eventually.of_forall hBφ')
    have hE2 := integral_withDensityᵥ_bounded (hgint i j) hφm.aestronglyMeasurable
      (Eventually.of_forall hBφ')
    refine ⟨?_, ?_⟩
    · unfold cutoffStrain
      exact hI1.add_vectorMeasure hI2
    · unfold cutoffStrain
      rw [VectorMeasure.integral_add_vectorMeasure hI1 hI2, hE1, hE2]
      -- notation for the pieces
      obtain ⟨Bi, -, hBi⟩ := exists_bound_coordDeriv hχ hχc i
      obtain ⟨Bj, -, hBj⟩ := exists_bound_coordDeriv hχ hχc j
      obtain ⟨Bi', -, hBi'⟩ := exists_bound_coordDeriv φ.smooth φ.compact i
      obtain ⟨Bj', -, hBj'⟩ := exists_bound_coordDeriv φ.smooth φ.compact j
      have hφdm : ∀ k, Measurable (coordDeriv φ.val k) := fun k =>
        (continuous_coordDeriv_of_contDiff hφ1 k).measurable
      set F : E d → ℝ := fun x => (u x i * (χ x * coordDeriv φ.val j x) +
        u x j * (χ x * coordDeriv φ.val i x)) / 2 with hF
      set G : E d → ℝ := fun x => (u x i * (φ.val x * coordDeriv χ j x) +
        u x j * (φ.val x * coordDeriv χ i x)) / 2 with hG
      have hFint : Integrable F (volume.restrict Ω) := by
        have h1 := integrable_component_mul hu1 i ((hχm.mul (hφdm j)))
          (B := Bχ * Bj') (fun x => by
            simp only [Pi.mul_apply]
            rw [abs_mul]
            exact mul_le_mul (by simpa using hBχ' x) (hBj' x) (abs_nonneg _) ((norm_nonneg _).trans
              (hBχ' x)))
        have h2 := integrable_component_mul hu1 j ((hχm.mul (hφdm i)))
          (B := Bχ * Bi') (fun x => by
            simp only [Pi.mul_apply]
            rw [abs_mul]
            exact mul_le_mul (by simpa using hBχ' x) (hBi' x) (abs_nonneg _) ((norm_nonneg _).trans
              (hBχ' x)))
        exact (h1.add h2).div_const 2
      have hGint : Integrable G (volume.restrict Ω) := by
        have h1 := integrable_component_mul hu1 i ((hφm.mul (hdχm j)))
          (B := Bφ * Bj) (fun x => by
            simp only [Pi.mul_apply]
            rw [abs_mul]
            exact mul_le_mul (by simpa using hBφ' x) (hBj x) (abs_nonneg _) ((norm_nonneg _).trans
              (hBφ' x)))
        have h2 := integrable_component_mul hu1 j ((hφm.mul (hdχm i)))
          (B := Bφ * Bi) (fun x => by
            simp only [Pi.mul_apply]
            rw [abs_mul]
            exact mul_le_mul (by simpa using hBφ' x) (hBi x) (abs_nonneg _) ((norm_nonneg _).trans
              (hBφ' x)))
        exact (h1.add h2).div_const 2
      -- vanishing off `K`
      have hF0 : ∀ x, x ∉ K → F x = 0 := fun x hx => by
        simp [hF, image_eq_zero_of_notMem_tsupport hx]
      have hG0 : ∀ x, x ∉ K → φ.val x * cutoffGradient χ u i j x = 0 := fun x hx => by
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
      -- the left side
      have hLF : ∀ x, ((χ x • u x) i * coordDeriv φ.val j x +
          (χ x • u x) j * coordDeriv φ.val i x) / 2 = F x := fun x => by
        simp only [hF, PiLp.smul_apply, smul_eq_mul]
        ring
      simp_rw [hLF]
      rw [hset Ω' Ω hΩ'.measurableSet hΩ.measurableSet hΩK F hF0]
      -- the product rule on `Ω`
      have hsplit : ∫ x in Ω, (u x i * coordDeriv ψ.val j x + u x j * coordDeriv ψ.val i x) / 2 =
          (∫ x in Ω, F x) + ∫ x in Ω, G x := by
        rw [← integral_add hFint hGint]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have e1 : coordDeriv ψ.val j x = χ x * coordDeriv φ.val j x +
            φ.val x * coordDeriv χ j x := coordDeriv_cutoff_mul hχ1 hφ1 j x
        have e2 : coordDeriv ψ.val i x = χ x * coordDeriv φ.val i x +
            φ.val x * coordDeriv χ i x := coordDeriv_cutoff_mul hχ1 hφ1 i x
        simp only [hF, hG, e1, e2]
        ring
      have hGeq : ∫ x in Ω ∩ K, φ.val x * cutoffGradient χ u i j x = ∫ x in Ω, G x := by
        rw [hset (Ω ∩ K) Ω (hΩ.measurableSet.inter hKm) hΩ.measurableSet
          (by rw [inter_assoc, inter_self]) _ hG0]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hG, cutoffGradient]
        ring
      rw [hGeq]
      linarith [hsplit, hψeq]


end

end AnalysisBase.BoundedVariation
