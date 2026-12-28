/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Disintegration of finite signed measures

A signed measure on a product admits measurable signed fibres over any sigma-finite
measure dominating its variation marginal. The integrated fibre variation equals the
original total variation. Only the fibre space needs to be standard Borel.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

private theorem exists_sign_density {Y : Type*} [MeasurableSpace Y]
    (μ : SignedMeasure Y) :
    ∃ s : Y → ℝ, Measurable s ∧ (∀ y, ‖s y‖ = 1) ∧
      μ.variation.withDensityᵥ s = μ := by
  classical
  let j := μ.toJordanDecomposition
  let H := j.mutuallySingular.nullSet
  have hH : MeasurableSet H := j.mutuallySingular.measurableSet_nullSet
  let s : Y → ℝ := fun y => if y ∈ H then -1 else 1
  have hs : Measurable s := Measurable.ite hH measurable_const measurable_const
  have hn (y : Y) : ‖s y‖ = 1 := by
    dsimp [s]
    split_ifs <;> norm_num
  have hp : s =ᵐ[j.posPart] (fun _ => (1 : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      j.mutuallySingular.measure_nullSet] with y hy
    exact ite_eq_right hy
  have hm : s =ᵐ[j.negPart] (fun _ => (-1 : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      j.mutuallySingular.measure_compl_nullSet] with y hy
    exact ite_eq_left (by simpa only [Set.mem_compl_iff, not_not] using hy)
  have hi (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable s ρ :=
    Integrable.of_bound hs.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => (hn y).le)
  refine ⟨s, hs, hn, ?_⟩
  rw [← μ.totalVariation_eq_variation]
  ext A hA
  rw [withDensityᵥ_apply (hi μ.totalVariation) hA,
    μ.apply_eq_posPart_real_sub_negPart_real hA]
  change (∫ y in A, s y ∂(j.posPart + j.negPart)) =
    j.posPart.real A - j.negPart.real A
  rw [Measure.restrict_add,
    integral_add_measure (hi (j.posPart.restrict A)) (hi (j.negPart.restrict A))]
  calc
    _ = (∫ _ in A, (1 : ℝ) ∂j.posPart) + (∫ _ in A, (-1 : ℝ) ∂j.negPart) :=
      congrArg₂ (· + ·) (integral_congr_ae (ae_restrict_of_ae hp))
        (integral_congr_ae (ae_restrict_of_ae hm))
    _ = _ := by simp [sub_eq_add_neg]

private theorem disintegrate_unit_density
    {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (ρ : Measure (X × T)) [IsFiniteMeasure ρ]
    (η : Measure X) [SigmaFinite η] (hρ : ρ.fst ≪ η)
    (f : X × T → ℝ) (hf : Measurable f) (hf_norm : ∀ p, ‖f p‖ = 1) :
    ∃ ν : X → SignedMeasure T,
      (∀ A, MeasurableSet A → Measurable (fun x => ν x A)) ∧
      (∀ A, MeasurableSet A → Measurable (fun x => (ν x).variation A)) ∧
      Integrable (fun x => (ν x).variation.real univ) η ∧
      (∫ x, (ν x).variation.real univ ∂η) = ρ.real univ ∧
      (∀ A B, MeasurableSet A → MeasurableSet B →
        ρ.withDensityᵥ f (B ×ˢ A) = ∫ x in B, ν x A ∂η) := by
  let r : X → ℝ := fun x => (ρ.fst.rnDeriv η x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr_nonneg (x : X) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hfi : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p =>
      (hf_norm p).le)
  have hfx (x : X) : Integrable (fun t => f (x, t)) (ρ.condKernel x) :=
    Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => (hf_norm (x, t)).le)
  let ν : X → SignedMeasure T := fun x =>
    (ρ.condKernel x).withDensityᵥ (fun t => r x * f (x, t))
  have hν_apply (x : X) (A : Set T) (hA : MeasurableSet A) :
      ν x A = r x * ∫ t in A, f (x, t) ∂ρ.condKernel x := by
    rw [withDensityᵥ_apply ((hfx x).const_mul (r x)) hA, integral_const_mul]
  have hν_var (x : X) :
      (ν x).variation = (ρ.condKernel x).withDensity (fun _ => ENNReal.ofReal (r x)) := by
    rw [Measure.variation_withDensityᵥ ((hfx x).const_mul (r x))]
    congr 1
    funext t
    rw [← ofReal_norm, norm_mul, hf_norm, mul_one,
      Real.norm_of_nonneg (hr_nonneg x)]
  have hν_mass (x : X) : (ν x).variation.real univ = r x := by
    rw [hν_var, withDensity_const]
    simp [measureReal_def, ENNReal.toReal_ofReal (hr_nonneg x)]
  refine ⟨ν, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    simp_rw [hν_apply _ A hA]
    exact hr.mul (hf.stronglyMeasurable.integral_kernel_prod_right'
      (κ := ρ.condKernel.restrict hA)).measurable
  · intro A hA
    simp_rw [hν_var, withDensity_const, Measure.smul_apply, smul_eq_mul]
    exact hr.ennreal_ofReal.mul (ρ.condKernel.measurable_coe hA)
  · simpa only [hν_mass] using (Measure.integrable_toReal_rnDeriv (μ := ρ.fst) (ν := η))
  · simp_rw [hν_mass]
    exact (Measure.integral_toReal_rnDeriv hρ).trans
      (by simp [measureReal_def, Measure.fst, Measure.map_apply measurable_fst])
  · intro A B hA hB
    simp_rw [hν_apply _ A hA]
    rw [setIntegral_toReal_rnDeriv_mul hρ hB]
    rw [withDensityᵥ_apply hfi (hB.prod hA)]
    exact (Measure.setIntegral_condKernel hB hA hfi.integrableOn).symm

/-- Disintegrate a finite signed measure over a sigma-finite measure dominating its
variation marginal. Signed and variation evaluations are measurable, the total fibre
variation is integrable with exactly the original mass, and every measurable rectangle
is reconstructed by integrating its signed fibre evaluations. -/
theorem exists_signed_disintegration
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace T]
    (μ : SignedMeasure (T × X)) (η : Measure X) [SigmaFinite η]
    (hμ : μ.variation.map Prod.snd ≪ η) :
    ∃ ν : X → SignedMeasure T,
      (∀ A, MeasurableSet A → Measurable (fun x => ν x A)) ∧
      (∀ A, MeasurableSet A → Measurable (fun x => (ν x).variation A)) ∧
      (∀ A, MeasurableSet A → Integrable (fun x => ν x A) η) ∧
      Integrable (fun x => (ν x).variation.real univ) η ∧
      (∫ x, (ν x).variation.real univ ∂η) = μ.variation.real univ ∧
      (∀ A B, MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂η) := by
  classical
  cases isEmpty_or_nonempty T with
  | inl hT =>
    have hzero : μ = 0 := by
      ext A hA
      have : A = ∅ := Subsingleton.elim _ _
      simp [this]
    subst μ
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | inr hT =>
    let : IsFiniteMeasure μ.variation := by
      rw [← μ.totalVariation_eq_variation]
      infer_instance
    obtain ⟨s, hs, hsn, hsμ⟩ := exists_sign_density μ
    let ρ := μ.variation.map Prod.swap
    have hρ : ρ.fst ≪ η := by simpa [ρ, Measure.snd] using hμ
    obtain ⟨ν, hνm, hνv, hνi, hνmass, hνrect⟩ :=
      disintegrate_unit_density ρ η hρ (s ∘ Prod.swap)
        (hs.comp measurable_swap) (fun p => hsn p.swap)
    refine ⟨ν, hνm, hνv, ?_, hνi, ?_, ?_⟩
    · intro A hA
      refine hνi.mono' (hνm A hA).aestronglyMeasurable ?_
      filter_upwards with x
      rw [← (ν x).totalVariation_eq_variation]
      exact ((ν x).norm_le_totalVariation A).trans (measureReal_mono (subset_univ A))
    · simpa [ρ, measureReal_def, Measure.map_apply measurable_swap] using hνmass
    · intro A B hA hB
      rw [← hνrect A B hA hB]
      have hi : Integrable s μ.variation :=
        Integrable.of_bound hs.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p => (hsn p).le)
      have hi' : Integrable (s ∘ Prod.swap) ρ :=
        Integrable.of_bound (hs.comp measurable_swap).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p => (hsn p.swap).le)
      rw [withDensityᵥ_apply hi' (hB.prod hA)]
      change μ (A ×ˢ B) = ∫ p in B ×ˢ A, s p.swap ∂μ.variation.map Prod.swap
      rw [Measure.restrict_map measurable_swap (hB.prod hA)]
      rw [show Prod.swap = ((MeasurableEquiv.prodComm : T × X ≃ᵐ X × T) : T × X → X × T) from rfl,
        integral_map_equiv]
      change μ (A ×ˢ B) = ∫ p in Prod.swap ⁻¹' (B ×ˢ A), s p.swap.swap ∂μ.variation
      simpa only [preimage_swap_prod, Prod.swap_swap] using
        (congrArg (fun m : SignedMeasure (T × X) => m (A ×ˢ B)) hsμ).symm.trans
          (withDensityᵥ_apply hi (hA.prod hB))

end AnalysisBase.BoundedVariation
