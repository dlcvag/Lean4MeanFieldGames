/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.TorusMeasureDetermination
import AnalysisBase.BoundedVariation.IntervalRepresentative
import AnalysisBase.BoundedVariation.SignedDisintegration

/-!
# Sectional measures and temporal variation

A measurable integrable family of signed sections reconstructing a measure also reconstructs its
variation on every measurable rectangle. The weak time-derivative identity forces the spatial
marginal of the derivative's variation to be absolutely continuous with respect to Haar measure,
without a density assumption. The proofs use smooth-test separation, Fubini, and Jordan
decomposition. Joint measurability of signed cumulative primitives is also proved.

`temporal_sectional_reconstruction` disintegrates the derivative over the torus, gets the weak
identity on almost every section for all tests at once (Fubini, then second countability of `L¹`),
and writes the normalized section as cumulative primitive plus average, jointly measurably.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.BoundedVariation

/-- Vanishing on rectangles over base-null sets implies absolute continuity of the
spatial marginal of the full variation, including for signed measures. -/
theorem variation_snd_absolutelyContinuous_of_null_rectangles
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : SignedMeasure (α × β)} {ρ : Measure β}
    (hrect : ∀ (A : Set α) (B : Set β), MeasurableSet A → MeasurableSet B →
      ρ B = 0 → μ (A ×ˢ B) = 0) : μ.variation.map Prod.snd ≪ ρ := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hB0
  let S : Set (α × β) := univ ×ˢ B
  have hS : MeasurableSet S := MeasurableSet.univ.prod hB
  have heq : μ.restrict S = 0 := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_prod.symm isPiSystem_prod ?_
    · rintro _ ⟨A, hA, C, hC, rfl⟩
      rw [VectorMeasure.restrict_apply _ hS (hA.prod hC), zero_apply]
      have hi : (A ×ˢ C) ∩ S = A ×ˢ (C ∩ B) := by
        ext p
        simp only [S, mem_inter_iff, mem_prod, mem_univ, true_and]
        tauto
      rw [hi]
      exact hrect A (C ∩ B) hA (hC.inter hB)
        (measure_mono_null inter_subset_right hB0)
    · simpa [S] using hrect univ B MeasurableSet.univ hB hB0
  have hv : μ.variation S = 0 := by
    have h := congrArg (fun ν : SignedMeasure (α × β) => ν.variation univ) heq
    simpa [VectorMeasure.variation_restrict hS] using h
  rw [Measure.map_apply measurable_snd hB]
  simpa only [S, univ_prod] using hv

private theorem integral_eq_of_setIntegral_density {α : Type*} [MeasurableSpace α]
    (μ ν : SignedMeasure α) (f : α → ℝ) (hf : μ.Integrable f)
    (hν : ∀ s, MeasurableSet s → ν s = ∫ᵛ x in s, f x ∂•μ)
    (g : α → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ x, g x ∂•ν) = ∫ᵛ x, g x * f x ∂•μ := by
  classical
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hfi (s : SimpleFunc α ℝ) : μ.Integrable (fun x => s x * f x) := by
    obtain ⟨D, hD⟩ := s.exists_forall_norm_le
    exact hf.bdd_mul s.aestronglyMeasurable (Eventually.of_forall hD)
  have hsimple (s : SimpleFunc α ℝ) :
      (∫ᵛ x, s x ∂•ν) = ∫ᵛ x, s x * f x ∂•μ := by
    induction s using SimpleFunc.induction with
    | @const c s hs =>
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
      change (∫ᵛ x, s.indicator (fun _ => c) x ∂•ν) =
        ∫ᵛ x, s.indicator (fun _ => c) x * f x ∂•μ
      rw [VectorMeasure.integral_indicator_const _ hs, hν _ hs]
      have hi : (fun x => s.indicator (fun _ => c) x * f x) =
          s.indicator (fun x => c * f x) := by
        funext x; by_cases hx : x ∈ s <;> simp [hx]
      rw [hi, VectorMeasure.integral_indicator hs]
      simpa [smul_eq_mul] using
        (VectorMeasure.integral_fun_smul (μ.restrict s)
          (ContinuousLinearMap.lsmul ℝ ℝ) c f).symm
    | @add s t hd hs ht =>
      simp only [SimpleFunc.coe_add, Pi.add_apply, add_mul]
      rw [VectorMeasure.integral_fun_add s.integrable_of_isFiniteMeasure
        t.integrable_of_isFiniteMeasure, VectorMeasure.integral_fun_add (hfi s) (hfi t), hs, ht]
  let S := SimpleFunc.approxOn g hg univ 0 (mem_univ 0)
  have hS (n x) : ‖S n x‖ ≤ 2 * C := by
    have hb := SimpleFunc.norm_approxOn_zero_le hg (mem_univ (0 : ℝ)) x n
    exact hb.trans (by linarith [hC x])
  have hlim (x) : Tendsto (fun n => S n x) atTop (𝓝 (g x)) :=
    SimpleFunc.tendsto_approxOn hg (mem_univ 0) (by simp)
  have hl := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => 2 * C)
    (fun n => (S n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hS n)) (Eventually.of_forall hlim)
  have hr := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun x => (2 * C) * ‖f x‖)
    (fun n => (S n).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hf.norm.const_mul _) (fun n => Eventually.of_forall fun x => by
      change ‖S n x * f x‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS n x) (norm_nonneg _))
    (Eventually.of_forall fun x => (hlim x).mul_const (f x))
  simp_rw [hsimple] at hl
  exact tendsto_nhds_unique hl hr

private theorem integral_toSignedMeasure_real {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] (f : α → ℝ) :
    (∫ᵛ x, f x ∂•ρ.toSignedMeasure) = ∫ x, f x ∂ρ := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by ext; simp
  change VectorMeasure.integral _ _ (ContinuousLinearMap.lsmul ℝ ℝ) = _
  rw [hflip, VectorMeasure.integral_toSignedMeasure]

private theorem integral_signedDensity {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] {f g : α → ℝ} (hf : Integrable f ρ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ᵛ x, g x ∂•ρ.withDensityᵥ f) = ∫ x, f x * g x ∂ρ := by
  have hi : ρ.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hf
  have he : ∀ s, MeasurableSet s →
      ρ.withDensityᵥ f s = ∫ᵛ x in s, f x ∂•ρ.toSignedMeasure := by
    intro s hs
    rw [withDensityᵥ_apply hf hs, ← VectorMeasure.integral_indicator hs,
      integral_toSignedMeasure_real, integral_indicator hs]
  rw [integral_eq_of_setIntegral_density ρ.toSignedMeasure _ f hi he g hg C hC,
    integral_toSignedMeasure_real]
  simp_rw [mul_comm]

private theorem rectangle_eq_zero_of_time_tests {β : Type*} [MeasurableSpace β]
    {T : ℝ} (hT : 0 < T) (μ : SignedMeasure (ℝ × β))
    (hμ : μ.variation (Ioo 0 T ×ˢ (univ : Set β))ᶜ = 0)
    (B : Set β) (hB : MeasurableSet B)
    (htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T → (∫ᵛ z in Prod.snd ⁻¹' B, ψ z.1 ∂•μ) = 0)
    (A : Set ℝ) (hA : MeasurableSet A) : μ (A ×ˢ B) = 0 := by
  let : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  let S : Set (ℝ × β) := Prod.snd ⁻¹' B
  have hS : MeasurableSet S := measurable_snd hB
  let ν := (μ.restrict S).map Prod.fst
  have hzero : ((μ.restrict S).variation.map Prod.fst) (Ioo 0 T)ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst measurableSet_Ioo.compl,
      VectorMeasure.variation_restrict hS,
      Measure.restrict_apply (measurable_fst measurableSet_Ioo.compl)]
    apply measure_mono_null _ hμ
    intro z hz hzc
    exact hz.1 hzc.1
  have hνs : ν.variation (Ioo 0 T)ᶜ = 0 := by
    apply le_antisymm _ zero_le
    exact ((Measure.le_iff'.mp VectorMeasure.variation_map_le) _).trans_eq hzero
  have hν : ν = 0 := by
    apply interval_signedMeasure_eq_zero hT ν hνs
    intro ψ hψ hc hi
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    have hip : (μ.restrict S).Integrable (ψ ∘ Prod.fst) :=
      Integrable.of_bound (hψ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
        C (Eventually.of_forall fun z => hC z.1)
    have hm := hψ.continuous.aestronglyMeasurable
      (μ := (μ.restrict S).variation.map Prod.fst)
    refine ⟨hip.map hm, ?_⟩
    rw [VectorMeasure.integral_map measurable_fst hm hip]
    exact htest ψ hψ hc hi
  have heval := congrArg (fun σ : SignedMeasure ℝ => σ A) hν
  rw [VectorMeasure.map_apply _ measurable_fst hA,
    VectorMeasure.restrict_apply _ hS (measurable_fst hA), zero_apply] at heval
  exact heval

private theorem signed_integrable_of_bound {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) {g : α → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : μ.Integrable g := by
  change Integrable g μ.variation
  rw [← SignedMeasure.totalVariation_eq_variation]
  exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Pairing a time test with the derivative over a spatial set gives the weak identity there. -/
private theorem spatial_test_setIntegral {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : Integrable u (cylinderMeasure d T))
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ioo 0 T) (B : Set (UnitAddTorus (Fin d)))
    (hB : MeasurableSet B) :
    (∫ᵛ z in Prod.snd ⁻¹' B, ψ z.1 ∂•μ) =
      -(∫ z in Prod.snd ⁻¹' B, u z * deriv ψ z.1 ∂cylinderMeasure d T) := by
  let f := fun z : ℝ × UnitAddTorus (Fin d) => ψ z.1
  let g := fun z : ℝ × UnitAddTorus (Fin d) => u z * deriv ψ z.1
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hf : μ.Integrable f := signed_integrable_of_bound μ
    (hψ.continuous.measurable.comp measurable_fst) D (fun z => hD z.1)
  obtain ⟨E, hE⟩ := hc.deriv.exists_bound_of_continuous hψ.continuous_deriv_one
  have hg : Integrable g (cylinderMeasure d T) :=
    hu.mul_bdd (hψ.continuous_deriv_one.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hE z.1)
  let W := μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)
  let G := (cylinderMeasure d T).withDensityᵥ g
  let ν := W.map Prod.snd
  let σ := G.map Prod.snd
  have hz : ν + σ = 0 := by
    apply signedMeasure_eq_zero_of_smoothPeriodic
    intro φ
    have hφ := AnalysisBase.Sobolev.TorusDensity.continuous_toTorus φ
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace φ.toTorus).exists_bound_of_continuous hφ
    have hib (ζ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
        ζ.Integrable (φ.toTorus ∘ Prod.snd) :=
      signed_integrable_of_bound ζ (hφ.measurable.comp measurable_snd) C (fun z => hC z.2)
    have hit (ζ : SignedMeasure (UnitAddTorus (Fin d))) : ζ.Integrable φ.toTorus :=
      signed_integrable_of_bound ζ hφ.measurable C hC
    rw [VectorMeasure.integral_add_vectorMeasure (hit ν) (hit σ)]
    rw [show (∫ᵛ x, φ.toTorus x ∂•ν) =
        ∫ᵛ z, φ.toTorus z.2 * f z ∂•μ from by
      rw [VectorMeasure.integral_map measurable_snd hφ.aestronglyMeasurable (hib W)]
      exact integral_eq_of_setIntegral_density μ W f hf
        (fun s _ => VectorMeasure.withDensity_apply hf) _
        (hφ.measurable.comp measurable_snd) C (fun z => hC z.2)]
    rw [show (∫ᵛ x, φ.toTorus x ∂•σ) =
        ∫ z, g z * φ.toTorus z.2 ∂cylinderMeasure d T from by
      rw [VectorMeasure.integral_map measurable_snd hφ.aestronglyMeasurable (hib G)]
      exact integral_signedDensity (cylinderMeasure d T) hg
        (hφ.measurable.comp measurable_snd) C (fun z => hC z.2)]
    have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hi h).1.false)
    have hT : ψ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hi h).2.false)
    have hw := (htime (C1PeriodicTest.separated ψ hψ φ)
      (C1PeriodicTest.separated_interiorTime hψ φ h0 hT)).2.2
    simp only [C1PeriodicTest.separated_toCylinder, C1PeriodicTest.separated_timeDeriv] at hw
    convert add_eq_zero_iff_eq_neg.mpr hw using 1
    congr 1
    · apply VectorMeasure.integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp [f]; ring
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp [g]; ring
  have hσ : σ B = ∫ z in Prod.snd ⁻¹' B, g z ∂cylinderMeasure d T := by
    rw [VectorMeasure.map_apply _ measurable_snd hB,
      withDensityᵥ_apply hg (hB.preimage measurable_snd)]
  have hν : ν B = ∫ᵛ z in Prod.snd ⁻¹' B, f z ∂•μ := by
    rw [VectorMeasure.map_apply _ measurable_snd hB, VectorMeasure.withDensity_apply hf]
  have hb := congrArg (fun η : SignedMeasure (UnitAddTorus (Fin d)) => η B) hz
  change ν B + σ B = 0 at hb
  rw [hσ, hν] at hb
  exact eq_neg_of_add_eq_zero_left hb

private theorem null_spatial_test_integral {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : Integrable u (cylinderMeasure d T))
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ioo 0 T) (B : Set (UnitAddTorus (Fin d)))
    (hB : MeasurableSet B) (hB0 : torusMeasure d B = 0) :
    (∫ᵛ z in Prod.snd ⁻¹' B, ψ z.1 ∂•μ) = 0 := by
  rw [spatial_test_setIntegral hu htime ψ hψ hc hi B hB, setIntegral_measure_zero, neg_zero]
  change ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) (Prod.snd ⁻¹' B) = 0
  rw [show Prod.snd ⁻¹' B = (univ : Set ℝ) ×ˢ B by ext z; simp,
    Measure.prod_prod, hB0, mul_zero]

/-- The weak time-derivative identity forces the spatial marginal of the derivative's
variation to be absolutely continuous with respect to Haar measure. -/
theorem temporal_variation_marginal_absolutelyContinuous {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : Integrable u (cylinderMeasure d T))
    (hμ : μ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) :
    μ.variation.map Prod.snd ≪ torusMeasure d := by
  apply variation_snd_absolutelyContinuous_of_null_rectangles
  intro A B hA hB hB0
  apply rectangle_eq_zero_of_time_tests hT μ hμ B hB _ A hA
  intro ψ hψ hc hi
  exact null_spatial_test_integral hu htime ψ hψ hc hi B hB hB0

private theorem sectional_jordan_measurable {β : Type*} [MeasurableSpace β]
    {ν : β → SignedMeasure ℝ}
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A))
    (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (fun x => (ν x).toJordanDecomposition.posPart A) ∧
      Measurable (fun x => (ν x).toJordanDecomposition.negPart A) := by
  have hsum (x : β) : ((ν x).variation A).toReal =
      ((ν x).toJordanDecomposition.posPart A).toReal +
        ((ν x).toJordanDecomposition.negPart A).toReal := by
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
      Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hdiff (x : β) := (ν x).apply_eq_posPart_real_sub_negPart_real hA
  simp only [measureReal_def] at hdiff
  have hp (x : β) : (ν x).toJordanDecomposition.posPart A =
      ENNReal.ofReal ((((ν x).variation A).toReal + ν x A) / 2) := by
    have he : (((ν x).variation A).toReal + ν x A) / 2 =
        ((ν x).toJordanDecomposition.posPart A).toReal := by linarith [hsum x, hdiff x]
    rw [he, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hn (x : β) : (ν x).toJordanDecomposition.negPart A =
      ENNReal.ofReal ((((ν x).variation A).toReal - ν x A) / 2) := by
    have he : (((ν x).variation A).toReal - ν x A) / 2 =
        ((ν x).toJordanDecomposition.negPart A).toReal := by linarith [hsum x, hdiff x]
    rw [he, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  constructor
  · simp_rw [hp]
    exact (((hmeas A hA).2.ennreal_toReal.add (hmeas A hA).1).div_const 2).ennreal_ofReal
  · simp_rw [hn]
    exact (((hmeas A hA).2.ennreal_toReal.sub (hmeas A hA).1).div_const 2).ennreal_ofReal

set_option maxHeartbeats 800000 in
-- Matching the varying kernel sections to half-lines exceeds the default elaboration limit.
/-- Measurable evaluations of signed measures and their variations give a jointly measurable
cumulative primitive, including for singular measures. -/
theorem sectional_cdf_measurable {β : Type*} [MeasurableSpace β]
    {ν : β → SignedMeasure ℝ}
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A)) :
    Measurable (fun p : ℝ × β => ν p.2 (Iic p.1)) := by
  let kp : ProbabilityTheory.Kernel (ℝ × β) ℝ :=
    ⟨fun p => (ν p.2).toJordanDecomposition.posPart,
      Measure.measurable_of_measurable_coe _ fun A hA =>
        ((sectional_jordan_measurable hmeas A hA).1).comp measurable_snd⟩
  let kn : ProbabilityTheory.Kernel (ℝ × β) ℝ :=
    ⟨fun p => (ν p.2).toJordanDecomposition.negPart,
      Measure.measurable_of_measurable_coe _ fun A hA =>
        ((sectional_jordan_measurable hmeas A hA).2).comp measurable_snd⟩
  have hs : MeasurableSet {p : (ℝ × β) × ℝ | p.2 ≤ p.1.1} :=
    measurableSet_le measurable_snd measurable_fst.fst
  have hp : Measurable (fun p : ℝ × β =>
      (ν p.2).toJordanDecomposition.posPart (Iic p.1)) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
      (κ := kp) hs (fun p => by
        change IsFiniteMeasure (ν p.2).toJordanDecomposition.posPart
        infer_instance)
  have hn : Measurable (fun p : ℝ × β =>
      (ν p.2).toJordanDecomposition.negPart (Iic p.1)) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
      (κ := kn) hs (fun p => by
        change IsFiniteMeasure (ν p.2).toJordanDecomposition.negPart
        infer_instance)
  convert hp.ennreal_toReal.sub hn.ennreal_toReal using 1
  funext p
  exact (ν p.2).apply_eq_posPart_real_sub_negPart_real measurableSet_Iic

open ProbabilityTheory
open scoped ProbabilityTheory

/-- A measurable integrable family of signed time measures that reconstructs a signed measure on
rectangles also reconstructs its total variation on rectangles. -/
theorem sectional_variation_eq {d : ℕ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧
      Integrable (fun x => ν x A) (torusMeasure d) ∧
      Measurable (fun x => (ν x).variation A))
    (hfinite : (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤)
    (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) :
    ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ.variation (A ×ˢ B) = ∫⁻ x in B, (ν x).variation A ∂torusMeasure d := by
  let P := fun x => (ν x).toJordanDecomposition.posPart
  let N := fun x => (ν x).toJordanDecomposition.negPart
  have hPN (A : Set ℝ) : ∀ x, P x A + N x A = (ν x).variation A := by
    intro x
    rw [← SignedMeasure.totalVariation_eq_variation]
    rfl
  have hp (A : Set ℝ) (hA : MeasurableSet A) : Measurable (fun x => P x A) :=
    (sectional_jordan_measurable (fun A hA =>
      ⟨(hmeas A hA).1, (hmeas A hA).2.2⟩) A hA).1
  have hn (A : Set ℝ) (hA : MeasurableSet A) : Measurable (fun x => N x A) :=
    (sectional_jordan_measurable (fun A hA =>
      ⟨(hmeas A hA).1, (hmeas A hA).2.2⟩) A hA).2
  let C := fun x => 1 + (ν x).variation univ
  have hC : Measurable C := measurable_const.add (hmeas univ MeasurableSet.univ).2.2
  have hC0 (x) : C x ≠ 0 := by simp [C]
  have hCtop (x) : C x ≠ ⊤ := by
    change 1 + (ν x).variation univ ≠ ⊤
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩
  let ρ := (torusMeasure d).withDensity C
  have hρ : IsFiniteMeasure ρ := by
    apply isFiniteMeasure_withDensity
    have he : (∫⁻ x, C x ∂torusMeasure d) =
        1 + ∫⁻ x, (ν x).variation univ ∂torusMeasure d := by
      simp [C, lintegral_add_left measurable_const]
    rw [he]
    exact ENNReal.add_ne_top.mpr ⟨by simp, hfinite.ne⟩
  let kp : Kernel (UnitAddTorus (Fin d)) ℝ :=
    ⟨fun x => (C x)⁻¹ • P x,
      Measure.measurable_of_measurable_coe _ fun A hA => by
        simpa only [Measure.smul_apply, smul_eq_mul] using hC.fun_inv.fun_mul (hp A hA)⟩
  let kn : Kernel (UnitAddTorus (Fin d)) ℝ :=
    ⟨fun x => (C x)⁻¹ • N x,
      Measure.measurable_of_measurable_coe _ fun A hA => by
        simpa only [Measure.smul_apply, smul_eq_mul] using hC.fun_inv.fun_mul (hn A hA)⟩
  have hPle (x) (A : Set ℝ) : P x A ≤ (ν x).variation A := by
    rw [← hPN A x]; exact le_add_right le_rfl
  have hNle (x) (A : Set ℝ) : N x A ≤ (ν x).variation A := by
    rw [← hPN A x]; exact le_add_left le_rfl
  have hkp : IsFiniteKernel kp := by
    refine ⟨1, by simp, fun x => ?_⟩
    change (C x)⁻¹ * P x univ ≤ 1
    calc
      _ ≤ (C x)⁻¹ * C x := mul_le_mul_right ((hPle x univ).trans (by simp [C])) _
      _ = 1 := ENNReal.inv_mul_cancel (hC0 x) (hCtop x)
  have hkn : IsFiniteKernel kn := by
    refine ⟨1, by simp, fun x => ?_⟩
    change (C x)⁻¹ * N x univ ≤ 1
    calc
      _ ≤ (C x)⁻¹ * C x := mul_le_mul_right ((hNle x univ).trans (by simp [C])) _
      _ = 1 := ENNReal.inv_mul_cancel (hC0 x) (hCtop x)
  have hp_rect (A : Set ℝ) (B : Set (UnitAddTorus (Fin d)))
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (ρ ⊗ₘ kp) (B ×ˢ A) = ∫⁻ x in B, P x A ∂torusMeasure d := by
    rw [Measure.compProd_apply_prod hB hA,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hC (kp.measurable_coe hA) hB]
    apply lintegral_congr
    intro x
    change C x * ((C x)⁻¹ * P x A) = P x A
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hC0 x) (hCtop x), one_mul]
  have hn_rect (A : Set ℝ) (B : Set (UnitAddTorus (Fin d)))
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (ρ ⊗ₘ kn) (B ×ˢ A) = ∫⁻ x in B, N x A ∂torusMeasure d := by
    rw [Measure.compProd_apply_prod hB hA,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hC (kn.measurable_coe hA) hB]
    apply lintegral_congr
    intro x
    change C x * ((C x)⁻¹ * N x A) = N x A
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hC0 x) (hCtop x), one_mul]
  have hsing : ρ ⊗ₘ kp ⟂ₘ ρ ⊗ₘ kn := by
    apply Measure.MutuallySingular.compProd_of_right
    filter_upwards [] with x
    exact (((ν x).toJordanDecomposition.mutuallySingular.smul (C x)⁻¹).symm.smul
      (C x)⁻¹).symm
  let J : JordanDecomposition (UnitAddTorus (Fin d) × ℝ) :=
    ⟨ρ ⊗ₘ kp, ρ ⊗ₘ kn, hsing⟩
  have hpi (A : Set ℝ) (hA : MeasurableSet A) :
      Integrable (fun x => (P x A).toReal) (torusMeasure d) := by
    apply integrable_toReal_of_lintegral_ne_top (hp A hA).aemeasurable
    exact ne_top_of_le_ne_top hfinite.ne (lintegral_mono fun x =>
      (hPle x A).trans (measure_mono (subset_univ A)))
  have hni (A : Set ℝ) (hA : MeasurableSet A) :
      Integrable (fun x => (N x A).toReal) (torusMeasure d) := by
    apply integrable_toReal_of_lintegral_ne_top (hn A hA).aemeasurable
    exact ne_top_of_le_ne_top hfinite.ne (lintegral_mono fun x =>
      (hNle x A).trans (measure_mono (subset_univ A)))
  have hJrect (A : Set ℝ) (B : Set (UnitAddTorus (Fin d)))
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      J.toSignedMeasure (B ×ˢ A) = (μ.map Prod.swap) (B ×ˢ A) := by
    rw [VectorMeasure.map_apply _ measurable_swap (hB.prod hA), preimage_swap_prod]
    rw [hrect A B hA hB]
    change ((ρ ⊗ₘ kp).toSignedMeasure - (ρ ⊗ₘ kn).toSignedMeasure) (B ×ˢ A) = _
    rw [Measure.toSignedMeasure_sub_apply (hB.prod hA)]
    simp only [measureReal_def, hp_rect A B hA hB, hn_rect A B hA hB]
    rw [← integral_toReal (hp A hA).aemeasurable.restrict
        (Eventually.of_forall fun x => measure_lt_top (P x) A),
      ← integral_toReal (hn A hA).aemeasurable.restrict
        (Eventually.of_forall fun x => measure_lt_top (N x) A),
      ← integral_sub (hpi A hA).restrict (hni A hA).restrict]
    apply integral_congr_ae
    filter_upwards [] with x
    exact ((ν x).apply_eq_posPart_real_sub_negPart_real hA).symm
  have hJ : J.toSignedMeasure = μ.map Prod.swap := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_prod.symm isPiSystem_prod ?_
    · rintro _ ⟨B, hB, A, hA, rfl⟩
      exact hJrect A B hA hB
    · simpa using hJrect univ univ MeasurableSet.univ MeasurableSet.univ
  have hv : (μ.map Prod.swap).variation = (ρ ⊗ₘ kp) + (ρ ⊗ₘ kn) := by
    rw [← SignedMeasure.totalVariation_eq_variation, ← hJ,
      SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  intro A B hA hB
  have hswap : MeasurableEmbedding
      (Prod.swap : ℝ × UnitAddTorus (Fin d) → UnitAddTorus (Fin d) × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  calc
    μ.variation (A ×ˢ B) = (μ.map Prod.swap).variation (B ×ˢ A) := by
      rw [hswap.variation_map, Measure.map_apply measurable_swap (hB.prod hA),
        preimage_swap_prod]
    _ = ∫⁻ x in B, P x A + N x A ∂torusMeasure d := by
      rw [hv, Measure.add_apply, hp_rect A B hA hB, hn_rect A B hA hB,
        lintegral_add_left (hp A hA)]
    _ = ∫⁻ x in B, (ν x).variation A ∂torusMeasure d := by simp_rw [hPN]

/-- A signed measure is bounded on every set by its total variation. -/
private theorem signed_norm_apply_le {α : Type*} [MeasurableSpace α]
    (ν : SignedMeasure α) (A : Set α) : ‖ν A‖ ≤ ν.variation.real univ := by
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  exact (VectorMeasure.norm_measure_le_variation (μ := ν) (E := A)).trans
    (measureReal_mono (subset_univ A))

/-- Pairing a time test with a measure disintegrated over the torus, on a spatial set, is the
integral over that set of the pairings of the sections' cumulative primitives. -/
private theorem setIntegral_time_test_of_rect {d : ℕ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A))
    (hV : Integrable (fun x => (ν x).variation.real univ) (torusMeasure d))
    (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (B : Set (UnitAddTorus (Fin d))) (hB : MeasurableSet B) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin d) => ν p.2 (Iic p.1) * deriv ψ p.1)
        (volume.prod (torusMeasure d)) ∧
      (∫ᵛ z in Prod.snd ⁻¹' B, ψ z.1 ∂•μ) =
        -(∫ x in B, (∫ t, ν x (Iic t) * deriv ψ t) ∂torusMeasure d) := by
  let : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  let S : Set (ℝ × UnitAddTorus (Fin d)) := Prod.snd ⁻¹' B
  have hS : MeasurableSet S := measurable_snd hB
  let ρ : SignedMeasure ℝ := (μ.restrict S).map Prod.fst
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hip : (μ.restrict S).Integrable (ψ ∘ Prod.fst) :=
    Integrable.of_bound (hψ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      C (Eventually.of_forall fun z => hC z.1)
  have hm := hψ.continuous.aestronglyMeasurable
    (μ := (μ.restrict S).variation.map Prod.fst)
  have h1 : (∫ᵛ t, ψ t ∂•ρ) = ∫ᵛ z in S, ψ z.1 ∂•μ :=
    VectorMeasure.integral_map measurable_fst hm hip
  obtain ⟨-, -, hibp⟩ := signed_cumulative_ibp ρ hψ hc
  have hρ (t : ℝ) : ρ (Iic t) = ∫ x in B, ν x (Iic t) ∂torusMeasure d := by
    rw [VectorMeasure.map_apply _ measurable_fst measurableSet_Iic,
      VectorMeasure.restrict_apply _ hS (measurable_fst measurableSet_Iic),
      show Prod.fst ⁻¹' Iic t ∩ S = Iic t ×ˢ B by ext z; simp [S]]
    exact hrect _ _ measurableSet_Iic hB
  have hd : Integrable (deriv ψ) volume :=
    hψ.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv
  have hFm : Measurable (fun p : ℝ × UnitAddTorus (Fin d) => ν p.2 (Iic p.1) * deriv ψ p.1) :=
    (sectional_cdf_measurable hmeas).mul
      (hψ.continuous_deriv_one.measurable.comp measurable_fst)
  have hFi : Integrable (fun p : ℝ × UnitAddTorus (Fin d) => ν p.2 (Iic p.1) * deriv ψ p.1)
      (volume.prod (torusMeasure d)) := by
    refine Integrable.mono' (hd.norm.mul_prod hV) hFm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (signed_norm_apply_le _ _) (norm_nonneg _)
  have hFB : Integrable (fun p : ℝ × UnitAddTorus (Fin d) => ν p.2 (Iic p.1) * deriv ψ p.1)
      (volume.prod ((torusMeasure d).restrict B)) := by
    have h := hFi.restrict (s := (univ : Set ℝ) ×ˢ B)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine ⟨hFi, ?_⟩
  rw [← h1, hibp]
  congr 1
  calc
    (∫ t, ρ (Iic t) * deriv ψ t) =
        ∫ t, (∫ x in B, ν x (Iic t) * deriv ψ t ∂torusMeasure d) := by
      congr 1; funext t; rw [hρ, integral_mul_const]
    _ = ∫ x in B, (∫ t, ν x (Iic t) * deriv ψ t) ∂torusMeasure d :=
      integral_integral_swap (f := fun t x => ν x (Iic t) * deriv ψ t) hFB

/-- For one interior time test, almost every time section satisfies the weak identity with the
section of a disintegration of the time derivative. -/
private theorem ae_section_test {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
    (hu : Integrable u (cylinderMeasure d T))
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A))
    (hV : Integrable (fun x => (ν x).variation.real univ) (torusMeasure d))
    (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ioo 0 T) :
    ∀ᵐ x ∂torusMeasure d,
      (∫ t in Ioo 0 T, u (t, x) * deriv ψ t) = ∫ t, ν x (Iic t) * deriv ψ t := by
  obtain ⟨E, hE⟩ := hc.deriv.exists_bound_of_continuous hψ.continuous_deriv_one
  have hg : Integrable (fun z => u z * deriv ψ z.1) (cylinderMeasure d T) :=
    hu.mul_bdd (hψ.continuous_deriv_one.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hE z.1)
  have hFi := (setIntegral_time_test_of_rect hmeas hV hrect hψ hc univ MeasurableSet.univ).1
  have h1i : Integrable (fun x => ∫ t in Ioo 0 T, u (t, x) * deriv ψ t) (torusMeasure d) :=
    hg.integral_prod_right
  have h2i : Integrable (fun x => ∫ t, ν x (Iic t) * deriv ψ t) (torusMeasure d) :=
    hFi.integral_prod_right
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => h1i.integrableOn)
    (fun s _ _ => h2i.integrableOn) fun B hB _ => ?_
  have hA := spatial_test_setIntegral hu htime ψ hψ hc hi B hB
  have hBt := (setIntegral_time_test_of_rect hmeas hV hrect hψ hc B hB).2
  rw [hA] at hBt
  have hrs : (cylinderMeasure d T).restrict (Prod.snd ⁻¹' B) =
      (volume.restrict (Ioo 0 T)).prod ((torusMeasure d).restrict B) := by
    change ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)).restrict (Prod.snd ⁻¹' B) = _
    rw [show Prod.snd ⁻¹' B = (univ : Set ℝ) ×ˢ B by ext z; simp, ← Measure.prod_restrict,
      Measure.restrict_univ]
  have hcyl : (∫ z in Prod.snd ⁻¹' B, u z * deriv ψ z.1 ∂cylinderMeasure d T) =
      ∫ x in B, (∫ t in Ioo 0 T, u (t, x) * deriv ψ t) ∂torusMeasure d := by
    rw [hrs]
    exact integral_prod_symm _ (hrs ▸ hg.restrict)
  rw [← hcyl]
  exact neg_inj.mp hBt

/-- Vanishing of countably many continuous functionals a.e. gives simultaneous vanishing of all
of them, by second countability. -/
private theorem ae_forall_continuous_zero' {α X ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace X] [SecondCountableTopology X]
    (F : α → X) (L : ι → X → ℝ) (hL : ∀ i, Continuous (L i))
    (h : ∀ i, ∀ᵐ a ∂μ, L i (F a) = 0) :
    ∀ᵐ a ∂μ, ∀ i, L i (F a) = 0 := by
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => {x : X | L i x ≠ 0}) (fun i => (isClosed_eq (hL i) continuous_const).isOpen_compl)
  filter_upwards [(ae_ball_iff hS).mpr (fun i _ => h i)] with a ha
  intro i
  by_contra hne
  have hx : F a ∈ ⋃ i, {x : X | L i x ≠ 0} := mem_iUnion.mpr ⟨i, hne⟩
  rw [← hcover] at hx
  obtain ⟨j, hj, hjne⟩ := mem_iUnion₂.mp hx
  exact hjne (ha j hj)

/-- Almost every time section satisfies the weak identity for every interior time test at once. -/
private theorem ae_section_all_tests {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
    (hu : Integrable u (cylinderMeasure d T))
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A))
    (hV : Integrable (fun x => (ν x).variation.real univ) (torusMeasure d))
    (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) :
    ∀ᵐ x ∂torusMeasure d, ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, (u (t, x) - ν x (Iic t)) * deriv ψ t) = 0 := by
  classical
  let m : Measure ℝ := volume.restrict (Ioo 0 T)
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsSeparable m := isSeparable_of_sigmaFinite _
  let : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (Lp ℝ 1 m) := Lp.SecondCountableTopology
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent 1) 1⟩
  have hcdf := sectional_cdf_measurable hmeas
  let G : UnitAddTorus (Fin d) → ℝ → ℝ := fun x t => u (t, x) - ν x (Iic t)
  have hGi : ∀ᵐ x ∂torusMeasure d, Integrable (G x) m := by
    filter_upwards [hu.prod_left_ae] with x hx
    have hqm : Measurable (fun t => ν x (Iic t)) := hcdf.comp measurable_prodMk_right
    exact hx.sub ((integrable_const ((ν x).variation.real univ)).mono'
      hqm.aestronglyMeasurable (Eventually.of_forall fun t => signed_norm_apply_le _ _))
  let F : UnitAddTorus (Fin d) → Lp ℝ 1 m := fun x =>
    if hx : Integrable (G x) m then hx.toL1 (G x) else 0
  let ι := {ψ : ℝ → ℝ // ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T}
  have hmem (ψ : ι) : MemLp (deriv ψ.1) ⊤ m := by
    obtain ⟨C, hC⟩ := ψ.2.2.1.deriv.exists_bound_of_continuous ψ.2.1.continuous_deriv_one
    exact memLp_top_of_bound ψ.2.1.continuous_deriv_one.aestronglyMeasurable C
      (Eventually.of_forall hC)
  let L : ι → Lp ℝ 1 m → ℝ := fun ψ =>
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing m 1 (ENNReal.conjExponent 1)).flip
      (((hmem ψ).mono_exponent le_top).toLp (deriv ψ.1))
  have hL (ψ : ι) : Continuous (L ψ) := ContinuousLinearMap.continuous _
  have hLapp (ψ : ι) (f : Lp ℝ 1 m) : L ψ f = ∫ t, f t * deriv ψ.1 t ∂m := by
    dsimp only [L]
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae ((ae_eq_refl f).mul (MemLp.coeFn_toLp _))
  have hFG (x : UnitAddTorus (Fin d)) (hx : Integrable (G x) m) (ψ : ι) :
      L ψ (F x) = ∫ t in Ioo 0 T, (u (t, x) - ν x (Iic t)) * deriv ψ.1 t := by
    rw [hLapp]
    simp only [F, dite_eq_left hx]
    exact integral_congr_ae (hx.coeFn_toL1.mul (ae_eq_refl _))
  have hzero : ∀ ψ : ι, ∀ᵐ x ∂torusMeasure d, L ψ (F x) = 0 := by
    intro ψ
    obtain ⟨hψ, hc, hi⟩ := ψ.2
    filter_upwards [hGi, hu.prod_left_ae, ae_section_test hu htime hmeas hV hrect hψ hc hi]
      with x hx hux heq
    rw [hFG x hx]
    obtain ⟨E, hE⟩ := hc.deriv.exists_bound_of_continuous hψ.continuous_deriv_one
    have hqm : Measurable (fun t => ν x (Iic t)) := hcdf.comp measurable_prodMk_right
    have hq : Integrable (fun t => ν x (Iic t) * deriv ψ.1 t) m :=
      ((integrable_const ((ν x).variation.real univ)).mono'
        hqm.aestronglyMeasurable (Eventually.of_forall fun t => signed_norm_apply_le _ _)).mul_bdd
        hψ.continuous_deriv_one.aestronglyMeasurable (Eventually.of_forall hE)
    have hdz (t : ℝ) (ht : t ∉ Ioo 0 T) : deriv ψ.1 t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => ht (hi (tsupport_deriv_subset h)))
    have hres : (∫ t in Ioo 0 T, ν x (Iic t) * deriv ψ.1 t) = ∫ t, ν x (Iic t) * deriv ψ.1 t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hdz t ht, mul_zero])
    simp_rw [sub_mul]
    rw [integral_sub (hux.mul_bdd hψ.continuous_deriv_one.aestronglyMeasurable
      (Eventually.of_forall hE)) hq, hres, heq, sub_self]
  filter_upwards [ae_forall_continuous_zero' F L hL hzero, hGi] with x hx hGx
  intro ψ hψ hc hi
  rw [← hFG x hGx ⟨ψ, hψ, hc, hi⟩]
  exact hx ⟨ψ, hψ, hc, hi⟩

/-- A finite signed weak time derivative on the cylinder slices into normalized BV time sections,
whose signed derivatives reconstruct it on measurable rectangles. -/
theorem temporal_sectional_reconstruction {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : Integrable u (cylinderMeasure d T))
    (hμ : μ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) :
    ∃ (v : ℝ × UnitAddTorus (Fin d) → ℝ)
      (ν : UnitAddTorus (Fin d) → SignedMeasure ℝ),
      Measurable v ∧ v =ᵐ[cylinderMeasure d T] u ∧
      (∀ᵐ x ∂torusMeasure d,
        ∃ hv : BoundedVariationOn (fun t => v (t, x)) univ,
          (∀ t, ContinuousWithinAt (fun s => v (s, x)) (Ici t) t) ∧
          ContinuousAt (fun t => v (t, x)) T ∧
          (∀ t ≤ 0, v (t, x) = v (0, x)) ∧
          (∀ t, T ≤ t → v (t, x) = v (T, x)) ∧
          ν x = hv.vectorMeasure ∧ (ν x).variation (Ioo 0 T)ᶜ = 0 ∧
          Integrable (fun t => v (t, x)) (volume.restrict (Ioo 0 T)) ∧
          ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Ioo 0 T →
            (ν x).Integrable ψ ∧
            Integrable (fun t => v (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
            (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, v (t, x) * deriv ψ t)) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun x => ν x A) ∧
        Integrable (fun x => ν x A) (torusMeasure d) ∧
        Measurable (fun x => (ν x).variation A)) ∧
      (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤ ∧
      (∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
        MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) := by
  -- A Borel representative of `u` satisfies the same hypotheses.
  set u₀ := hu.1.mk u with hu₀def
  have hu₀m : Measurable u₀ := hu.1.stronglyMeasurable_mk.measurable
  have hu₀u : u₀ =ᵐ[cylinderMeasure d T] u := hu.1.ae_eq_mk.symm
  have hu₀ : Integrable u₀ (cylinderMeasure d T) := hu.congr hu₀u.symm
  have htime₀ : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u₀ z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u₀ z * φ.timeDeriv z ∂cylinderMeasure d T) := by
    intro φ hφ
    obtain ⟨h1, h2, h3⟩ := htime φ hφ
    have hae : (fun z => u₀ z * φ.timeDeriv z) =ᵐ[cylinderMeasure d T]
        (fun z => u z * φ.timeDeriv z) := hu₀u.mul (ae_eq_refl _)
    exact ⟨h1, h2.congr hae.symm, h3.trans (by rw [integral_congr_ae hae])⟩
  -- Disintegrate the derivative over the torus.
  have hac := temporal_variation_marginal_absolutelyContinuous hT hu hμ htime
  obtain ⟨ν, hνm, hνvm, hνi, hVi, -, hrect⟩ := exists_signed_disintegration μ (torusMeasure d) hac
  have hmeas2 : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Measurable (fun x => (ν x).variation A) :=
    fun A hA => ⟨hνm A hA, hνvm A hA⟩
  have hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧ Integrable (fun x => ν x A) (torusMeasure d) ∧
      Measurable (fun x => (ν x).variation A) :=
    fun A hA => ⟨hνm A hA, hνi A hA, hνvm A hA⟩
  have hfin : (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hVi.2
    let : IsFiniteMeasure (ν x).variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
    rw [Real.enorm_of_nonneg measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Almost every section is supported in the open interval.
  have hvar := sectional_variation_eq hmeas hfin hrect (Ioo 0 T)ᶜ univ
    measurableSet_Ioo.compl MeasurableSet.univ
  rw [show (Ioo 0 T)ᶜ ×ˢ (univ : Set (UnitAddTorus (Fin d))) =
      (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ by ext; simp, hμ,
    Measure.restrict_univ] at hvar
  have hsupp : ∀ᵐ x ∂torusMeasure d, (ν x).variation (Ioo 0 T)ᶜ = 0 :=
    (lintegral_eq_zero_iff (hνvm _ measurableSet_Ioo.compl)).mp hvar.symm
  have hall := ae_section_all_tests hu₀ htime₀ hmeas2 hVi hrect
  -- The normalized representative, written out jointly measurably.
  have hcdf := sectional_cdf_measurable hmeas2
  let c : UnitAddTorus (Fin d) → ℝ := fun x =>
    T⁻¹ * ∫ t in Ioo 0 T, (u₀ (t, x) - ν x (Iic t))
  have hcm : Measurable c := by
    have hs : StronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) => u₀ p - ν p.2 (Iic p.1)) :=
      (hu₀m.sub hcdf).stronglyMeasurable
    exact (hs.integral_prod_left' (μ := volume.restrict (Ioo 0 T))).measurable.const_mul _
  let v : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => ν z.2 (Iic z.1) + c z.2
  have hvm : Measurable v := hcdf.add (hcm.comp measurable_snd)
  have hx_all : ∀ᵐ x ∂torusMeasure d,
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), v (t, x) = u₀ (t, x)) ∧
      ∃ hv : BoundedVariationOn (fun t => v (t, x)) univ,
        (∀ t, ContinuousWithinAt (fun s => v (s, x)) (Ici t) t) ∧
        ContinuousAt (fun t => v (t, x)) T ∧
        (∀ t ≤ 0, v (t, x) = v (0, x)) ∧
        (∀ t, T ≤ t → v (t, x) = v (T, x)) ∧
        ν x = hv.vectorMeasure ∧ (ν x).variation (Ioo 0 T)ᶜ = 0 ∧
        Integrable (fun t => v (t, x)) (volume.restrict (Ioo 0 T)) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Ioo 0 T →
          (ν x).Integrable ψ ∧
          Integrable (fun t => v (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
          (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, v (t, x) * deriv ψ t) := by
    filter_upwards [hall, hsupp, hu₀.prod_left_ae] with x hx hsx hfx
    have htrip : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 T →
        (ν x).Integrable ψ ∧
        Integrable (fun t => u₀ (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
        (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, u₀ (t, x) * deriv ψ t) := by
      intro ψ hψ hc hi
      obtain ⟨hνψ, hprod, hibp⟩ := signed_cumulative_ibp (ν x) hψ hc
      obtain ⟨E, hE⟩ := hc.deriv.exists_bound_of_continuous hψ.continuous_deriv_one
      have hfψ : Integrable (fun t => u₀ (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) :=
        hfx.mul_bdd hψ.continuous_deriv_one.aestronglyMeasurable (Eventually.of_forall hE)
      have hdz (t : ℝ) (ht : t ∉ Ioo 0 T) : deriv ψ t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => ht (hi (tsupport_deriv_subset h)))
      have hres : (∫ t in Ioo 0 T, ν x (Iic t) * deriv ψ t) = ∫ t, ν x (Iic t) * deriv ψ t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hdz t ht, mul_zero])
      have h0 := hx ψ hψ hc hi
      simp_rw [sub_mul] at h0
      rw [integral_sub hfψ hprod.restrict, hres] at h0
      refine ⟨hνψ, hfψ, ?_⟩
      rw [hibp]
      linarith
    obtain ⟨w, hwf, hw, hwr, hwT, hwl, hwR, hνw, -, -⟩ :=
      (interval_derivative_iff_normalized hT (fun t => u₀ (t, x)) (ν x)).mp ⟨hfx, hsx, htrip⟩
    have hbot : Tendsto w atBot (𝓝 (w 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (hwl t ht).symm
    have hweq (t : ℝ) : w t = ν x (Iic t) + w 0 := by
      rw [hνw, hw.vectorMeasure_Iic, (hwr t).rightLim_eq, hbot.limUnder_eq]
      ring
    have hdiff : (fun t => u₀ (t, x) - ν x (Iic t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun _ => w 0 := by
      filter_upwards [hwf] with t ht
      rw [← ht, hweq t]
      ring
    have hcx : c x = w 0 := by
      change T⁻¹ * (∫ t in Ioo 0 T, (u₀ (t, x) - ν x (Iic t))) = w 0
      rw [integral_congr_ae hdiff, setIntegral_const, Real.volume_real_Ioo_of_le hT.le,
        sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    have hvt (t : ℝ) : v (t, x) = w t := by
      change ν x (Iic t) + c x = w t
      rw [hcx, hweq t]
    have hvx : (fun t => v (t, x)) = w := funext hvt
    have hint : Integrable w (volume.restrict (Ioo 0 T)) := hfx.congr hwf.symm
    refine ⟨?_, ?_⟩
    · filter_upwards [hwf] with t ht
      rw [hvt, ht]
    have key : ∀ g : ℝ → ℝ, g = w →
        ∃ hv : BoundedVariationOn g univ,
          (∀ t, ContinuousWithinAt g (Ici t) t) ∧ ContinuousAt g T ∧
          (∀ t ≤ 0, g t = g 0) ∧ (∀ t, T ≤ t → g t = g T) ∧
          ν x = hv.vectorMeasure ∧ (ν x).variation (Ioo 0 T)ᶜ = 0 ∧
          Integrable g (volume.restrict (Ioo 0 T)) ∧
          ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Ioo 0 T →
            (ν x).Integrable ψ ∧
            Integrable (fun t => g t * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
            (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, g t * deriv ψ t) := by
      intro g hg
      subst hg
      refine ⟨hw, hwr, hwT, hwl, hwR, hνw, hsx, hint, fun ψ hψ hc hi => ?_⟩
      obtain ⟨h1, h2, h3⟩ := htrip ψ hψ hc hi
      have hae : (fun t => g t * deriv ψ t) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t => u₀ (t, x) * deriv ψ t := hwf.mul (ae_eq_refl _)
      exact ⟨h1, h2.congr hae.symm, h3.trans (congrArg Neg.neg (integral_congr_ae hae).symm)⟩
    exact key _ hvx
  have hset : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | v z = u₀ z} :=
    measurableSet_eq_fun hvm hu₀m
  have hvu₀ : v =ᵐ[cylinderMeasure d T] u₀ := by
    change ∀ᵐ z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d), v z = u₀ z
    rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm hset]
    filter_upwards [hx_all] with x hx using hx.1
  refine ⟨v, ν, hvm, hvu₀.trans hu₀u, ?_, hmeas, hfin, hrect⟩
  filter_upwards [hx_all] with x hx using hx.2

end AnalysisBase.BoundedVariation
