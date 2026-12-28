/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani

/-!
# Signed Riesz representation on a compact metric space

The four G7 contracts of `GR_VARIATIONAL_PLAN.md`: scalar signed representation,
total variation norm equality, and both directions of finite-coordinate representation.
Source: Brezis, Theorem 4.31, printed p. 116, with pp. 115–116
(`brezisFunctionalAnalysisSobolev2010`); the compact metric extension and coordinate assembly
support Gomes–Ricciardi, `final_version.tex`, lines 1196–1211.

The scalar statements are corollaries of the compact Hausdorff theorems in
`AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`: on a compact metric space every
finite Borel measure is regular, so the regularity hypothesis there holds automatically.
All signed integrals used on continuous tests are integrable by compactness.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

/-- On a compact metric space the total variation of a signed measure is regular. -/
private theorem totalVariation_regular_of_metric {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : SignedMeasure K) : ν.totalVariation.Regular :=
  inferInstance

/-- The norm of a represented functional is the mass of the total variation. -/
theorem signed_riesz_norm {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ))
    (ν : SignedMeasure K) (hν : ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν) :
    ‖ℓ‖ = ν.totalVariation.real univ :=
  signed_riesz_markov_kakutani_norm ℓ ν (totalVariation_regular_of_metric ν) hν

/-- Every real continuous functional on `C(K, ℝ)` has a unique signed representing measure. -/
theorem signed_riesz_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃! ν : SignedMeasure K, ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν := by
  obtain ⟨ν, ⟨-, hν⟩, huniq⟩ := signed_riesz_markov_kakutani ℓ
  exact ⟨ν, hν, fun μ hμ => huniq μ ⟨totalVariation_regular_of_metric μ, hμ⟩⟩

/-- Integration against a fixed signed measure as a continuous scalar functional. -/
private noncomputable def signedIntegralCLM {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : SignedMeasure K) : StrongDual ℝ C(K, ℝ) := by
  letI : IsFiniteMeasure ν.variation := by
    rw [← ν.totalVariation_eq_variation]
    infer_instance
  exact LinearMap.mkContinuous
    { toFun := fun u => ∫ᵛ x, u x ∂•ν
      map_add' := by
        intro u v
        exact VectorMeasure.integral_fun_add
          (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro c u
        exact VectorMeasure.integral_fun_smul ν _ c u }
    (‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * ν.variation.real Set.univ)
    (by
      intro u
      calc
        ‖∫ᵛ x, u x ∂•ν‖ ≤ ‖u‖ * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ *
            ν.variation.real Set.univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
            u.norm_coe_le_norm)
        _ = _ := by ring)

/-- Each tuple of finite signed measures defines a unique continuous coordinate functional. -/
theorem coordinate_signed_integral_exists {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ) (ν : Fin n → SignedMeasure K) :
    ∃! ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)),
      ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
        ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i) := by
  let ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)) :=
    ∑ i, (signedIntegralCLM (ν i)).comp
      (ContinuousLinearMap.compLeftContinuous ℝ K (EuclideanSpace.proj i))
  refine ⟨ℓ, ?_, ?_⟩
  · intro u
    simp only [ℓ, sum_apply]
    rfl
  · intro ℓ' hℓ'
    ext u
    rw [hℓ']
    simp only [ℓ, sum_apply]
    rfl

/-- A functional on Euclidean-valued continuous maps has unique signed coordinate measures. -/
theorem coordinate_riesz_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) :
    ∃! ν : Fin n → SignedMeasure K,
      ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
        ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i) := by
  classical
  let ι (i : Fin n) : C(K, ℝ) →L[ℝ] C(K, EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.compLeftContinuous ℝ K
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1))
  let π (i : Fin n) : C(K, EuclideanSpace ℝ (Fin n)) →L[ℝ] C(K, ℝ) :=
    ContinuousLinearMap.compLeftContinuous ℝ K (EuclideanSpace.proj i)
  have hinj (i j : Fin n) (f : C(K, ℝ)) (x : K) :
      (ι i f x) j = if j = i then f x else 0 := by
    change (f x • EuclideanSpace.single i 1) j = _
    simp [PiLp.single_apply]
  have hπ (i : Fin n) (u : C(K, EuclideanSpace ℝ (Fin n))) (x : K) :
      π i u x = u x i := rfl
  have hdecomp (u : C(K, EuclideanSpace ℝ (Fin n))) :
      ∑ i, ι i (π i u) = u := by
    ext x j
    simp [hinj, hπ]
  choose ν hν huniq using fun i : Fin n => signed_riesz_representation (ℓ.comp (ι i))
  refine ⟨ν, ?_, ?_⟩
  · intro u
    calc
      ℓ u = ℓ (∑ i, ι i (π i u)) := congrArg ℓ (hdecomp u).symm
      _ = ∑ i, ℓ (ι i (π i u)) := map_sum ℓ _ _
      _ = ∑ i, ∫ᵛ x, u x i ∂•(ν i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hν i (π i u)
  · intro ν' hν'
    funext i
    apply huniq i
    intro f
    change ℓ (ι i f) = _
    rw [hν']
    simp_rw [hinj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp

end AnalysisBase.FunctionalAnalysis
