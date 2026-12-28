/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.LipschitzCoareaSlices
import AnalysisBase.GeometricMeasure.NormDetBounds
import AnalysisBase.Interface.GeometricMeasure.LipschitzNull
import AnalysisBase.Lp.LinearCoarea

/-!
# Preliminaries for the coarea formula

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Section 3.4. Part T of the proof plan `docs/proposals/EG-COAREA.md`: the Jacobian
`[[L]] = √(det (L ∘ L*))` of a linear map from a larger space (the convention of the linear coarea
formula, Lemma 3.4), its identification with `normDet (L*)`, its measurability along `fderiv`
and its bound by `K ^ m` for a `K`-Lipschitz map, the additivity of the slice integral
`I(A) = ∫ H^{n-m}(A ∩ f⁻¹{y}) dy` over countable disjoint measurable families, and the fact that
a null set has null slices for a.e. `y`.

The plan also lists transports along linear isometries (T2). They are avoided: the proof of the
coarea formula in this development works with coordinate maps on `ℝ^N` directly
(`Fin.append`, `Fin.castAdd`, `Fin.natAdd`), so no transport is needed.
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal

section Jacobian

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Jacobian `[[L]] = √(det (L ∘ L*))` of a linear map `L : U → V` (Evans–Gariepy, Theorem 3.6,
for `dim U ≥ dim V`): the convention of the linear coarea formula. -/
noncomputable def jacGE (L : U →ₗ[ℝ] V) : ℝ :=
  Real.sqrt (LinearMap.det (L ∘ₗ LinearMap.adjoint L))

theorem jacGE_eq_normDet_adjoint (L : U →ₗ[ℝ] V) : jacGE L = (LinearMap.adjoint L).normDet := by
  have h := LinearMap.normDet_sq (LinearMap.adjoint L)
  rw [LinearMap.adjoint_adjoint] at h
  unfold jacGE
  have h' : (LinearMap.adjoint L).normDet ^ 2 = LinearMap.det (L ∘ₗ LinearMap.adjoint L) := by
    simpa using h
  rw [← h', Real.sqrt_sq (LinearMap.normDet_nonneg _)]

theorem jacGE_nonneg (L : U →ₗ[ℝ] V) : 0 ≤ jacGE L := Real.sqrt_nonneg _

/-- The adjoint of a map with `‖L v‖ ≤ c ‖v‖` satisfies the same bound. -/
theorem norm_adjoint_le {L : U →ₗ[ℝ] V} {c : ℝ≥0} (hL : ∀ v, ‖L v‖ ≤ c * ‖v‖) (v : V) :
    ‖LinearMap.adjoint L v‖ ≤ c * ‖v‖ := by
  have hc := LinearMap.adjoint_inner_left L (LinearMap.adjoint L v) v
  have h1 : ‖LinearMap.adjoint L v‖ ^ 2 ≤ ‖v‖ * (c * ‖LinearMap.adjoint L v‖) := by
    rw [← real_inner_self_eq_norm_sq, hc]
    calc inner ℝ v (L (LinearMap.adjoint L v)) ≤ ‖v‖ * ‖L (LinearMap.adjoint L v)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖v‖ * (c * ‖LinearMap.adjoint L v‖) := by gcongr; exact hL _
  by_cases h0 : ‖LinearMap.adjoint L v‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖LinearMap.adjoint L v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith [mul_pos hp hp]

/-- `[[L]] ≤ c ^ dim V` if `‖L v‖ ≤ c ‖v‖`. -/
theorem jacGE_le_pow {L : U →ₗ[ℝ] V} {c : ℝ≥0} (hL : ∀ v, ‖L v‖ ≤ c * ‖v‖) :
    jacGE L ≤ (c : ℝ) ^ finrank ℝ V := by
  rw [jacGE_eq_normDet_adjoint]
  exact normDet_le_pow_of_norm_le _ (norm_adjoint_le hL)

end Jacobian

section Measurability

variable {n m : ℕ}

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

theorem continuous_jacGE : Continuous fun L : 𝔼 n →L[ℝ] 𝔼 m => jacGE (L : 𝔼 n →ₗ[ℝ] 𝔼 m) := by
  have h : (fun L : 𝔼 n →L[ℝ] 𝔼 m => jacGE (L : 𝔼 n →ₗ[ℝ] 𝔼 m)) =
      fun L => ((ContinuousLinearMap.adjoint L : 𝔼 m →L[ℝ] 𝔼 n) : 𝔼 m →ₗ[ℝ] 𝔼 n).normDet := by
    funext L
    rw [jacGE_eq_normDet_adjoint]
    rfl
  rw [h]
  exact (continuous_normDet).comp (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous

/-- The Jacobian of the derivative is a measurable function of the point. -/
theorem measurable_jacGE_fderiv (f : 𝔼 n → 𝔼 m) :
    Measurable fun x => jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) :=
  continuous_jacGE.measurable.comp (measurable_fderiv ℝ f)

/-- A `K`-Lipschitz map has `[[Df(x)]] ≤ K ^ m` wherever it is differentiable. -/
theorem jacGE_fderiv_le_pow {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) (x : 𝔼 n) :
    jacGE (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ≤ (K : ℝ) ^ m := by
  have := jacGE_le_pow (L := (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)) (c := K) (fun v => by
    refine ((fderiv ℝ f x).le_opNorm v).trans ?_
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hf)
  simpa [finrank_euclideanSpace_fin] using this

end Measurability

section Slices

variable {n m : ℕ}

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Additivity of the slice integral.** For `f` Lipschitz, `m ≤ n` and countably many pairwise
disjoint measurable sets `A i`, the slice integral
`I(A) = ∫ H^{n-m}(A ∩ f⁻¹{y}) dy` of the union is the sum of those of the sets (the slices are
null measurable for a.e. `y` by Lemma 3.5(i), so the measure is additive on them). -/
theorem lintegral_slice_iUnion {ι : Type*} [Countable ι] (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : ι → Set (𝔼 n)} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ∫⁻ y : 𝔼 m, μHE[n - m] ((⋃ i, A i) ∩ f ⁻¹' {y}) =
      ∑' i, ∫⁻ y : 𝔼 m, μHE[n - m] (A i ∩ f ⁻¹' {y}) := by
  have hae : ∀ᵐ y : 𝔼 m, ∀ i, NullMeasurableSet (A i ∩ f ⁻¹' {y})
      (μHE[n - m] : Measure (𝔼 n)) :=
    ae_all_iff.2 fun i =>
      ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz hmn hf (hA i).nullMeasurableSet
  have h1 : ∀ᵐ y : 𝔼 m, μHE[n - m] ((⋃ i, A i) ∩ f ⁻¹' {y}) =
      ∑' i, μHE[n - m] (A i ∩ f ⁻¹' {y}) := by
    filter_upwards [hae] with y hy
    rw [iUnion_inter]
    exact measure_iUnion₀ (fun i j hij =>
      ((hd hij).mono inter_subset_left inter_subset_left).aedisjoint) hy
  rw [lintegral_congr_ae h1, lintegral_tsum]
  exact fun i =>
    aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz hmn hf
      (hA i).nullMeasurableSet

/-- The slice integral of a Lebesgue null set is `0`. -/
theorem lintegral_slice_eq_zero_of_volume_eq_zero (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {N : Set (𝔼 n)} (hN : volume N = 0) :
    ∫⁻ y : 𝔼 m, μHE[n - m] (N ∩ f ⁻¹' {y}) = 0 := by
  rw [lintegral_congr_ae (ae_slice_eq_zero_of_volume_eq_zero hmn hf hN)]
  simp

/-- Sets that agree a.e. have slices of equal measure for a.e. `y`. -/
theorem ae_slice_measure_eq_of_ae_eq (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A A' : Set (𝔼 n)} (h : A =ᵐ[volume] A') :
    ∀ᵐ y : 𝔼 m, μHE[n - m] (A ∩ f ⁻¹' {y}) = μHE[n - m] (A' ∩ f ⁻¹' {y}) := by
  rw [ae_eq_set] at h
  filter_upwards [ae_slice_eq_zero_of_volume_eq_zero hmn hf h.1,
    ae_slice_eq_zero_of_volume_eq_zero hmn hf h.2] with y h1 h2
  refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · convert h1 using 2; ext; simp; tauto
  · convert h2 using 2; ext; simp; tauto

/-- The slice integral only depends on the class of the set modulo null sets. -/
theorem lintegral_slice_congr_ae (hmn : m ≤ n) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A A' : Set (𝔼 n)} (h : A =ᵐ[volume] A') :
    ∫⁻ y : 𝔼 m, μHE[n - m] (A ∩ f ⁻¹' {y}) = ∫⁻ y : 𝔼 m, μHE[n - m] (A' ∩ f ⁻¹' {y}) :=
  lintegral_congr_ae (ae_slice_measure_eq_of_ae_eq hmn hf h)

end Slices

end AnalysisBase.GeometricMeasure
