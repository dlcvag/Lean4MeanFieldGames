/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringEstimateEquation
import AnalysisBase.Stochastic.LinearFilteringMultidimGaussian
import AnalysisBase.Stochastic.LinearFilteringRepresentation
import AnalysisBase.Stochastic.RiccatiMatrix

/-! # The estimate and its error in the multidimensional linear filtering problem

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1. In the
multidimensional linear filtering problem let `X̂_t^i` be the orthogonal projection of `X_t^i` onto
the closed span `L(Z, t)` of `1` and the coordinates `Z_s^k`, `s ≤ t`
(`IsFilteringEstimateMultidim`). This file collects the properties of the estimate `X̂`, of its
error `X - X̂` and of the error covariance `S(t) = E[(X_t - X̂_t) (X_t - X̂_t)ᵀ]`, and shows that
`L(Z, t)` contains the integrals of which the right side of the filter equation (6.3.3) is made.

## Main definitions

* `AnalysisBase.Stochastic.IsFilteringEstimateMultidim`: `X̂` is a jointly measurable version of the
  estimate.

## Main results

* `AnalysisBase.Stochastic.IsFilteringEstimateMultidim.integral_error_mul_eq_zero`: the error is
  orthogonal to `L(Z, t)`.
* `AnalysisBase.Stochastic.IsFilteringEstimateMultidim.errorCovariance_eq_integral_error_mul_state`:
  `S_ij(t) = E[(X_t^i - X̂_t^i) X_t^j]`.

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`:

* `memLp_uncurry_estimate`: the estimate is square integrable on `[0, T] × Ω`.
* `isBoundedMeasurableMatrix_errorCovariance`: `S` is measurable, and bounded on bounded intervals.
* `integral_mul_timeIntegral_estimate_eq_zero`, `integral_mul_observationIntegral_eq_zero`: a
  variable orthogonal to `L(Z, t)` is orthogonal to `∫_0^t A X̂ ds` and to
  `∫_0^t K dZ = ∫_0^t K G X ds + ∫_0^t K D dV`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Matrix

namespace AnalysisBase.Stochastic

/-- **A version of the estimate in the multidimensional linear filtering problem**: `X̂` is jointly
measurable, and for every `t` and `i`, `X̂_t^i` represents the orthogonal projection of (the class
of) `X_t^i` onto the closed span `L(Z, t)` of `1` and the coordinates `Z_s^k`, `s ≤ t`. In one
dimension this is `AnalysisBase.Stochastic.IsFilteringEstimate`. -/
structure IsFilteringEstimateMultidim {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) : Prop where
  /-- `(t, ω) ↦ X̂_t(ω)` is jointly measurable. -/
  measurable : Measurable (Function.uncurry Xhat)
  /-- `X̂_t^i` represents the projection of `X_t^i` onto `L(Z, t)`. -/
  ae_eq_starProjection : ∀ t i, ∃ Y : Lp ℝ 2 P, (Y : Ω → ℝ) =ᵐ[P] (fun ω ↦ X t ω i) ∧
    ((observationSpan Z P t).starProjection Y : Ω → ℝ) =ᵐ[P] fun ω ↦ Xhat t ω i

/-! ### The estimate and its error -/

namespace IsFilteringEstimateMultidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n m : ℕ}
  {X Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}

/-- Each coordinate of the estimate is jointly measurable. -/
theorem measurable_uncurry_coord (hXh : IsFilteringEstimateMultidim X Z Xhat P) (i : Fin n) :
    Measurable (Function.uncurry fun t ω ↦ Xhat t ω i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hXh.measurable

/-- The coordinates of the estimate are square integrable. -/
theorem memLp (hXh : IsFilteringEstimateMultidim X Z Xhat P) (t : ℝ≥0) (i : Fin n) :
    MemLp (fun ω ↦ Xhat t ω i) 2 P := by
  obtain ⟨Y, -, hp⟩ := hXh.ae_eq_starProjection t i
  exact (Lp.memLp _).ae_eq hp

/-- The coordinates of the estimate lie in `L(Z, t)`. -/
theorem toLp_mem (hXh : IsFilteringEstimateMultidim X Z Xhat P) (t : ℝ≥0) (i : Fin n) :
    (hXh.memLp t i).toLp (fun ω ↦ Xhat t ω i) ∈ observationSpan Z P t := by
  obtain ⟨Y, -, hp⟩ := hXh.ae_eq_starProjection t i
  have e : (hXh.memLp t i).toLp (fun ω ↦ Xhat t ω i) = (observationSpan Z P t).starProjection Y :=
    Lp.ext ((hXh.memLp t i).coeFn_toLp.trans hp.symm)
  rw [e]
  exact Submodule.starProjection_apply_mem _ Y

/-- **The error of the estimate is orthogonal to `L(Z, t)`**: `E[(X_t^i - X̂_t^i) ξ] = 0` for every
`ξ ∈ L(Z, t)`. -/
theorem integral_error_mul_eq_zero (hXh : IsFilteringEstimateMultidim X Z Xhat P) {t : ℝ≥0}
    (i : Fin n) (hX : MemLp (fun ω ↦ X t ω i) 2 P) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hmem : hξ.toLp ξ ∈ observationSpan Z P t) :
    ∫ ω, (X t ω i - Xhat t ω i) * ξ ω ∂P = 0 := by
  obtain ⟨Y, hY, hp⟩ := hXh.ae_eq_starProjection t i
  have h1 := integral_starProjection_mul_eq hY hξ hmem
  have h2 : ∫ ω, ((observationSpan Z P t).starProjection Y : Ω → ℝ) ω * ξ ω ∂P =
      ∫ ω, Xhat t ω i * ξ ω ∂P := integral_congr_ae (hp.mono fun ω hω ↦ by simp only [hω])
  have i1 : Integrable (fun ω ↦ X t ω i * ξ ω) P := hX.integrable_mul hξ
  have i2 : Integrable (fun ω ↦ Xhat t ω i * ξ ω) P := (hXh.memLp t i).integrable_mul hξ
  simp only [sub_mul]
  rw [integral_sub i1 i2, ← h1, h2, sub_self]

/-- The error of the estimate has mean `0`. -/
theorem integral_error_eq_zero [IsFiniteMeasure P] (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    {t : ℝ≥0} (i : Fin n) (hX : MemLp (fun ω ↦ X t ω i) 2 P) :
    ∫ ω, (X t ω i - Xhat t ω i) ∂P = 0 := by
  have h1 := hXh.integral_error_mul_eq_zero i hX (memLp_const (1 : ℝ))
    (toLp_const_mem_affineClosedSpan _ 1)
  simpa only [mul_one] using h1

/-- The error of the estimate at time `t` is orthogonal to the estimate at the times `s ≤ t`. -/
theorem integral_error_mul_estimate_eq_zero (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin n) (hX : MemLp (fun ω ↦ X t ω i) 2 P) :
    ∫ ω, (X t ω i - Xhat t ω i) * Xhat s ω j ∂P = 0 :=
  hXh.integral_error_mul_eq_zero i hX (hXh.memLp s j)
    (observationSpan_mono Z P hst (hXh.toLp_mem s j))

/-- **The error covariance** `S(t) = E[(X_t - X̂_t) (X_t - X̂_t)ᵀ]` is `E[(X_t - X̂_t) X_tᵀ]`. -/
theorem errorCovariance_eq_integral_error_mul_state
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hX : ∀ t i, MemLp (fun ω ↦ X t ω i) 2 P)
    (t : ℝ≥0) (i j : Fin n) :
    ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P =
      ∫ ω, (X t ω i - Xhat t ω i) * X t ω j ∂P := by
  have he : MemLp (fun ω ↦ X t ω i - Xhat t ω i) 2 P := (hX t i).sub (hXh.memLp t i)
  have i1 : Integrable (fun ω ↦ (X t ω i - Xhat t ω i) * X t ω j) P := he.integrable_mul (hX t j)
  have i2 : Integrable (fun ω ↦ (X t ω i - Xhat t ω i) * Xhat t ω j) P :=
    he.integrable_mul (hXh.memLp t j)
  simp only [mul_sub]
  rw [integral_sub i1 i2, hXh.integral_error_mul_estimate_eq_zero le_rfl i j (hX t i), sub_zero]

/-- The second moments of the error and of the estimate are at most those of the state. -/
theorem integral_sq_le (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hX : ∀ t i, MemLp (fun ω ↦ X t ω i) 2 P) (t : ℝ≥0) (i : Fin n) :
    ∫ ω, (X t ω i - Xhat t ω i) ^ 2 ∂P ≤ ∫ ω, X t ω i ^ 2 ∂P ∧
      ∫ ω, Xhat t ω i ^ 2 ∂P ≤ ∫ ω, X t ω i ^ 2 ∂P := by
  have he : MemLp (fun ω ↦ X t ω i - Xhat t ω i) 2 P := (hX t i).sub (hXh.memLp t i)
  have h0 := hXh.integral_error_mul_estimate_eq_zero le_rfl i i (hX t i)
  have i1 : Integrable (fun ω ↦ (X t ω i - Xhat t ω i) ^ 2) P := he.integrable_sq
  have i2 : Integrable (fun ω ↦ Xhat t ω i ^ 2) P := (hXh.memLp t i).integrable_sq
  have i3 : Integrable (fun ω ↦ (X t ω i - Xhat t ω i) * Xhat t ω i) P :=
    he.integrable_mul (hXh.memLp t i)
  have i4 : Integrable (fun ω ↦ (X t ω i - Xhat t ω i) ^ 2 + Xhat t ω i ^ 2) P := i1.add i2
  have i5 : Integrable (fun ω ↦ 2 * ((X t ω i - Xhat t ω i) * Xhat t ω i)) P := i3.const_mul 2
  have e : ∫ ω, X t ω i ^ 2 ∂P =
      ∫ ω, (X t ω i - Xhat t ω i) ^ 2 ∂P + ∫ ω, Xhat t ω i ^ 2 ∂P := by
    have e1 : ∀ ω, X t ω i ^ 2 = (X t ω i - Xhat t ω i) ^ 2 + Xhat t ω i ^ 2 +
        2 * ((X t ω i - Xhat t ω i) * Xhat t ω i) := fun ω ↦ by ring
    simp only [e1]
    rw [integral_add i4 i5, integral_add i1 i2, integral_const_mul, h0, mul_zero, add_zero]
  have n1 : 0 ≤ ∫ ω, (X t ω i - Xhat t ω i) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have n2 : 0 ≤ ∫ ω, Xhat t ω i ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  exact ⟨by linarith, by linarith⟩

end IsFilteringEstimateMultidim

/-! ### In the filtering problem -/

/-- A jointly measurable process with second moments bounded on `[0, T]` is square integrable on
`[0, T] × Ω`. -/
private lemma memLp_uncurry_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) {T : ℝ≥0}
    (hY : ∀ t ≤ T, MemLp (Y t) 2 P) {R : ℝ} (hR : ∀ t ≤ T, ∫ ω, Y t ω ^ 2 ∂P ≤ R) :
    MemLp (Function.uncurry Y) 2 ((timeVolume 0 T).prod P) := by
  refine (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2
    ⟨(hYm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ sq_nonneg _),
    lintegral_prod _ (hYm.pow_const 2).ennreal_ofReal.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal R) ?_) ?_
  · filter_upwards [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), s ∈ Icc 0 T)] with s hs
    rw [← ofReal_integral_eq_lintegral_ofReal (hY s hs.2).integrable_sq
      (ae_of_all _ fun ω ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hR s hs.2)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

namespace IsLinearFilteringProblemMultidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n m p r : ℕ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
  {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
  {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} {C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ}
  {G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ} {D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- `F` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_F (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) :
    IsBoundedMeasurableMatrix F :=
  ⟨h.measurable_F, fun T ↦ (h.bounded T).imp fun _ hM t ht ↦ (hM t ht).1⟩

/-- `C` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_C (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) :
    IsBoundedMeasurableMatrix C :=
  ⟨h.measurable_C, fun T ↦ (h.bounded T).imp fun _ hM t ht ↦ (hM t ht).2.1⟩

/-- `G` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_G (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) :
    IsBoundedMeasurableMatrix G :=
  ⟨h.measurable_G, fun T ↦ (h.bounded T).imp fun _ hM t ht ↦ (hM t ht).2.2.1⟩

/-- `D` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_D (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) :
    IsBoundedMeasurableMatrix D :=
  ⟨h.measurable_D, fun T ↦ (h.bounded T).imp fun _ hM t ht ↦ (hM t ht).2.2.2⟩

/-- `(D Dᵀ)⁻¹` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_inv (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) :
    IsBoundedMeasurableMatrix fun t ↦ (D t * (D t)ᵀ)⁻¹ :=
  ⟨fun i j ↦ measurable_matrix_inv_apply
    (h.isBoundedMeasurableMatrix_D.mul h.isBoundedMeasurableMatrix_D.transpose).measurable i j,
    h.bounded_inv⟩

variable [IsProbabilityMeasure P]

/-- The coordinates of the estimate are square integrable on `[0, T] × Ω`. -/
theorem memLp_uncurry_estimate (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (T : ℝ≥0) (i : Fin n) :
    MemLp (Function.uncurry fun t ω ↦ Xhat t ω i) 2 ((timeVolume 0 T).prod P) := by
  obtain ⟨R, hR⟩ := h.exists_integral_sq_state_le T
  exact memLp_uncurry_of_integral_sq_le (hXh.measurable_uncurry_coord i) (fun t _ ↦ hXh.memLp t i)
    fun t ht ↦ (hXh.integral_sq_le h.memLp_state t i).2.trans (hR t ht i)

omit [IsProbabilityMeasure P] in
/-- Each coordinate of `X̂_t` is measurable for `ℱ_t` up to a null set. -/
theorem aestronglyMeasurable_estimate (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (t : ℝ≥0) (i : Fin n) :
    AEStronglyMeasurable[ℱ t] (fun ω ↦ Xhat t ω i) P := by
  have hZ : ∀ a : Iic t × Fin m, Measurable[ℱ t] fun ω ↦ Z a.1 ω a.2 := fun a ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) a.2).continuous.measurable.comp
      (h.adapted_observation a.1)).mono (ℱ.mono a.1.2) le_rfl
  exact (aestronglyMeasurable_of_mem_affineClosedSpan (ℱ.le t) hZ (hXh.toLp_mem t i)).congr
    (hXh.memLp t i).coeFn_toLp

/-- The error of the estimate at time `t` is orthogonal to the observations at the times `s ≤ t`. -/
theorem integral_error_mul_observation_eq_zero
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n)
    (k : Fin m) : ∫ ω, (X t ω i - Xhat t ω i) * Z s ω k ∂P = 0 :=
  hXh.integral_error_mul_eq_zero i (h.memLp_state t i) (h.memLp_observation s k)
    (toLp_mem_affineClosedSpan (a := ((⟨s, hst⟩, k) : Iic t × Fin m)) (h.memLp_observation s k))

/-- **The error covariance is measurable, and bounded on bounded intervals.** -/
theorem isBoundedMeasurableMatrix_errorCovariance
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) {S : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P) :
    IsBoundedMeasurableMatrix S := by
  refine ⟨fun i j ↦ ?_, fun T ↦ ?_⟩
  · have he : ∀ i, Measurable (Function.uncurry fun t ω ↦ X t ω i - Xhat t ω i) := fun i ↦
      (h.measurable_uncurry_state_coord i).sub (hXh.measurable_uncurry_coord i)
    have hm : Measurable (Function.uncurry fun t ω ↦
        (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j)) := (he i).mul (he j)
    simp only [hS]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  · obtain ⟨R, hR⟩ := h.exists_integral_sq_state_le T
    refine ⟨R, fun t ht i j ↦ ?_⟩
    have he : ∀ i, MemLp (fun ω ↦ X t ω i - Xhat t ω i) 2 P := fun i ↦
      (h.memLp_state t i).sub (hXh.memLp t i)
    rw [hS]
    refine (abs_integral_mul_le_of_memLp (he i) (he j)).trans ?_
    have h1 := (hXh.integral_sq_le h.memLp_state t i).1.trans (hR t ht i)
    have h2 := (hXh.integral_sq_le h.memLp_state t j).1.trans (hR t ht j)
    linarith

/-! ### The integrals of the filter equation lie in `L(Z, t)` -/

/-- A square integrable variable orthogonal to `L(Z, t)` is orthogonal to the estimates `X̂_s`,
`s ≤ t`. -/
private lemma integral_mul_estimate_eq_zero
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) {t : ℝ≥0} {ξ : Lp ℝ 2 P}
    (hξ1 : ∫ ω, ξ ω ∂P = 0) (hξ : ∀ s ≤ t, ∀ k, ∫ ω, ξ ω * Z s ω k ∂P = 0) {s : ℝ≥0} (hst : s ≤ t)
    (j : Fin n) : ∫ ω, ξ ω * Xhat s ω j ∂P = 0 := by
  have hmem := observationSpan_mono Z P hst (hXh.toLp_mem s j)
  have h0 := (mem_affineClosedSpan_iff fun a : Iic t × Fin m ↦ h.memLp_observation a.1 a.2).1
    hmem ξ hξ1 fun a ↦ hξ a.1 a.1.2 a.2
  rw [← h0]
  exact integral_congr_ae ((hXh.memLp s j).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- **Time integrals of the estimate lie in `L(Z, t)`**, by orthogonality: if `ξ ∈ L²(P)` is
orthogonal to `1` and to the `Z_s^k`, `s ≤ t`, then `E[ξ ∫_0^t ∑_j a_j X̂^j ds] = 0` for a
deterministic `a`, measurable and bounded on `[0, t]`. -/
theorem integral_mul_timeIntegral_estimate_eq_zero
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) {t : ℝ≥0} {ξ : Lp ℝ 2 P}
    (hξ1 : ∫ ω, ξ ω ∂P = 0) (hξ : ∀ s ≤ t, ∀ k, ∫ ω, ξ ω * Z s ω k ∂P = 0)
    {a : ℝ≥0 → Fin n → ℝ} (ha : ∀ j, Measurable fun s ↦ a s j) {M : ℝ}
    (hM : ∀ s ≤ t, ∀ j, |a s j| ≤ M) :
    ∫ ω, ξ ω * ∫ s, ∑ j, a s j * Xhat s ω j ∂(timeVolume 0 t) ∂P = 0 := by
  have hu := memLp_uncurry_sum_mul (P := P) (Y := fun s ω j ↦ Xhat s ω j) ha hM
    (h.memLp_uncurry_estimate hXh t)
  have h1 := (integral_mul_integral_timeVolume (Lp.memLp ξ) hu (H := fun _ ↦ 1) measurable_const
    (M := 1) fun s _ ↦ by simp).2
  simp only [one_mul] at h1
  rw [h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(ae_restrict_mem measurableSet_Icc :
    ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t), s ∈ Icc 0 t)] with s hs
  rw [integral_mul_sum_mul fun j ↦ (Lp.memLp ξ).integrable_mul (hXh.memLp s j)]
  simp only [h.integral_mul_estimate_eq_zero hXh hξ1 hξ hs.2, mul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

/-- For `ξ ∈ L²(P)` and `u` square integrable on `[0, t] × Ω`, `s ↦ E[ξ u_s]` is integrable on
`[0, t]`. -/
private lemma integrable_integral_mul_of_memLp {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) {t : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ} (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 t).prod P)) :
    Integrable (fun s ↦ ∫ ω, ξ ω * u s ω ∂P) (timeVolume 0 t) := by
  have hξ2 : MemLp (fun z : ℝ≥0 × Ω ↦ ξ z.2) 2 ((timeVolume 0 t).prod P) := by
    rw [memLp_two_iff_integrable_sq (hξ.aestronglyMeasurable.comp_snd)]
    simpa using (integrable_const (1 : ℝ) (μ := timeVolume 0 t)).mul_prod hξ.integrable_sq
  have hprod : Integrable (fun z : ℝ≥0 × Ω ↦ ξ z.2 * u z.1 z.2) ((timeVolume 0 t).prod P) :=
    hξ2.integrable_mul hu
  exact hprod.integral_prod_left

/-- For `ξ ∈ L²(P)` with densities `g_l` against the `V^l`,
`E[ξ (∫_0^s ∑_j a_j X^j dr + ∑_l ∫_0^s b_l dV^l)] = ∫_0^s (∑_j a_j E[ξ X^j] + ∑_l b_l g_l) dr`. -/
private lemma integral_mul_state_add_noise_eq
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) {t : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) {g : Fin r → ℝ≥0 → ℝ} (hg : ∀ l, MemLp (g l) 2 (timeVolume 0 t))
    (hgeq : ∀ l, ∀ s ≤ t, ∀ φ : ℝ≥0 → ℝ, Measurable φ → MemLp φ 2 (timeVolume 0 t) →
      ∫ ω, ξ ω * itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun s _ ↦ φ s) ω ∂P =
        ∫ q, φ q * g l q ∂(timeVolume 0 s))
    {a : ℝ≥0 → Fin n → ℝ} (ha : ∀ j, Measurable fun s ↦ a s j) {b : ℝ≥0 → Fin r → ℝ}
    (hb : ∀ l, Measurable fun s ↦ b s l) {M N : ℝ} (haM : ∀ s ≤ t, ∀ j, |a s j| ≤ M)
    (hbN : ∀ s ≤ t, ∀ l, |b s l| ≤ N) :
    Integrable (fun q ↦ ∑ j, a q j * ∫ ω, ξ ω * X q ω j ∂P + ∑ l, b q l * g l q)
        (timeVolume 0 t) ∧
      ∀ s ≤ t, ∫ ω, ξ ω * (∫ q, ∑ j, a q j * X q ω j ∂(timeVolume 0 s) +
        ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun s _ ↦ b s l) ω) ∂P =
          ∫ q, (∑ j, a q j * ∫ ω, ξ ω * X q ω j ∂P + ∑ l, b q l * g l q) ∂(timeVolume 0 s) := by
  have hu := memLp_uncurry_sum_mul (P := P) (Y := fun q ω j ↦ X q ω j) ha haM
    (h.memLp_uncurry_state t)
  have hE : ∀ q, ∫ ω, ξ ω * ∑ j, a q j * X q ω j ∂P =
      ∑ j, a q j * ∫ ω, ξ ω * X q ω j ∂P := fun q ↦
    integral_mul_sum_mul fun j ↦ hξ.integrable_mul (h.memLp_state q j)
  have hi1 : Integrable (fun q ↦ ∑ j, a q j * ∫ ω, ξ ω * X q ω j ∂P) (timeVolume 0 t) := by
    simp only [← hE]
    exact integrable_integral_mul_of_memLp hξ hu
  have hbL : ∀ l, MemLp (fun q ↦ b q l) 2 (timeVolume 0 t) := fun l ↦
    memLp_two_timeVolume_of_abs_le (hb l) fun q hq ↦ hbN q hq l
  have hi2l : ∀ l, Integrable (fun q ↦ b q l * g l q) (timeVolume 0 t) := fun l ↦
    (hbL l).integrable_mul (hg l)
  have hi2 : Integrable (fun q ↦ ∑ l, b q l * g l q) (timeVolume 0 t) :=
    integrable_finsetSum _ fun l _ ↦ hi2l l
  refine ⟨hi1.add hi2, fun s hs ↦ ?_⟩
  have hmono := timeVolume_zero_mono hs
  have h1 := integral_mul_eq_add_integral_add_of_ae_eq (b := s) (y := fun _ ↦ 0) (ζ := ξ)
    (hu.mono_measure (Measure.prod_mono hmono le_rfl)) MemLp.zero'
    (memLp_sum_itoIntegral V ℱ P s b) Filter.EventuallyEq.rfl hξ
  have hiN : ∀ l, Integrable (fun ω ↦ ξ ω *
      itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun s _ ↦ b s l) ω) P := fun l ↦
    hξ.integrable_mul (Lp.memLp _)
  have hN : ∫ ω, ξ ω * ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun s _ ↦ b s l) ω ∂P =
      ∫ q, ∑ l, b q l * g l q ∂(timeVolume 0 s) := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hiN l,
      integral_finsetSum _ fun l _ ↦ (hi2l l).mono_measure hmono]
    exact Finset.sum_congr rfl fun l _ ↦ hgeq l s hs _ (hb l) (hbL l)
  simp only [zero_add, mul_zero, integral_zero] at h1
  rw [h1, hN, integral_add (hi1.mono_measure hmono) (hi2.mono_measure hmono)]
  simp only [hE]

omit [IsProbabilityMeasure P] in
/-- `∑_j (K G)_ij x_j = ∑_k K_ik ∑_j G_kj x_j`. -/
private lemma sum_mul_apply_mul {ι : Type*} [Fintype ι] (K : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) ι ℝ) (x : ι → ℝ) (i : Fin n) :
    ∑ j, (K * A) i j * x j = ∑ k, K i k * ∑ j, A k j * x j := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **The integral `∫_0^t K dZ` lies in `L(Z, t)`**, by orthogonality: if `ξ ∈ L²(P)` is orthogonal
to `1` and to the `Z_s^k`, `s ≤ t`, then it is orthogonal to the coordinates of
`∫_0^t K dZ = ∫_0^t K G X ds + ∫_0^t K D dV`, for a deterministic matrix `K`, measurable and
bounded on bounded intervals. -/
theorem integral_mul_observationIntegral_eq_zero
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) {t : ℝ≥0} {ξ : Lp ℝ 2 P}
    (hξ : ∀ s ≤ t, ∀ k, ∫ ω, ξ ω * Z s ω k ∂P = 0) {K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ}
    (hK : IsBoundedMeasurableMatrix K) (i : Fin n) :
    ∫ ω, ξ ω * (∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) +
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω) ∂P = 0 := by
  obtain ⟨M, hM⟩ := h.isBoundedMeasurableMatrix_G.bounded t
  obtain ⟨N, hN⟩ := h.isBoundedMeasurableMatrix_D.bounded t
  have hKG := hK.mul h.isBoundedMeasurableMatrix_G
  have hKD := hK.mul h.isBoundedMeasurableMatrix_D
  obtain ⟨M', hM'⟩ := hKG.bounded t
  obtain ⟨N', hN'⟩ := hKD.bounded t
  -- the densities of `ξ` against the noises of the observations
  have hgex := fun l ↦ exists_density_integral_mul_itoIntegral
    (h.isFilteredPreBrownianMotion_V.isFilteredPreBrownianReal_coord l) t (Lp.memLp ξ)
  choose g _ hg hgeq using hgex
  -- `0 = E[ξ Z_s^k] = ∫_0^s (∑_j G_kj E[ξ X^j] + ∑_l D_kl g_l) dr` for all `s ≤ t`
  have hobs : ∀ k, ∀ᵐ q : ℝ≥0 ∂(timeVolume 0 t),
      ∑ j, G q k j * ∫ ω, ξ ω * X q ω j ∂P + ∑ l, D q k l * g l q = 0 := by
    intro k
    obtain ⟨hi, heq⟩ := h.integral_mul_state_add_noise_eq (Lp.memLp ξ) hg hgeq
      (a := fun s j ↦ G s k j) (b := fun s l ↦ D s k l) (h.measurable_G k) (h.measurable_D k)
      (fun s hs j ↦ hM s hs k j) (fun s hs l ↦ hN s hs k l)
    have hder := ae_hasDerivAt_of_eq_integral_timeVolume hi (ψ := fun _ ↦ 0) fun s hs ↦ by
      rw [← heq s hs, ← hξ s hs k]
      exact integral_congr_ae ((h.observation_ae_eq s k).mono fun ω hω ↦ by simp only [hω])
    filter_upwards [hder] with q hq
    exact hq.unique (hasDerivAt_const _ _)
  obtain ⟨-, heq⟩ := h.integral_mul_state_add_noise_eq (Lp.memLp ξ) hg hgeq
    (a := fun s j ↦ (K s * G s) i j) (b := fun s l ↦ (K s * D s) i l) (hKG.measurable i)
    (hKD.measurable i) (fun s hs j ↦ hM' s hs i j) (fun s hs l ↦ hN' s hs i l)
  rw [heq t le_rfl]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_all_iff.2 hobs] with q hq
  rw [sum_mul_apply_mul, sum_mul_apply_mul, ← Finset.sum_add_distrib]
  simp only [← mul_add, hq, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

end IsLinearFilteringProblemMultidim

end AnalysisBase.Stochastic
