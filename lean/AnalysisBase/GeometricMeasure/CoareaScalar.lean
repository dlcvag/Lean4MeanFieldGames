/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.Coarea
import AnalysisBase.GeometricMeasure.CoareaTransport

/-!
# The coarea formula for a real-valued function

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.10 (p. 134) for `m = 1`, with `f : ℝⁿ → ℝ` in place of a map into `𝔼 1`. This is the
transport that Theorem 3.13 and Theorem 3.14 use: `ℝ ≃ₗᵢ 𝔼 1` is a volume-preserving linear
isometry, the Jacobian of `e ∘ f` is `|Df|`, and the slices of `e ∘ f` and of `f` agree.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The linear isometry `ℝ ≃ₗᵢ 𝔼 1`. -/
noncomputable def realToE1 : ℝ ≃ₗᵢ[ℝ] 𝔼 1 :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- The Jacobian of `e ∘ L` for a linear functional `L` is `‖L‖`. -/
theorem jacGE_realToE1_comp {n : ℕ} (L : 𝔼 n →L[ℝ] ℝ) :
    jacGE ((realToE1 : ℝ →ₗ[ℝ] 𝔼 1) ∘ₗ (L : 𝔼 n →ₗ[ℝ] ℝ)) = ‖L‖ := by
  set u : 𝔼 n := (InnerProductSpace.toDual ℝ (𝔼 n)).symm L with hu
  have hLu : ∀ x, L x = inner ℝ u x := fun x => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
  have hnorm : ‖L‖ = ‖u‖ := by rw [hu, LinearIsometryEquiv.norm_map]
  set M : 𝔼 n →ₗ[ℝ] 𝔼 1 := (realToE1 : ℝ →ₗ[ℝ] 𝔼 1) ∘ₗ (L : 𝔼 n →ₗ[ℝ] ℝ) with hM
  let B : 𝔼 1 →ₗ[ℝ] 𝔼 n :=
    { toFun := fun w => (realToE1.symm w) • u
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun c a => by simp [mul_smul] }
  have hadj : LinearMap.adjoint M = B := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro w x
    have h1 : inner ℝ w (M x) = inner ℝ (realToE1.symm w) (L x) := by
      conv_lhs => rw [← realToE1.apply_symm_apply w]
      exact realToE1.inner_map_map _ _
    rw [h1]
    change inner ℝ ((realToE1.symm w) • u) x = _
    rw [real_inner_smul_left, ← hLu]
    simp [mul_comm]
  have hMB : ∀ w, M (B w) = ‖u‖ ^ 2 • w := by
    intro w
    have h2 : L ((realToE1.symm w) • u) = ‖u‖ ^ 2 * realToE1.symm w := by
      rw [map_smul, hLu, real_inner_self_eq_norm_sq]; simp [mul_comm]
    have h3 : M (B w) = realToE1 (L ((realToE1.symm w) • u)) := rfl
    rw [h3, h2, ← smul_eq_mul, map_smul, LinearIsometryEquiv.apply_symm_apply]
  have hcomp : M ∘ₗ LinearMap.adjoint M = (‖u‖ ^ 2) • LinearMap.id := by
    ext w : 1
    rw [hadj]; exact hMB w
  unfold jacGE
  rw [hcomp, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one, pow_one,
    hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- The Jacobian of `e ∘ f` is `|Df|`, at every point. -/
theorem sqrt_det_realToE1_comp_fderiv {n : ℕ} (f : 𝔼 n → ℝ) (x : 𝔼 n) :
    Real.sqrt (LinearMap.det
      ((fderiv ℝ (realToE1 ∘ f) x : 𝔼 n →ₗ[ℝ] 𝔼 1) ∘ₗ
        LinearMap.adjoint (fderiv ℝ (realToE1 ∘ f) x : 𝔼 n →ₗ[ℝ] 𝔼 1))) = ‖fderiv ℝ f x‖ := by
  have hd : fderiv ℝ (realToE1 ∘ f) x =
      (realToE1.toContinuousLinearEquiv : ℝ →L[ℝ] 𝔼 1).comp (fderiv ℝ f x) :=
    realToE1.toContinuousLinearEquiv.comp_fderiv
  rw [hd]
  exact jacGE_realToE1_comp (fderiv ℝ f x)

/-- **Theorem 3.10 for a real-valued function** (from the case `m = 1`): for `f : ℝⁿ → ℝ`
Lipschitz, `n ≥ 1` and `A` measurable, `∫_A |Df| dx = ∫_ℝ H^{n-1}(A ∩ f⁻¹{t}) dt`. -/
theorem lintegral_enorm_fderiv_eq_lintegral_slice {n : ℕ}
    (hn : 1 ≤ n) {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ‖fderiv ℝ f x‖ₑ ∂volume = ∫⁻ t : ℝ, μHE[n - 1] (A ∩ f ⁻¹' {t}) ∂volume := by
  have hg : LipschitzWith K (realToE1 ∘ f) := by
    simpa using realToE1.isometry.lipschitzWith.comp hf
  have h := coarea_formula hn hg hA
  have hL := sqrt_det_realToE1_comp_fderiv f
  simp only [hL] at h
  rw [show ∫⁻ x in A, ‖fderiv ℝ f x‖ₑ ∂volume =
      ∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂volume from
    lintegral_congr fun x => (ofReal_norm _).symm, h]
  rw [← realToE1.measurePreserving.lintegral_comp_emb
    realToE1.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  congr 1
  ext x
  simp [realToE1.injective.eq_iff]

end AnalysisBase.GeometricMeasure
