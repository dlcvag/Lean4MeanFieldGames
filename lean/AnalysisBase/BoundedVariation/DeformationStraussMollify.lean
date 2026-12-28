/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStrictTensor

/-!
# Mollification does not increase the total deformation on the whole space

For an integrable field `u : ℝ^d → ℝ^d` and a mollifier `η`, convolving `u` with `η` does not
increase `|ε(u)|(ℝ^d)`. The proof is by duality: the pairing of `η ⋆ u` with a symmetric unit
tensor field `Φ` equals the pairing of `u` with `η ⋆ Φ`, because the normalised bump is even, and
`η ⋆ Φ` is again a symmetric unit tensor field since averaging is convex.

* `StraussWhole.SymUnitTensorField.mollify`: the field `η ⋆ Φ`.
* `StraussWhole.pairing_mollify`: the duality of the pairings.
* `StraussWhole.deformationVariation_mollify_le`: the main result.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.StraussWhole

open DeformationStrict SmoothVariationLemmas

variable {d : ℕ}

/-- The Frobenius norm of a mollified symmetric unit tensor stays at most one. -/
theorem mollify_bound (η : ContDiffBump (0 : E d)) {Φ : Fin d → Fin d → E d → ℝ}
    (hΦ : ∀ i j, Continuous (Φ i j)) (hb : ∀ x, ∑ i, ∑ j, Φ i j x ^ 2 ≤ 1) (x : E d) :
    ∑ i, ∑ j, ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ i j) x) ^ 2 ≤ 1 := by
  set a : Fin d → Fin d → ℝ := fun i j =>
    (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ i j) x with ha
  set S : ℝ := ∑ i, ∑ j, a i j ^ 2 with hSdef
  have hint (i j : Fin d) :
      Integrable (fun y => η.normed volume y * Φ i j (x - y)) volume :=
    η.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.continuous_normed (hΦ i j).locallyIntegrable x
  have hS : S = ∫ y, ∑ i, ∑ j, a i j * (η.normed volume y * Φ i j (x - y)) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, sq]
    simp only [ha, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hpt (y : E d) : ∑ i, ∑ j, a i j * (η.normed volume y * Φ i j (x - y)) ≤
      η.normed volume y * ((S + 1) / 2) := by
    have h1 : ∑ i, ∑ j, a i j * Φ i j (x - y) ≤ (S + 1) / 2 := by
      calc ∑ i, ∑ j, a i j * Φ i j (x - y)
          ≤ ∑ i, ∑ j, (a i j ^ 2 + Φ i j (x - y) ^ 2) / 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              nlinarith [sq_nonneg (a i j - Φ i j (x - y))]
        _ = (S + ∑ i, ∑ j, Φ i j (x - y) ^ 2) / 2 := by
            simp only [← Finset.sum_div, Finset.sum_add_distrib, hSdef]
        _ ≤ (S + 1) / 2 := by linarith [hb (x - y)]
    have h2 : ∑ i, ∑ j, a i j * (η.normed volume y * Φ i j (x - y)) =
        η.normed volume y * ∑ i, ∑ j, a i j * Φ i j (x - y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (η.nonneg_normed y)
  have hle : S ≤ (S + 1) / 2 := by
    calc S = ∫ y, ∑ i, ∑ j, a i j * (η.normed volume y * Φ i j (x - y)) := hS
      _ ≤ ∫ y, η.normed volume y * ((S + 1) / 2) :=
          integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (hint i j).const_mul _) (η.integrable_normed.mul_const _) hpt
      _ = (S + 1) / 2 := by rw [integral_mul_const, η.integral_normed, one_mul]
  linarith

/-- The mollification `η ⋆ Φ` of a symmetric unit tensor field on the whole space is again a
symmetric unit tensor field. -/
noncomputable def mollifyField (η : ContDiffBump (0 : E d)) (Φ : SymUnitTensorField d univ) :
    SymUnitTensorField d univ where
  val i j := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ.val i j
  smooth i j := η.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (η.contDiff_normed (n := (⊤ : ℕ∞)))
    (Φ.contDiff_one i j).continuous.locallyIntegrable
  compact i j := η.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (Φ.compact i j)
  inside _ _ := subset_univ _
  symm i j := by rw [Φ.symm i j]
  bound x := mollify_bound η (fun i j => (Φ.contDiff_one i j).continuous) Φ.bound x

/-- **Duality of the pairings.** The pairing of `η ⋆ u` with `Φ` is the pairing of `u` with
`η ⋆ Φ`. -/
theorem pairing_mollify {u : E d → E d} (hu : Integrable u volume) (η : ContDiffBump (0 : E d))
    (Φ : SymUnitTensorField d univ) :
    (∫ x in univ, ∑ i, ∑ j, (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x i *
        coordDeriv (Φ.val i j) j x) =
      ∫ x in univ, ∑ i, ∑ j, u x i * coordDeriv ((mollifyField η Φ).val i j) j x := by
  have hu' : Integrable u (volume.restrict univ) := by rwa [Measure.restrict_univ]
  have hw : Integrable (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact η.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu
  rw [integral_pairing_eq_sum hw, integral_pairing_eq_sum hu']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [setIntegral_univ]
  have hΦ := Φ.contDiff_one i j
  have h1 :=
      mollify_adjoint (u := fun y => u y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu)
      (continuous_coordDeriv_of_contDiff hΦ j)
    (hasCompactSupport_coordDeriv (Φ.compact i j) j) η
  have h2 : ∀ x, coordDeriv ((mollifyField η Φ).val i j) j x =
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] coordDeriv (Φ.val i j) j) x :=
    fun x => coordDeriv_convolution hΦ (Φ.compact i j) η j x
  simp_rw [h2, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [conv_apply hu]

/-- **Mollification does not increase the total deformation on the whole space.** -/
theorem deformationVariation_mollify_le {u : E d → E d} (hu : Integrable u volume)
    (η : ContDiffBump (0 : E d)) :
    deformationVariation univ (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ≤
      deformationVariation univ u := by
  refine iSup_le fun Φ => ?_
  rw [pairing_mollify hu η Φ]
  exact le_deformationVariation (mollifyField η Φ) u

end AnalysisBase.BoundedVariation.StraussWhole
