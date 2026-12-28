/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Decomposition of the set where the derivative is injective
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory
open scoped NNReal

/-- **Borel decomposition where `Df` is injective** (Evans–Gariepy, Lemma 3.3, p. 117, under the
standing assumptions of Section 3.3: `f : ℝ^n → ℝ^m` Lipschitz, `n ≤ m`). The set
`B := {x | Df(x) exists, Jf(x) > 0}` is a countable union of Borel sets `E k` such that `f` is
injective on each `E k` and, for a symmetric automorphism `T k`, the maps `f ∘ (T k)⁻¹` and
`T k ∘ (f|E k)⁻¹` are `t`-Lipschitz and `t⁻ⁿ |det T k| ≤ Jf ≤ tⁿ |det T k|` on `E k`.
The Jacobian is `Jf x = (fderiv ℝ f x).normDet` (`LinearMap.normDet`), which is `|det S|` for
`Df(x) = O ∘ S` and is `0` when `Df(x)` is not injective. The pieces are also pairwise disjoint,
which the book arranges at its first use ("we may assume the sets are disjoint"). -/
theorem exists_borel_decomposition_injective_deriv {n m : ℕ} (hnm : n ≤ m)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ≥0} (ht : 1 < t) :
    ∃ (E : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (T : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ k, MeasurableSet (E k)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      {x | DifferentiableAt ℝ f x ∧
          0 < (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet} =
        (⋃ k, E k) ∧
      (∀ k, Set.InjOn f (E k)) ∧
      (∀ k, LinearMap.IsSymmetric
        ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
      (∀ k, LipschitzOnWith t (f ∘ (T k).symm) (T k '' E k)) ∧
      (∀ k, LipschitzOnWith t (T k ∘ Function.invFunOn f (E k)) (f '' E k)) ∧
      (∀ k, ∀ x ∈ E k,
        ((t : ℝ) ^ n)⁻¹ * |LinearMap.det
            ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
          (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet ∧
        (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det
            ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|) := by
  sorry

end AnalysisBase.GeometricMeasure
