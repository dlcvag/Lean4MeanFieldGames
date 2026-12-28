/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Decomposition for Lipschitz self-maps of Euclidean space
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory
open scoped NNReal

/-- **Borel decomposition for a Lipschitz self-map** (Evans–Gariepy, Lemma 3.6, p. 132): if
`h : ℝ^n → ℝ^n` is Lipschitz, `t > 1` and `B := {x | Dh(x) exists, Jh(x) > 0}`, there are countably
many Borel sets `D k`, covering `B` up to an `ℒⁿ`-null set, with `h` injective on each `D k` and a
symmetric automorphism `S k` such that `(S k)⁻¹ ∘ h` on `D k` and `(h|D k)⁻¹ ∘ S k` on
`(S k)⁻¹(h(D k))` are `t`-Lipschitz and `t⁻ⁿ |det S k| ≤ Jh ≤ tⁿ |det S k|` on `D k`. Here
`Jh x = (fderiv ℝ h x).normDet`, which equals `|det Dh(x)|` for a self-map. The bound on `Jh` is
required at every point of `D k`, and so includes that `h` is differentiable there (the book's
proof gives it almost everywhere on `D k`, and a Borel null set is removed). The pieces are also
pairwise disjoint, as the book assumes at its first use. -/
theorem exists_borel_decomposition_lipschitz_self {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hh : LipschitzWith K h) {t : ℝ≥0} (ht : 1 < t) :
    ∃ (D : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (S : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ k, MeasurableSet (D k)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      volume ({x | DifferentiableAt ℝ h x ∧
          0 < (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet} \
        ⋃ k, D k) = 0 ∧
      (∀ k, Set.InjOn h (D k)) ∧
      (∀ k, LinearMap.IsSymmetric
        ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
      (∀ k, LipschitzOnWith t ((S k).symm ∘ h) (D k)) ∧
      (∀ k, LipschitzOnWith t (Function.invFunOn h (D k) ∘ S k) (S k ⁻¹' (h '' D k))) ∧
      (∀ k, ∀ x ∈ D k, DifferentiableAt ℝ h x ∧
        ((t : ℝ) ^ n)⁻¹ * |LinearMap.det
            ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
          (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet ∧
        (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det
            ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|) := by
  sorry

end AnalysisBase.GeometricMeasure
