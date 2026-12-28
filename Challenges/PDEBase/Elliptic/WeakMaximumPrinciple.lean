/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Classical weak maximum principle for second-order elliptic equations

The weak maximum principle, its nonnegative zeroth-order variant, and uniqueness for the
classical Dirichlet problem on a bounded nonempty open subset of Euclidean space.
-/

open Set
open scoped BigOperators

namespace PDEBase.Elliptic

/-- The weak maximum and minimum principles for a uniformly elliptic operator without
a zeroth-order term, with boundary attainment and supremum/infimum identities. -/
theorem weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) :
    ((∀ x ∈ U,
        -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) ≤ 0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
        sSup (u '' closure U) = sSup (u '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x) ∧
        sInf (u '' closure U) = sInf (u '' frontier U)) := by
  sorry

/-- The weak maximum and minimum principles for a uniformly elliptic operator with
a nonnegative zeroth-order coefficient, bounded by the positive and negative boundary parts. -/
theorem weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (hc_cont : ContinuousOn c U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hc_bdd : ∃ C : ℝ, ∀ x ∈ U, |c x| ≤ C)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    (hc_nonneg : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) :
    ((∀ x ∈ U,
        -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) +
          c x * u x ≤ 0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0) ∧
        sSup (u '' closure U) ≤ sSup ((fun x => max (u x) 0) '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) +
          c x * u x) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, -max (-u y) 0 ≤ u x) ∧
        -sSup ((fun x => max (-u x) 0) '' frontier U) ≤ sInf (u '' closure U)) := by
  sorry

/-- Classical solutions with the same right-hand side and boundary values agree on the
closure of the domain when the zeroth-order coefficient is nonnegative. -/
theorem classical_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (hc_cont : ContinuousOn c U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hc_bdd : ∃ C : ℝ, ∀ x ∈ U, |c x| ≤ C)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    (hc_nonneg : ∀ x ∈ U, 0 ≤ c x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hu₁c : ContinuousOn u₁ (closure U)) (hu₂c : ContinuousOn u₂ (closure U))
    (hsol₁ : ∀ x ∈ U,
      -(∑ i : Fin n, ∑ j : Fin n,
          a x i j *
            fderiv ℝ (fderiv ℝ u₁) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b x i * fderiv ℝ u₁ x (EuclideanSpace.single i 1) +
        c x * u₁ x = f x)
    (hsol₂ : ∀ x ∈ U,
      -(∑ i : Fin n, ∑ j : Fin n,
          a x i j *
            fderiv ℝ (fderiv ℝ u₂) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b x i * fderiv ℝ u₂ x (EuclideanSpace.single i 1) +
        c x * u₂ x = f x)
    (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) :
    ∀ x ∈ closure U, u₁ x = u₂ x := by
  sorry

end PDEBase.Elliptic
