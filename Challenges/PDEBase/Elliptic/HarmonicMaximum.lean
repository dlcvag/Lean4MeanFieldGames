/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Classical weak maximum principle and Dirichlet uniqueness for harmonic functions

The weak maximum principle and uniqueness for the classical Dirichlet problem for harmonic
functions on a bounded nonempty open subset of Euclidean space.
-/

open InnerProductSpace

namespace PDEBase.Elliptic

/-- The weak maximum principle for harmonic functions on a bounded nonempty open subset of
Euclidean space, with boundary attainment and supremum identity. -/
theorem harmonic_weak_maximum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u U)
    (huc : ContinuousOn u (closure U)) :
    (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
      sSup (u '' closure U) = sSup (u '' frontier U) := by
  sorry

/-- Uniqueness for the classical Dirichlet problem for harmonic functions on a bounded nonempty
open subset of Euclidean space. -/
theorem harmonic_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : HarmonicOnNhd u₁ U) (hu₂ : HarmonicOnNhd u₂ U)
    (hu₁c : ContinuousOn u₁ (closure U)) (hu₂c : ContinuousOn u₂ (closure U))
    (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) :
    ∀ x ∈ closure U, u₁ x = u₂ x := by
  sorry

end PDEBase.Elliptic
