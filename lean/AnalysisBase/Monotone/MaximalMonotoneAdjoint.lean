/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.MaximalMonotoneLinear

/-!
# Self-adjointness of maximal monotone symmetric linear operators in Hilbert space

This module proves Proposition 7.6 from Section 7.4 of H. Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations* (2011), printed p. 193:

* `AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`: **Proposition
  7.6** (p. 193) — every maximal monotone symmetric unbounded linear operator `A : H →ₗ.[ℝ] H` on a
  real Hilbert space `H` is self-adjoint (`A.adjoint = A`).
-/

open scoped RealInnerProductSpace

namespace AnalysisBase.Monotone

/-- **Brezis Proposition 7.6 (p. 193).** Let `A : H →ₗ.[ℝ] H` be a maximal monotone unbounded
linear operator on a real Hilbert space `H`. If `A` is symmetric (`A.IsFormalAdjoint A`, i.e.,
`⟪A u, v⟫ = ⟪u, A v⟫` for all `u, v ∈ D(A)`), then `A` is self-adjoint (`IsSelfAdjoint A`, i.e.,
`A.adjoint = A`, so `D(A*) = D(A)` and `A* = A`).

By Proposition 7.1(a), `D(A)` is dense in `H`, so Mathlib's Hilbert-space unbounded adjoint
`A.adjoint` (`LinearPMap.adjoint`) agrees with the classical Hilbert adjoint rather than its `0`
junk branch. -/
theorem IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) (hsym : A.IsFormalAdjoint A) :
    IsSelfAdjoint A := by
  have hdense : Dense (A.domain : Set H) := hA.dense_isClosed_and_resolvent.1
  have hle : A ≤ A.adjoint := hsym.le_adjoint hdense
  have hdom : A.adjoint.domain ≤ A.domain := by
    intro u hu
    let u' : A.adjoint.domain := ⟨u, hu⟩
    obtain ⟨u₁, hu₁⟩ := hA.2 (u + A.adjoint u')
    obtain ⟨v, hv⟩ := hA.2 (u - (u₁ : H))
    have hadj : ⟪u, A v⟫ = ⟪A.adjoint u', (v : H)⟫ :=
      ((LinearPMap.adjoint_isFormalAdjoint hdense) u' v).symm
    have hsym' : ⟪(u₁ : H), A v⟫ = ⟪A u₁, (v : H)⟫ := (hsym u₁ v).symm
    have h_inner_zero : ⟪u - (u₁ : H), u - (u₁ : H)⟫ = 0 := by
      calc
        ⟪u - (u₁ : H), u - (u₁ : H)⟫ = ⟪u - (u₁ : H), (v : H) + A v⟫ := by rw [hv]
        _ = (⟪u, (v : H)⟫ + ⟪u, A v⟫) - (⟪(u₁ : H), (v : H)⟫ + ⟪(u₁ : H), A v⟫) := by
          rw [inner_sub_left, inner_add_right, inner_add_right]
        _ = (⟪u, (v : H)⟫ + ⟪A.adjoint u', (v : H)⟫) -
              (⟪(u₁ : H), (v : H)⟫ + ⟪A u₁, (v : H)⟫) := by
          rw [hadj, hsym']
        _ = ⟪u + A.adjoint u', (v : H)⟫ - ⟪(u₁ : H) + A u₁, (v : H)⟫ := by
          rw [← inner_add_left, ← inner_add_left]
        _ = 0 := by rw [hu₁, sub_self]
    have h_eq : u = (u₁ : H) := sub_eq_zero.mp (inner_self_eq_zero.mp h_inner_zero)
    exact h_eq ▸ u₁.2
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end AnalysisBase.Monotone
