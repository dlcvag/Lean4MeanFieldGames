/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Linear

/-!
# Challenge: Symmetric maximal monotone operators are self-adjoint

Target from `AnalysisBase.Monotone.MaximalMonotoneAdjoint`.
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
  sorry

end AnalysisBase.Monotone
