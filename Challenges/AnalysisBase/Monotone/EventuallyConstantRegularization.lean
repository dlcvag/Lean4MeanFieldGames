/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: Weak variational inequalities in the limit of an eventually constant regularization

Target from `AnalysisBase.Monotone.EventuallyConstantRegularization`.
-/

open Filter Set

open scoped Topology

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Limit of regularized weak variational inequalities with operators eventually constant at
each test.** Let `K` be closed and convex, `u n ∈ K`, `u n` converge weakly to `u₀`, and
`ε n → 0`. If each `u n` satisfies the weak variational inequality for `A n + ε n • B` against
tests in `D`, then `u₀ ∈ K`, and at every test `v ∈ D` and every dual element `L` with
`A n v = L` for all large `n`, `0 ≤ L (v - u₀)`. No monotonicity is assumed. -/
theorem weak_vi_on_testSet_of_eventually_eq {K D : Set X}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) {A : ℕ → X → StrongDual ℝ X}
    {B : X → StrongDual ℝ X} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {u : ℕ → X}
    (hu : ∀ n, u n ∈ K) {u₀ : X}
    (hweak : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀)))
    (hvi : ∀ n, ∀ v ∈ D, 0 ≤ (A n + ε n • B) v (v - u n)) :
    u₀ ∈ K ∧ ∀ v ∈ D, ∀ L : StrongDual ℝ X, (∀ᶠ n in atTop, A n v = L) →
      0 ≤ L (v - u₀) := by
  sorry

end AnalysisBase.Monotone
