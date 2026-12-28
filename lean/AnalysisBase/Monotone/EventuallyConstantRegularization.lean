/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VanishingRegularization

/-!
# Vanishing regularization with operators eventually constant at each test

`AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi` passes to the limit in weak
variational inequalities for `A + ε n • B` with one fixed operator `A`. In some approximation
schemes the operator itself changes with `n`: it is `A n + ε n • B`, and `A n` is not close to a
limit operator in any norm, but at each fixed test `v` the dual element `A n v` is eventually
constant, equal to some `L v`. This happens when `A n` is built from a regularized Hamiltonian
that agrees with the original one at every bounded test once the regularization is small
(Ferreira, Gomes and Üçer, proof of the weak power-growth theorem).

* `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq`: if `u n ∈ K`, `K` closed and
  convex, `u n` converges weakly to `u₀`, `ε n → 0`, each `u n` satisfies the weak variational
  inequality for `A n + ε n • B` against tests in `D`, and at a test `v ∈ D` the dual elements
  `A n v` are eventually equal to `L`, then `u₀ ∈ K` and `0 ≤ L (v - u₀)`.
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
  refine ⟨(weak_vi_on_testSet_of_regularized_weak_vi (D := (∅ : Set X)) (A := B) (B := B) hK
    hK_closed hε hu hweak (fun n v hv => absurd hv (Set.notMem_empty v))).1, ?_⟩
  intro v hv L hL
  have hL_lim : Tendsto (fun n => L (v - u n)) atTop (𝓝 (L (v - u₀))) := by
    have h1 : Tendsto (fun n => L v - L (u n)) atTop (𝓝 (L v - L u₀)) :=
      tendsto_const_nhds.sub (hweak L)
    simpa only [map_sub] using h1
  have hB_lim : Tendsto (fun n => B v (v - u n)) atTop (𝓝 (B v (v - u₀))) := by
    have h1 : Tendsto (fun n => B v v - B v (u n)) atTop (𝓝 (B v v - B v u₀)) :=
      tendsto_const_nhds.sub (hweak (B v))
    simpa only [map_sub] using h1
  have hεB_lim : Tendsto (fun n => ε n * B v (v - u n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε.mul hB_lim
  have hsum_lim : Tendsto (fun n => L (v - u n) + ε n * B v (v - u n)) atTop
      (𝓝 (L (v - u₀))) := by
    simpa only [add_zero] using hL_lim.add hεB_lim
  refine ge_of_tendsto hsum_lim ?_
  filter_upwards [hL] with n hn
  have h := hvi n v hv
  simpa only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, hn] using h

end AnalysisBase.Monotone
