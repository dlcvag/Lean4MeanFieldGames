/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Mazur's lemma and weak lower semicontinuity

Weak convergence of `u` to `x` is written as convergence of `f (u n)` to `f x` for every
continuous linear functional `f`. These are Brezis, Exercise 3.4 and Corollary 3.9.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Mazur's lemma, tail form.** A weak limit is a strong limit of convex combinations of the
tails of the sequence. -/
theorem exists_tendsto_convexHull_tail_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ y : ℕ → E, (∀ n, y n ∈ convexHull ℝ (u '' Set.Ici n)) ∧ Tendsto y atTop (𝓝 x) := by
  sorry

/-- **Mazur's lemma, initial form.** A weak limit is a strong limit of convex combinations of the
first terms of the sequence. -/
theorem exists_tendsto_convexHull_initial_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ z : ℕ → E, (∀ n, z n ∈ convexHull ℝ (u '' Set.Iic n)) ∧ Tendsto z atTop (𝓝 x) := by
  sorry

/-- **Convex lower semicontinuous functions are weakly sequentially lower semicontinuous.** Here
`φ` takes values in `(-∞, +∞]`, and convexity means convexity of its real values on the set where
it's finite. -/
theorem le_liminf_of_weakly_tendsto_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hbot : ∀ y, φ y ≠ ⊥)
    (hconv : ConvexOn ℝ {y | φ y < ⊤} (fun y => (φ y).toReal)) (hlsc : LowerSemicontinuous φ)
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    φ x ≤ liminf (fun n => φ (u n)) atTop := by
  sorry

end AnalysisBase.FunctionalAnalysis
