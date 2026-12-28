/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: weakly and weak-* convergent sequences

Weak convergence of `u` to `x` is written as convergence of `f (u n)` to `f x` for every
continuous linear functional `f`, and weak-* convergence of functionals `f` to `f₀` as
convergence of `f n x` to `f₀ x` for every `x`. These are Brezis, Propositions 3.5 and 3.13.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Weakly convergent sequences are bounded.** -/
theorem isBounded_range_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    Bornology.IsBounded (Set.range u) := by
  sorry

/-- **The norm is weakly sequentially lower semicontinuous:** a weak limit has norm at most the
lower limit of the norms. -/
theorem norm_le_liminf_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ‖x‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  sorry

/-- **Weak–strong pairing.** If `u n` converges weakly to `x` and the functionals `f n` converge
in norm to `f₀`, then `f n (u n)` converges to `f₀ x`. -/
theorem tendsto_apply_of_weakly_tendsto_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)))
    {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E} (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x)) := by
  sorry

/-- **Weak-* convergent sequences of functionals on a Banach space are bounded.** -/
theorem isBounded_range_of_weakStar_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    Bornology.IsBounded (Set.range f) := by
  sorry

/-- **The dual norm is weak-* sequentially lower semicontinuous** on the dual of a Banach
space. -/
theorem norm_le_liminf_of_weakStar_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    ‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop := by
  sorry

/-- **Weak-*–strong pairing.** On a Banach space, if `f n` converges weak-* to `f₀` and `u n`
converges in norm to `x`, then `f n (u n)` converges to `f₀ x`. -/
theorem tendsto_apply_of_weakStar_tendsto_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
