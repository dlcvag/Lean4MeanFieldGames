/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.TransitionDensity

/-!
# Challenge: the finite-dimensional laws of Brownian motion (Øksendal (2.2.2))

Target statements for Øksendal, *Stochastic Differential Equations*, (2.2.1)–(2.2.2): the
transition density integrates to `1`, the value of an `n`-dimensional pre-Brownian motion started
at `x` at a time `t > 0` has the density `p(t, x, ·)`, and the joint law of its values at times
`0 < t₁ < ⋯ < t_k` is given by the product of transition densities.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The transition density is a probability density** (Øksendal, Section 2.2, before (2.2.2)):
`∫ p(t, x, y) dy = 1` for `t > 0`. -/
theorem lintegral_transitionDensity (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity n t x y) = 1 := by
  sorry

/-- **The law of Brownian motion at a fixed time** (Øksendal (2.2.2) with `k = 1`): for `t > 0`,
`B_t` has the density `y ↦ p(t, x, y)` with respect to Lebesgue measure. -/
theorem IsPreBrownianMotion.map_eval_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {t : ℝ≥0} (ht : 0 < t) :
    P.map (B t) = volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n t x y) := by
  sorry

/-- **The finite-dimensional laws of Brownian motion** (Øksendal (2.2.2)), for times
`0 = t₀ < t₁ < ⋯ < t_k`, written `t 0 < t 1 < ⋯ < t k`, and Borel sets `F₁, …, F_k`, written
`F 0, …, F (k - 1)`:
`P(B_{t₁} ∈ F₁, …, B_{t_k} ∈ F_k) = ∫_{F₁ × ⋯ × F_k} p(t₁, x, x₁) p(t₂ - t₁, x₁, x₂) ⋯
p(t_k - t_{k-1}, x_{k-1}, x_k) dx₁ ⋯ dx_k`. The point `x₀` of the first factor is the starting
point `x`, which `Fin.cons x y` puts in front of `y = (x₁, …, x_k)`. -/
theorem IsPreBrownianMotion.measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hB : IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    (ht : StrictMono t) (ht0 : t 0 = 0) {F : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hF : ∀ j, MeasurableSet (F j)) :
    P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
      ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
        (t j.succ - t j.castSucc : ℝ)
        ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)) := by
  sorry

end AnalysisBase.Stochastic
