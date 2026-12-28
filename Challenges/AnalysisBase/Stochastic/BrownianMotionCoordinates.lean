/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.TransitionDensity

/-!
# Challenge: the coordinates of Brownian motion (Øksendal (2.2.15))

Target statements for Øksendal, *Stochastic Differential Equations*, (2.2.15), which is his
Exercise 2.11: if `B` is an `n`-dimensional Brownian motion in the sense of Definition 2.2.1, a
process with the finite-dimensional laws (2.2.2), then its coordinates are independent real
Brownian motions. The library defines Brownian motion by that coordinate form
(`IsPreBrownianMotion`), so this is the converse of the theorem that the coordinate form has the
laws (2.2.2) (challenge `BrownianMotionTransition`), and the two together say that the library's
definition and the book's agree.

The laws (2.2.2) are written as in that challenge, for times `0 = t₀ < t₁ < ⋯ < t_k`. The book's
case `t₁ = 0`, with its convention `p(0, x, y) dy = δ_x(y)`, is the separate hypothesis that
`B 0 = x` almost surely. Each `B t` is measurable: the book's stochastic process is a family of
random variables.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The coordinates of Brownian motion** (Øksendal (2.2.15), Exercise 2.11): a process `B` in
`ℝⁿ` with measurable values, at `x` at time `0` almost surely, and with the finite-dimensional laws
(2.2.2) at all times `0 = t₀ < t₁ < ⋯ < t_k`, is a pre-Brownian motion started at `x` in the
coordinate form: the coordinates of `B - x` are independent real pre-Brownian motions. -/
theorem isPreBrownianMotion_of_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x)
    (hB : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
          ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
            (t j.succ - t j.castSucc : ℝ)
            ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j))) :
    IsPreBrownianMotion B x P := by
  sorry

/-- **The coordinates of Brownian motion, with continuous paths** (Øksendal (2.2.15), for the
continuous version the book takes from page 15 on): a process `B` as in
`isPreBrownianMotion_of_measure_forall_mem_eq_lintegral` whose paths are continuous almost surely
is a Brownian motion started at `x`: its coordinates, less those of `x`, are independent real
Brownian motions. -/
theorem isBrownianMotion_of_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x)
    (hB : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
          ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
            (t j.succ - t j.castSucc : ℝ)
            ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    IsBrownianMotion B x P := by
  sorry

/-- **The library's Brownian motion is the book's** (Øksendal, Definition 2.2.1, (2.2.2) and
(2.2.15)): a process `B` in `ℝⁿ` with measurable values is a pre-Brownian motion started at `x` in
the coordinate form if and only if `B 0 = x` almost surely and `B` has the finite-dimensional laws
(2.2.2) at all times `0 = t₀ < t₁ < ⋯ < t_k`. -/
theorem isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) :
    IsPreBrownianMotion B x P ↔ (∀ᵐ ω ∂P, B 0 ω = x) ∧
      ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
        ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
          P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
            ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
              (t j.succ - t j.castSucc : ℝ)
              ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)) := by
  sorry

end AnalysisBase.Stochastic
