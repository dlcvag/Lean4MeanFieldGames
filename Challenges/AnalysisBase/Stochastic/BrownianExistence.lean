/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# Challenge: existence of Brownian motion

Target statements for `AnalysisBase.Stochastic.BrownianExistence`, from Øksendal, *Stochastic
Differential Equations*, Section 2.2, pp. 12–15: Kolmogorov's extension theorem (Theorem 2.1.5)
gives a process with the laws (2.2.2), and Kolmogorov's continuity theorem (Theorem 2.2.3), with
the fourth moment (2.2.14), gives it a continuous version, which is Brownian motion
(Definition 2.2.1).

* `AnalysisBase.Stochastic.exists_isBrownianReal`
* `AnalysisBase.Stochastic.exists_isBrownianMotion`
* `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **A real Brownian motion exists** (Øksendal, Section 2.2, pp. 12–15, with `n = 1` and started
at `0`): some probability space carries a real Brownian motion `B` in Mathlib's sense
(`IsBrownianReal`), each `B t` measurable, and every path `t ↦ B t ω` continuous. -/
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianReal B P := by
  sorry

/-- **An `n`-dimensional Brownian motion started at any `x` exists** (Øksendal, Section 2.2,
pp. 12–15): some probability space carries an `n`-dimensional Brownian motion `B` started at `x`
(`IsBrownianMotion`, Definition 2.2.1 in the coordinate form (2.2.15)), each `B t` measurable, and
every path `t ↦ B t ω` continuous. -/
theorem exists_isBrownianMotion (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianMotion B x P := by
  sorry

/-- **The hypotheses of the theorems on the Itô integral can be met** (Øksendal, Chapter 3): some
probability space carries a filtration `ℱ` and a real pre-Brownian motion `B` for `ℱ`
(`IsFilteredPreBrownianReal`), jointly measurable in `(t, ω)`, with every path continuous. -/
theorem exists_isFilteredPreBrownianReal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 mΩ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry B) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsFilteredPreBrownianReal B ℱ P := by
  sorry

end AnalysisBase.Stochastic
