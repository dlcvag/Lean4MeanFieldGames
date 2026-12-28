/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: Itô diffusions are Feller-continuous (Øksendal, Lemma 8.1.4)

Target statements for Lemma 8.1.4 of Øksendal, *Stochastic Differential Equations*. The processes
`X y`, `y ∈ ℝⁿ`, are Itô diffusions with the same coefficients, `X y` started at `y`, and `E^y` is
the expectation for `X y`.

* `lowerSemicontinuous_lintegral_comp_of_isItoDiffusion`: Lemma 8.1.4 a), for functions `g ≥ 0` with
  values in `[0, ∞]`. A function with the lower bound `-C` is covered by adding `C`.
* `continuous_integral_comp_apply_of_isItoDiffusion`: Lemma 8.1.4 b), Feller continuity.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Lower semicontinuity in the starting point** (Øksendal, Lemma 8.1.4 a)): if `g ≥ 0` is lower
semicontinuous, then so is `x ↦ E^x[g(X_t)]`. -/
theorem lowerSemicontinuous_lintegral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (t : ℝ≥0) :
    LowerSemicontinuous fun x ↦ ∫⁻ ω, g (X x t ω) ∂P := by
  sorry

/-- **Itô diffusions are Feller-continuous** (Øksendal, Lemma 8.1.4 b)): if `g` is bounded and
continuous, then so is `x ↦ E^x[g(X_t)]`. -/
theorem continuous_integral_comp_apply_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) (t : ℝ≥0) :
    Continuous fun x ↦ ∫ ω, g (X x t ω) ∂P := by
  sorry

end AnalysisBase.Stochastic
