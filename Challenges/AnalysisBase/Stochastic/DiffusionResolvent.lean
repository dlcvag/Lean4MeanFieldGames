/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.DiffusionResolvent
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: the resolvent of an Itô diffusion (Øksendal, 8.1)

Target statements for the resolvent operator `R_α` of Øksendal, *Stochastic Differential Equations*,
Definition 8.1.2: Lemma 8.1.3 and Theorem 8.1.5. The processes `X y`, `y ∈ ℝⁿ`, are Itô diffusions
with the same coefficients, `X y` started at `y`, and `E^y` is the expectation for `X y`.

* `continuous_diffusionResolvent`: Lemma 8.1.3, `R_α g` is continuous, with `|R_α g| ≤ sup |g| / α`.
* `diffusionResolvent_mul_sub_diffusionOperator`: Theorem 8.1.5 a), `R_α (α - A) f = f`.
* `hasGeneratorAt_diffusionResolvent`: Theorem 8.1.5 b), `R_α g ∈ D_A` and `(α - A) R_α g = g`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The resolvent of a bounded continuous function** (Øksendal, Lemma 8.1.3): for `α > 0` and a
continuous function `g` with `|g| ≤ M`, the function `R_α g` is continuous and `|R_α g| ≤ M / α`. -/
theorem continuous_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α) :
    Continuous (diffusionResolvent X P α g) ∧ ∀ x, |diffusionResolvent X P α g x| ≤ M / α := by
  sorry

/-- **The resolvent is a left inverse of `α - A`** (Øksendal, Theorem 8.1.5 a)): for a `C²` function
`f` with compact support and `α > 0`, `R_α (α - A) f = f`, where `A f = L f` is the right side of
(7.3.3). -/
theorem diffusionResolvent_mul_sub_diffusionOperator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {α : ℝ} (hα : 0 < α) :
    diffusionResolvent X P α (fun y ↦ α * f y - diffusionOperator b σ f y) = f := by
  sorry

/-- **The resolvent is a right inverse of `α - A`** (Øksendal, Theorem 8.1.5 b)): for a bounded
continuous function `g` and `α > 0`, the function `R_α g` is in the domain of the generator `A`, and
`A R_α g = α R_α g - g`, that is `(α - A) R_α g = g`. -/
theorem hasGeneratorAt_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGeneratorAt (X x) P (diffusionResolvent X P α g) x
      (α * diffusionResolvent X P α g x - g x) := by
  sorry

end AnalysisBase.Stochastic
