/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: the Feynman–Kac formula (Øksendal, Theorem 8.2.1 a))

Target statement for Theorem 8.2.1 a) of Øksendal, *Stochastic Differential Equations*. For an Itô
diffusion `X` with generator `A`, a `C²` function `f` with compact support and a continuous function
`q` that is bounded below, let `v(t, x) = E^x[exp(-∫_0^t q(X_s) ds) f(X_t)]`.

* `feynman_kac_of_isItoDiffusion`: `v(t, ·) ∈ D_A` and `∂v/∂t = A v - q v`, with `v(0, x) = f(x)`.

On `C²` functions with compact support `A f` is `L f`, the function `diffusionOperator b σ f`, by
Theorem 7.3.3. The time derivative is taken in `[0, ∞)`. So it is the usual derivative for `t > 0`,
and the derivative from the right at `t = 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Feynman–Kac formula** (Øksendal, Theorem 8.2.1 a)): let `X y` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `f` be a `C²` function with compact support,
let `q` be a continuous function that is bounded below, and let
`v(t, y) = E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]` (8.2.1). Then `v(0, x) = f(x)` (8.2.3). For every `t`
and `x` the function `v(t, ·)` is in `D_A(x)`, and `∂v/∂t = A v - q v` at `(t, x)` (8.2.2), where
`A` is the generator of the diffusion, applied to `v(t, ·)`. Both sides are
`E^x[exp(-∫_0^t q(X_s) ds) (A f - q f)(X_t)]`. -/
theorem feynman_kac_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) {v : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ t y, v t y =
      ∫ ω, Real.exp (-∫ s, q (X y s ω) ∂(timeVolume 0 t)) * f (X y t ω) ∂P) :
    (∀ x, v 0 x = f x) ∧ ∀ t x, ∃ a : ℝ,
      a - q x * v t x = ∫ ω, Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 t)) *
          (diffusionOperator b σ f (X x t ω) - q (X x t ω) * f (X x t ω)) ∂P ∧
        HasGeneratorAt (X x) P (v t) x a ∧
        HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal x) (a - q x * v t x) (Set.Ici 0) t := by
  sorry

end AnalysisBase.Stochastic
