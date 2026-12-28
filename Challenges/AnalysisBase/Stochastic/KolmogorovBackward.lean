/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: Kolmogorov's backward equation (Øksendal, (8.1.1) and Theorem 8.1.1 a))

Target statements for the first part of Section 8.1 of Øksendal, *Stochastic Differential
Equations*. For an Itô diffusion `X` with generator `A` and a `C²` function `f` with compact
support, let `u(t, x) = E^x[f(X_t)]`.

* `hasDerivWithinAt_integral_comp_of_isItoDiffusion`: (8.1.1), `∂u/∂t = E^x[A f(X_t)]`.
* `kolmogorov_backward_of_isItoDiffusion`: Theorem 8.1.1 a), `u(t, ·) ∈ D_A` and `∂u/∂t = A u`, with
  `u(0, x) = f(x)`.

On `C²` functions with compact support `A f` is `L f`, the function `diffusionOperator b σ f`, by
Theorem 7.3.3. The time derivative is taken in `[0, ∞)`. So it is the usual derivative for `t > 0`,
and the derivative from the right at `t = 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The time derivative of `E^x[f(X_t)]`** (Øksendal, (8.1.1)): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function with compact
support. Then `t ↦ E[f(X_t)]` is differentiable on `[0, ∞)`, and its derivative at `t` is
`E[A f(X_t)]`, where `A f = L f` is the right side of (7.3.3). -/
theorem hasDerivWithinAt_integral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, f (X s.toNNReal ω) ∂P)
      (∫ ω, diffusionOperator b σ f (X t ω) ∂P) (Set.Ici 0) t := by
  sorry

/-- **Kolmogorov's backward equation** (Øksendal, Theorem 8.1.1 a)): let `X y` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `f` be a `C²` function with compact support,
and let `u(t, y) = E^y[f(X_t)]` (8.1.2). Then `u(0, x) = f(x)` (8.1.4). For every `t` and `x` the
function `u(t, ·)` is in `D_A(x)`, and `∂u/∂t = A u` at `(t, x)` (8.1.3), where `A` is the generator
of the diffusion, applied to `u(t, ·)`. Both sides are `E^x[A f(X_t)]`. -/
theorem kolmogorov_backward_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ t y, u t y = ∫ ω, f (X y t ω) ∂P) :
    (∀ x, u 0 x = f x) ∧ ∀ t x,
      HasDerivWithinAt (fun s : ℝ ↦ u s.toNNReal x)
          (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) (Set.Ici 0) t ∧
        HasGeneratorAt (X x) P (u t) x (∫ ω, diffusionOperator b σ f (X x t ω) ∂P) := by
  sorry

end AnalysisBase.Stochastic
