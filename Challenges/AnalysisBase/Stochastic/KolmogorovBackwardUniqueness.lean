/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: uniqueness for Kolmogorov's backward equation (Øksendal, Theorem 8.1.1 b))

Target statements for Theorem 8.1.1 b) of Øksendal, *Stochastic Differential Equations*: a bounded
function `w(t, x)` of class `C^{1,2}` with `∂w/∂t = A w` for `t > 0` and `w(0, x) = f(x)` is
`E^x[f(X_t)]`.

* `A` is the generator of Definition 7.3.1 (`HasGeneratorAt`), applied to the function `w(t, ·)`,
  which need not have compact support. So the first target extends Theorem 7.3.3 to bounded `C²`
  functions.
* The regularity of `w` is asked only where the proof uses it: `w` is continuous on
  `[0, ∞) × ℝⁿ`, `w(t, ·)` is `C²` for `t > 0`, and `∂w/∂t` exists and is continuous on
  `(0, ∞) × ℝⁿ`. Every function in `C^{1,2}(ℝ × ℝⁿ)` has these properties.

* `hasGeneratorAt_of_isItoDiffusion_of_bounded`: `A f = L f` for bounded `C²` functions.
* `eq_integral_comp_of_kolmogorov_backward`: Theorem 8.1.1 b).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The generator on bounded `C²` functions** (Øksendal, Theorem 7.3.3, for functions with no
compact support): let `X` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and
let `f` be a bounded `C²` function. Then `f ∈ D_A(x)` and `A f(x) = L f(x)`, the right side of
(7.3.3). -/
theorem hasGeneratorAt_of_isItoDiffusion_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfb : ∃ M, ∀ y, |f y| ≤ M) :
    HasGeneratorAt X P f x (diffusionOperator b σ f x) := by
  sorry

/-- **Uniqueness for Kolmogorov's backward equation** (Øksendal, Theorem 8.1.1 b)): let `X y` be
the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, with generator `A`. Let `w(t, y)`
be a bounded function on `[0, ∞) × ℝⁿ` that is continuous, with `w(t, ·)` in `C²` for `t > 0`, and
with `∂w/∂t` continuous on `(0, ∞) × ℝⁿ`. If `∂w/∂t = A w` for `t > 0` (8.1.3) and `w(0, y) = f(y)`
(8.1.4), then `w(t, x) = E^x[f(X_t)]`. -/
theorem eq_integral_comp_of_kolmogorov_backward {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn (Function.uncurry w) (Set.Ici 0 ×ˢ Set.univ))
    (hw₂ : ∀ t > 0, ContDiff ℝ 2 (w t))
    (hw₁ : ∀ t > 0, ∀ y, DifferentiableAt ℝ (fun s ↦ w s y) t)
    (hwt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ w s p.2) p.1)
      (Set.Ioi 0 ×ˢ Set.univ))
    (hwb : ∃ M, ∀ t ≥ 0, ∀ y, |w t y| ≤ M)
    (hwA : ∀ t > 0, ∀ y, HasGeneratorAt (X y) P (w t) y (deriv (fun s ↦ w s y) t))
    (hw0 : ∀ y, w 0 y = f y) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    w t x = ∫ ω, f (X x t ω) ∂P := by
  sorry

end AnalysisBase.Stochastic
