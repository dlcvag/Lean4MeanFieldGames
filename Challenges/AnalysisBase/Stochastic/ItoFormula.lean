/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoProcess

/-!
# Challenge: the one-dimensional Itô formula (Øksendal, Theorem 4.1.2)

Target statement for Øksendal, *Stochastic Differential Equations*, Theorem 4.1.2: if `X` is the
Itô process `dX_t = u dt + v dB_t` and `g(t, x)` is twice continuously differentiable on
`[0, ∞) × ℝ`, then `Y_t = g(t, X_t)` is again an Itô process, and by (4.1.7), (4.1.8), in the form
(4.1.9),
`dY_t = (∂ₜg(t, X_t) + ∂ₓg(t, X_t) u_t + ½ ∂ₓₓg(t, X_t) v_t²) dt + ∂ₓg(t, X_t) v_t dB_t`.

* `B` is a real Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`), jointly measurable in
  `(t, ω)`, with almost every path continuous: the book takes `B` to be a continuous version
  (its convention after Theorem 2.2.3).
* `X` is an Itô process (`IsItoProcess`), jointly measurable, adapted to `ℱ`, with almost every
  path continuous: the book tacitly takes `X` to be the continuous version of the right side of
  (4.1.3), its convention after Theorem 3.2.5.
* `g : ℝ → ℝ → ℝ` is `C²` on `[0, ∞) × ℝ`. Its partial derivatives are taken along lines that lie
  in that set, so that none takes a junk value there: `∂ₜg(t, x)` is the derivative of `r ↦ g r x`
  within `[0, ∞)` (one-sided at `t = 0`), and `∂ₓg(t, x)`, `∂ₓₓg(t, x)` are the first and second
  derivatives of `g t` at `x`.

* `AnalysisBase.Stochastic.isItoProcess_comp`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The one-dimensional Itô formula** (Øksendal, Theorem 4.1.2, in the form (4.1.9)): let `B` be a
real Brownian motion for `ℱ`, jointly measurable and with almost every path continuous, and let
`X` be the Itô process `dX_t = u dt + v dB_t`, jointly measurable, adapted to `ℱ` and with almost
every path continuous. If `g(t, x)` is twice continuously differentiable on `[0, ∞) × ℝ`, then
`Y_t = g(t, X_t)` is the Itô process
`dY_t = (∂ₜg(t, X_t) + ∂ₓg(t, X_t) u_t + ½ ∂ₓₓg(t, X_t) v_t²) dt + ∂ₓg(t, X_t) v_t dB_t`. -/
theorem isItoProcess_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsItoProcess X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    IsItoProcess (fun t ω ↦ g t (X t ω))
      (fun t ω ↦ derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t +
        deriv (g t) (X t ω) * u t ω + deriv (deriv (g t)) (X t ω) * v t ω ^ 2 / 2)
      (fun t ω ↦ deriv (g t) (X t ω) * v t ω) B ℱ P := by
  sorry

end AnalysisBase.Stochastic
