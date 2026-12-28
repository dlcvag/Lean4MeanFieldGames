/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Elliptic.Unimodal

/-!
# Challenge: harmonic functions with unimodal boundary data have no critical points

A real function is unimodal on a set homeomorphic to a circle if it is nonconstant and, along
some parametrization, increases and then decreases. If `f` is holomorphic on the unit disc and
`Re f` extends continuously to the closed disc with unimodal values on the circle, then `f'`
has no zero in the disc.
-/

open Complex Metric Set

namespace PDEBase.Elliptic

/-- **Nonvanishing derivative on the unit disc**: if `f` is holomorphic on `ball 0 1` and its
real part `u` extends continuously to `closedBall 0 1` as a unimodal function on `sphere 0 1`,
then `deriv f z₀ ≠ 0` for every `z₀ ∈ ball 0 1`. -/
theorem holomorphic_unimodal_deriv_ne_zero {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)
    (hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    deriv f z₀ ≠ 0 := by
  sorry

end PDEBase.Elliptic
