/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: classical solutions of the heat equation on an interval

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution`: a classical solution of
  `u_t - u_xx = f` on `[0, T] × [a, b]` in the class `C²₁`, bundled with its continuous
  partial derivatives.
-/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace PDEBase.Parabolic.EnergyUniqueness

/-- A classical solution of `u_t - u_xx = f` on the closed interval cylinder, in Evans's
class `C²₁` up to the boundary.

For `a < b` and `0 < T` this is Evans's class `C²₁` on the closed rectangle, with the equation
imposed for `0 < t < T` (Evans imposes it on `(0, T]`; the two agree when `f` is continuous on
the rectangle). For other parameters it is only the literal bundle of the conditions below:
`dx`, `dxx` and `dt` are derivative witnesses only on the slices where `has_dx`, `has_dxx` and
`has_dt` apply, and are not claimed to be derivatives of `value` elsewhere.

Time is the first coordinate. The solution and its partial derivatives `u_x`, `u_xx` and `u_t`
are continuous on the closed rectangle `[0, T] × [a, b]`; no second time derivative and no
mixed derivative is required. The derivative fields are linked to the solution by `HasDerivAt`
on the relative interiors of the coordinate slices, and continuity extends them to the closed
rectangle (when the rectangle is nonempty). No energy identity or integrability assertion is
assumed. -/
structure ClassicalSolution (a b T : ℝ) (f : ℝ → ℝ → ℝ) where
  /-- The solution, represented on real coordinates. -/
  value : ℝ → ℝ → ℝ
  /-- A witness for its first spatial derivative at interior points of the slices (see
  `has_dx`). -/
  dx : ℝ → ℝ → ℝ
  /-- A witness for its second spatial derivative at interior points of the slices (see
  `has_dxx`). -/
  dxx : ℝ → ℝ → ℝ
  /-- A witness for its time derivative for `0 < t < T` (see `has_dt`). -/
  dt : ℝ → ℝ → ℝ
  /-- The solution is jointly continuous on the closed rectangle. -/
  cont : ContinuousOn (Function.uncurry value) (Icc 0 T ×ˢ Icc a b)
  dx_cont : ContinuousOn (Function.uncurry dx) (Icc 0 T ×ˢ Icc a b)
  dxx_cont : ContinuousOn (Function.uncurry dxx) (Icc 0 T ×ˢ Icc a b)
  dt_cont : ContinuousOn (Function.uncurry dt) (Icc 0 T ×ˢ Icc a b)
  has_dx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b, HasDerivAt (value t) (dx t x) x
  has_dxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo a b, HasDerivAt (dx t) (dxx t x) x
  has_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc a b,
    HasDerivAt (fun s => value s x) (dt t x) t
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, dt t x - dxx t x = f t x

end PDEBase.Parabolic.EnergyUniqueness
