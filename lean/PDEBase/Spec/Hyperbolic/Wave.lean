/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: formulas for the one-dimensional wave equation

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `PDEBase.Hyperbolic.waveDuhamel`: Duhamel's formula for `u_tt - u_xx = f` with zero initial
  data (Evans 2010, Section 2.4.2, (41) and Example (i), p. 81).
* `PDEBase.Hyperbolic.waveHalfLine`: the reflection formula on the half-line (Evans 2010,
  Section 2.4.1, (10), p. 69).
* `PDEBase.Hyperbolic.waveDx` and `PDEBase.Hyperbolic.waveDt`: the spatial and temporal partial
  derivatives of a function on `ℝ × ℝ` within a space-time domain.
-/

section Duhamel

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-- Duhamel's formula for the one-dimensional nonhomogeneous wave equation with zero initial data
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.2, formula (41) and Example (i),
p. 81):
`u(x, t) = ½ ∫₀ᵗ ∫_{x-(t-s)}^{x+(t-s)} f(y, s) dy ds`.

Evans states formula (41) and Theorem 4 in `n` dimensions; for `n = 1`, substituting d'Alembert's
formula (8) into (41) gives this iterated integral (Example (i), p. 81). -/
def waveDuhamel (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, ∫ y in (x - (t - s))..(x + (t - s)), f y s) / 2

end PDEBase.Hyperbolic

end

end Duhamel

section HalfLine

open Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-- The reflection formula for the one-dimensional wave equation on the half-line `[0, ∞)` with
homogeneous Dirichlet boundary condition at `x = 0` (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.1, "A reflection method", formula (10), p. 69).

Evans writes formula (10) for `x ≥ t ≥ 0` and `0 ≤ x ≤ t`, assuming `g 0 = h 0 = 0`. The two
branches take the same value on the characteristic `x = t` exactly when `g 0 = 0`; this
definition takes the first branch there and is defined for all real `x` and `t`. It is continuous
on `[0, ∞) × [0, ∞)` when moreover `g` is continuous and `h` locally integrable on `[0, ∞)`, but
`g 0 = 0` alone does not give continuity. -/
def waveHalfLine (g h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ x then
    (g (x + t) + g (x - t)) / 2 + (∫ y in (x - t)..(x + t), h y) / 2
  else
    (g (x + t) - g (t - x)) / 2 + (∫ y in (t - x)..(x + t), h y) / 2

end PDEBase.Hyperbolic

end

end HalfLine

section Energy

open Set MeasureTheory
open scoped Interval Topology

namespace PDEBase.Hyperbolic

/-- The spatial partial derivative within a space-time domain, evaluated on `(1,0)`.
The main theorems ensure differentiability and uniqueness of the derivative; values
outside that regularity regime are not used. -/
noncomputable def waveDx (u : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u s p (1, 0)

/-- The temporal partial derivative within a space-time domain, evaluated on `(0,1)`.
On the initial surface this is the one-sided derivative from nonnegative time.
The main theorems ensure differentiability and uniqueness of the derivative. -/
noncomputable def waveDt (u : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u s p (0, 1)

end PDEBase.Hyperbolic

end Energy
