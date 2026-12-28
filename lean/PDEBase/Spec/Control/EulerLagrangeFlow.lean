/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: calibrated curves

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7 (`chapter-weakkam.tex`): the
identity `char` satisfied by backward characteristics (lines 219–223), which Remark 7.47 calls
calibration (line 2071). The module is the one the Chapter 7 proposal
(`docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1) names for the Euler–Lagrange flow; the flow
itself is not defined yet.

## Main definitions

* `PDEBase.Control.IsCalibratedOn`: an absolutely continuous curve `γ` is calibrated by `u` for
  `L + c` on an interval of times `I`.
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.Control

/-- **Calibrated curves** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, the identity `char` at lines 219–223, and Remark 7.47, line 2071): the curve
`γ : ℝ → ℝⁿ` is calibrated by `u : ℝⁿ → ℝ` for the Lagrangian `L + c` on the interval of times `I`
if, for all `a ≤ b` in `I`, the segment `[a, b]` lies in `I`, `γ` is absolutely continuous on
`[a, b]`, the action integrand `s ↦ L(γ(s), γ'(s))` is interval integrable on `[a, b]`, and
`u(γ(b)) - u(γ(a)) = ∫ₐᵇ (L(γ(s), γ'(s)) + c) ds`.
The velocity is `derivWithin γ I`, so that one-sided derivatives are used at an endpoint of an
interval `I`. Absolute continuity makes it the derivative of `γ` almost everywhere on `[a, b]`, so
that a curve with jumps or a singular part cannot satisfy the identity through Lean's value `0`
for a derivative that does not exist; asking `[a, b] ⊆ I` makes the predicate false for a set of
times with a gap, where `derivWithin γ I` would not be the velocity. The integrability excludes
Lean's value `0` for a non-integrable integral. The book uses it with `c = H̄(0)`, for backward
characteristics (`I = (-∞, 0]`) and for curves on all of `ℝ`, which are `C¹`; curves on the
torus are given by their lifts. -/
def IsCalibratedOn {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    Set.Icc a b ⊆ I ∧ AbsolutelyContinuousOnInterval γ a b ∧
    IntervalIntegrable (fun s => L (γ s) (derivWithin γ I s)) MeasureTheory.volume a b ∧
      u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (derivWithin γ I s) + c)

end PDEBase.Control

end
