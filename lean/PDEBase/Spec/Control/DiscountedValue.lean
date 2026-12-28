/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: trajectories of a controlled ODE and the discounted value function

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 2.1 (`chapter2-HJ.tex`,
lines 44–136). The definitions were moved here unchanged from `PDEBase.Control.DiscountedValue` on
10 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.IsControlledTrajectory`: integral solutions of the controlled ODE on `[0, ∞)`.
* `PDEBase.Control.discountedCost`: the discounted cost `J(x, v) = ∫₀^∞ e^{-λs} f(y(s), v(s)) ds`.
* `PDEBase.Control.discountedValue`: the value function `u(x) = inf J(x, v)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Control

/-- Predicate stating that `y : ℝ → ℝⁿ` is a trajectory of the controlled ODE
`y'(s) = b(y(s), v(s))` on `[0, ∞)` starting at `x`, in integral form
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 44–72). -/
def IsControlledTrajectory {n : ℕ} {V : Type*}
    (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn y (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → IntervalIntegrable (fun τ => b (y τ) (v τ)) MeasureTheory.volume 0 t) ∧
    (∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ))

/-- Infinite-horizon discounted cost functional
`J(x, v) = ∫₀^∞ e^{-λs} f(y(s), v(s)) ds`
(Tran, `chapter2-HJ.tex`, lines 108–113). -/
def discountedCost {n : ℕ} {V : Type*} (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → V → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (v : ℝ → V) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), Real.exp (-lam * s) * f (y s) (v s)

/-- Infinite-horizon discounted value function
`u(x) = inf_{(v, y)} J(x, v)` over measurable controls `v` and controlled trajectories `y` from `x`
(Tran, `chapter2-HJ.tex`, lines 130–136). -/
def discountedValue {n : ℕ} {V : Type*} [MeasurableSpace V]
    (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → V → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
    Measurable v ∧ IsControlledTrajectory b x v y ∧ r = discountedCost lam f y v}

end PDEBase.Control

end
