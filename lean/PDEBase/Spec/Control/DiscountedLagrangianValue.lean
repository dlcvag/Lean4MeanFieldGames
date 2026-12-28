/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Path

/-!
# Specification: the discounted Lagrangian value function

Definitions only. This file is part of the trusted specification layer. The definitions were moved
here unchanged from `PDEBase.Control.DiscountedLagrangianValue` on 15 December 2026
(`docs/SPEC_CHANGES.md`), so that the results on the infinite-horizon discounted Lagrangian problem
of Theorem 2.18 and Remark 2.19 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter2-HJ.tex`, lines 647–685) can have challenges.

Paths are parameterized by their velocities, as in `PDEBase.Spec.Control.Path`: the path of the
velocity `ω` from `x` is `PDEBase.Control.path x 0 ω s = x + ∫ σ in 0..s, ω σ`.

## Main definitions

* `PDEBase.Control.DiscountedLagrangianAdmissible`: locally `L¹` velocities with integrable
  discounted Lagrangian cost on `(0, ∞)`.
* `PDEBase.Control.discountedLagrangianAction`: `∫ s in Set.Ioi 0, e^{-λ s} L(γ(s), -ω(s)) ds`.
* `PDEBase.Control.discountedLagrangianValue`: `inf_ω discountedLagrangianAction L lam x ω`.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace PDEBase.Control

/-- Admissible velocities for the infinite-horizon discounted Lagrangian problem: locally `L¹` on
every `[0, T]` with `T ≥ 0`, with discounted Lagrangian `s ↦ e^{-λ s} L(path x 0 ω s, -ω s)`
integrable on `(0, ∞)`. Requiring integrability prevents non-integrable paths from collapsing to
Lean's `0` Bochner integral value. Under `0 < lam` and a lower bound on `L`, the constant zero
velocity has finite cost; when the discounted integrand is also measurable, as it is for continuous
`L`, every excluded velocity has infinite cost, so this infimum agrees with the extended-real
infimum in `(−∞, +∞]`. Without measurability it is the infimum over these velocities only
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 662–665). -/
def DiscountedLagrangianAdmissible {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ T, 0 ≤ T → IntervalIntegrable ω MeasureTheory.volume 0 T) ∧
    MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) (Set.Ioi 0)

/-- The discounted Lagrangian action
`∫ s in (0, ∞), e^{-λ s} L(path x 0 ω s, -ω s)` for velocity `ω` starting at `x`
(Tran, `chapter2-HJ.tex`, lines 662–665). -/
def discountedLagrangianAction {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Set.Ioi 0, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)

/-- The infinite-horizon discounted Lagrangian value function
`u(x) = inf { ∫₀^∞ e^{-λ s} L(γ(s), -γ'(s)) ds }` over admissible velocities from `γ(0) = x`
(Tran, Theorem 2.18, `chapter2-HJ.tex`, lines 662–665). -/
def discountedLagrangianValue {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
    r = discountedLagrangianAction L lam x ω}

end PDEBase.Control
