/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Path

/-!
# Specification: the value function of the Cauchy problem

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 2.22 (`chapter2-HJ.tex`,
lines 750–754). The definitions were moved here unchanged from `PDEBase.Control.CauchyValue` on
10 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.CauchyAdmissible`: `L¹` velocities with integrable Lagrangian along the path.
* `PDEBase.Control.cauchyAction`: the action `∫₀ᵗ L(γ, γ') + u₀(γ(0))` of the path ending at `x`.
* `PDEBase.Control.cauchyValue`: Definition 2.22, the infimum of the action.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

/-- A velocity `ω : ℝ → ℝⁿ` is admissible for the Cauchy action on `[0, t]` ending at `x` if
`ω ∈ L¹([0, t])` and `r ↦ L (path x t ω r) (ω r)` is integrable on `[0, t]`. Requiring
integrability of the Lagrangian along the path excludes non-integrable paths (which have extended
action `+∞` and would otherwise evaluate to Lean's `0` junk value for Bochner integrals). -/
def CauchyAdmissible {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IntervalIntegrable ω MeasureTheory.volume 0 t ∧
    IntervalIntegrable (fun r => L (path x t ω r) (ω r)) MeasureTheory.volume 0 t

/-- The finite-horizon Cauchy action functional
`∫₀ᵗ L(γ(r), γ'(r)) dr + u₀(γ(0))` for the path `γ = path x t ω` ending at `γ(t) = x`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 750–754). -/
def cauchyAction {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ r in (0 : ℝ)..t, L (path x t ω r) (ω r)) + u₀ (path x t ω 0)

/-- **Definition 2.22** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 750–754, label `eq:u optimal control Cauchy`):
the finite-horizon Cauchy value function
`u(x, t) = inf { ∫₀ᵗ L(γ(r), γ'(r)) dr + u₀(γ(0)) : γ(t) = x, γ' ∈ L¹([0, t]) }`. -/
def cauchyValue {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
    CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}

end PDEBase.Control

end
