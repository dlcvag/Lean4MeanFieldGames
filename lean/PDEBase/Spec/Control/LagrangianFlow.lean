/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.Action

/-!
# Specification: the Euler–Lagrange flow and the phase space of the torus

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7 (`chapter-weakkam.tex`): the
initial value problem `eq: EL initial value` for the Euler–Lagrange equations and the flow
`Φ_t(x, v) = (x(t), x'(t))` it defines (lines 314–324), and the phase space `𝕋ⁿ × ℝⁿ` on which
the book's flow-invariant measures live (Definition 7.8, lines 327–333). The proposal
`docs/proposals/TRAN-CH7-STATEMENTS.md` (sections 1.1 and 1.2) names these definitions; they are
in this new module, next to `PDEBase.Spec.Control.EulerLagrangeFlow`, which it leaves unchanged.

The flow is defined on `ℝⁿ × ℝⁿ`, through the lift of the torus. It is a plain function, not a
Mathlib `Flow`, which would bundle continuity and the group law: those are theorems
(`continuous_eulerLagrangeFlow`, `eulerLagrangeFlow_add`), and existence and uniqueness of the
Euler–Lagrange curves (`existsUnique_eulerLagrangeCurve`) say that the flow is not the identity
by default.

## Main definitions

* `PDEBase.Control.IsEulerLagrangeCurve`: a `C¹` curve on `ℝ` solving the Euler–Lagrange
  equation `d/dt D_vL(γ, γ') = D_xL(γ, γ')`.
* `PDEBase.Control.eulerLagrangeFlow`: the flow `Φ_t` on `ℝⁿ × ℝⁿ`.
* `PDEBase.Control.TorusPhase`, `PDEBase.Control.torusPhaseLift`,
  `PDEBase.Control.torusPhaseProj`: the book's `𝕋ⁿ × ℝⁿ` and its maps to and from `ℝⁿ × ℝⁿ`.
* `PDEBase.Control.torusLagrangian`: `L` read on `𝕋ⁿ × ℝⁿ`.
* `PDEBase.Control.torusEulerLagrangeFlow`: the flow on `𝕋ⁿ × ℝⁿ`.
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.Control

/-- **Euler–Lagrange curves** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, the equation of `eq: EL initial value`, lines 314–319): a curve
`γ : ℝ → ℝⁿ` is an Euler–Lagrange curve of `L` if it is `C¹` and, for every `t`, the momentum
`s ↦ D_vL(γ(s), γ'(s))` is differentiable at `t` with derivative `D_xL(γ(t), γ'(t))`. The book's
solutions are defined on all of `ℝ`, as here. -/
def IsEulerLagrangeCurve {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 γ ∧
    ∀ t : ℝ, HasDerivAt (fun s => DvL L (γ s) (deriv γ s)) (DxL L (γ t) (deriv γ t)) t

/-- **The Euler–Lagrange flow** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 314–324): `Φ_t(x, v) = (γ(t), γ'(t))`, where `γ` is an
Euler–Lagrange curve of `L` with `γ(0) = x` and `γ'(0) = v`. Where no such curve exists the value
is `(x, v)`; under the standing assumption `IsPeriodicTonelli L θ` a curve exists and is unique
for every `(x, v)` (the target `existsUnique_eulerLagrangeCurve`), so this case does not occur,
and the choice made below is that curve. -/
def eulerLagrangeFlow {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  open Classical in
  if h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 then
    (h.choose t, deriv h.choose t)
  else z

/-- **The phase space of the torus**, the book's `𝕋ⁿ × ℝⁿ` (Tran, `chapter-weakkam.tex`,
Definition 7.8, lines 327–333): positions on the unit torus, velocities in `ℝⁿ`. -/
abbrev TorusPhase (n : ℕ) : Type :=
  UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)

/-- The lift `(q, v) ↦ (x, v)` from `𝕋ⁿ × ℝⁿ` to `ℝⁿ × ℝⁿ`, where `x` is the representative of
`q` in the half-open unit cell (`AnalysisBase.Domains.torusSection`). It is measurable, not
continuous. -/
def torusPhaseLift (n : ℕ) (q : TorusPhase n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (AnalysisBase.Domains.torusSection n q.1, q.2)

/-- The projection `(x, v) ↦ ([x], v)` from `ℝⁿ × ℝⁿ` to `𝕋ⁿ × ℝⁿ`. -/
def torusPhaseProj (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TorusPhase n :=
  (AnalysisBase.Domains.torusQuotient n z.1, z.2)

/-- **The Lagrangian on `𝕋ⁿ × ℝⁿ`**: `L` evaluated at the lift of a point. When `L` is
`ℤⁿ`-periodic in `x` and continuous, this is the continuous function on `𝕋ⁿ × ℝⁿ` that the book
writes `L(x, v)`. -/
def torusLagrangian {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (q : TorusPhase n) : ℝ :=
  L (AnalysisBase.Domains.torusSection n q.1) q.2

/-- **The Euler–Lagrange flow on `𝕋ⁿ × ℝⁿ`** (Tran, `chapter-weakkam.tex`, lines 320–324):
lift, flow, project. When `L` is `ℤⁿ`-periodic in `x` the flow commutes with integer translations
(the target `eulerLagrangeFlow_periodic`), so this does not depend on the representative chosen
by the lift. -/
def torusEulerLagrangeFlow {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (q : TorusPhase n) : TorusPhase n :=
  torusPhaseProj n (eulerLagrangeFlow L t (torusPhaseLift n q))

end PDEBase.Control

end
