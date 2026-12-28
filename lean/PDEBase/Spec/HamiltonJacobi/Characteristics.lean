/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Specification: Tonelli Hamiltonians and characteristics of the cell problem

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 6.3 (`chapter-convextorus.tex`):
the condition `eq: H Tonelli` (lines 629–635), the backward characteristics of Theorem 6.11
(lines 645–658), and the global characteristics of Appendix G (`appendix-2d-rate.tex`,
display `global-chara`, lines 46–52).

## Main definitions

* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian`
* `PDEBase.HamiltonJacobi.IsBackwardCharacteristic`
* `PDEBase.HamiltonJacobi.IsGlobalCharacteristic` -/

set_option autoImplicit false

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **The condition `eq: H Tonelli`** (Tran, `chapter-convextorus.tex`, lines 629–635): `H` is `C²`
on `ℝⁿ × ℝⁿ` and uniformly convex in `p` with constant `θ > 0`:
`θ |w|² ≤ D²ₚₚ H(y, p)(w, w) ≤ θ⁻¹ |w|²` for all `y, p, w`. The second derivative in `p` is the
Fréchet derivative of `p ↦ D_p H(y, p)`, which exists since `H` is `C²`. Periodicity in `y` is
kept outside (`IsPeriodicCoerciveHamiltonian`). -/
structure IsTonelliHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) : Prop where
  theta_pos : 0 < θ
  contDiff : ContDiff ℝ 2 (Function.uncurry H)
  hessian_lower : ∀ y p w : EuclideanSpace ℝ (Fin n),
    θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H y)) p w w
  hessian_upper : ∀ y p w : EuclideanSpace ℝ (Fin n),
    fderiv ℝ (fderiv ℝ (H y)) p w w ≤ θ⁻¹ * ‖w‖ ^ 2

/-- **Backward characteristic** (Tran, Theorem 6.11, `chapter-convextorus.tex`, lines 645–658,
display `char`): `ξ` is `C¹` on `(-∞, 0]`, `ξ 0 = x`, the Lagrangian
`L(ξ(t), ξ'(t)) = sup_q (q · ξ'(t) - H(ξ(t), q))` is finite at every `t < 0`, and for all
`t₂ < t₁ ≤ 0` the action of `L(ξ, ξ') + c` on `[t₂, t₁]`, with `L = lagrangianOfHamiltonian H`, is
integrable and equals `p · ξ(t₁) + v(ξ(t₁)) - p · ξ(t₂) - v(ξ(t₂))`. The book takes `c = H̄(p)`
and `v` a solution of the cell problem at `p`; both are arguments here. `ξ'` is `deriv ξ`, the true
derivative at every `t < 0`.

The finiteness clause makes the real-valued `lagrangianOfHamiltonian`, which sends an infinite
supremum to `0`, the true Lagrangian along the curve, so that no curve is accepted with a junk
action. Under the book's condition `eq: H Tonelli` the supremum is finite everywhere and the clause
holds automatically. -/
def IsBackwardCharacteristic {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 ξ (Iic 0) ∧ ξ 0 = x ∧
    (∀ t : ℝ, t < 0 → BddAbove (range fun q => ⟪q, deriv ξ t⟫ - H (ξ t) q)) ∧
    ∀ t₁ t₂ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      IntervalIntegrable (fun t => lagrangianOfHamiltonian H (ξ t) (deriv ξ t)) volume t₂ t₁ ∧
      ⟪p, ξ t₁⟫ + v (ξ t₁) - ⟪p, ξ t₂⟫ - v (ξ t₂) =
        ∫ t in t₂..t₁, (lagrangianOfHamiltonian H (ξ t) (deriv ξ t) + c)

/-- **Global characteristic** (Tran, Appendix G, `appendix-2d-rate.tex`, display `global-chara`,
lines 46–52, and Lemma G.2): `ξ : ℝ → ℝⁿ` is `C¹`; `v` is differentiable at every point `ξ t`, and
`t ↦ Dv(ξ(t))` is continuous (the book's "`v` is `C¹` along `ξ`"); `H(ξ(t), ·)` is differentiable at
`p + Dv(ξ(t))`; and `ξ'(t) = D_p H(ξ(t), p + Dv(ξ(t)))` for every `t`. `D_p H(y, q)` is
`gradient (H y) q`, and the differentiability of `H (ξ t)` makes it the true gradient, never
Mathlib's junk value `0`. -/
def IsGlobalCharacteristic {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 ξ ∧ Continuous (fun t => gradient v (ξ t)) ∧
    ∀ t : ℝ, DifferentiableAt ℝ v (ξ t) ∧
      DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t)) ∧
      deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t))

end PDEBase.HamiltonJacobi
