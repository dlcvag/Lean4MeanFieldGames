/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: one-dimensional scalar conservation laws and Riemann's problem

Definitions only. This file is part of the trusted specification layer. It follows Evans 2010,
Sections 3.4.1–3.4.4, pp. 136–154.

## Main definitions

* `PDEBase.Hyperbolic.IsIntegralSolution`: integral solutions of `u_t + F(u)_x = 0` on
  `ℝ × (0, ∞)` with initial datum `g`.
* `PDEBase.Hyperbolic.SatisfiesEntropyCondition`: the one-sided jump entropy condition.
* `PDEBase.Hyperbolic.riemannInit`, `PDEBase.Hyperbolic.riemannShock`,
  `PDEBase.Hyperbolic.fluxDerivInv` and `PDEBase.Hyperbolic.riemannRarefaction`: the initial data
  of Riemann's problem, the shock and rarefaction formulas, and `(F')⁻¹`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Hyperbolic

/-- **Integral solution of a one-dimensional scalar conservation law**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.1, Definition and equations (2) and (4),
printed p. 136; also §3.4.3, equation (37)(i), printed p. 149; `TASK.md` refers to "identity (10)
of Section 3.4.1", which is equation (4) on p. 136 in the second edition, whereas (10)–(12) on
pp. 138–139 are the Rankine–Hugoniot jump identities).

A function `u : ℝ → ℝ → ℝ` is an integral solution of `u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with
initial datum `g : ℝ → ℝ` at `t = 0` if `u ∈ L^∞(ℝ × (0, ∞))` and for every `C¹` test function
`v : ℝ × ℝ → ℝ` on `ℝ × [0, ∞)` whose support in `ℝ × [0, ∞)` has compact closure, both the
space-time integrand `u v_t + F(u) v_x` on `ℝ × (0, ∞)` and the initial integrand
`x ↦ g(x) v(x, 0)` on `ℝ` are integrable and their integrals sum to zero.

Where the book requires smooth (`C^∞`) compactly supported test functions on `ℝ × [0, ∞)` and
leaves integrability of the pairings implicit from `u ∈ L^∞`, this definition tests against `C¹`
functions on `{p : ℝ × ℝ | 0 ≤ p.2}` with compact support in `ℝ × [0, ∞)` (since `{p | 0 ≤ p.2}`
is closed in `ℝ × ℝ`, closure in `ℝ × [0, ∞)` coincides with ambient `closure`) and asserts
explicit `IntegrableOn` and `Integrable` clauses so neither integral can evaluate to a junk zero.
For every `p` with `0 < p.2`, `{q | 0 ≤ q.2}` is a neighborhood of `p`, so both partial
derivatives of `v` exist classically everywhere on the domain of integration. -/
def IsIntegralSolution (F g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (fun p : ℝ × ℝ => u p.1 p.2) ⊤ (volume.restrict {p : ℝ × ℝ | 0 < p.2}) ∧
    ∀ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2} →
      IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0}) →
      IntegrableOn
        (fun p : ℝ × ℝ =>
          u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 +
            F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1)
        {p : ℝ × ℝ | 0 < p.2} ∧
      Integrable (fun x : ℝ => g x * v (x, 0)) ∧
      (∫ p in {p : ℝ × ℝ | 0 < p.2},
          (u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 +
            F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1)) +
        (∫ x : ℝ, g x * v (x, 0)) = 0

/-! ### Definitions for the entropy condition and Riemann's problem -/

/-- **One-sided jump entropy condition for a scalar conservation law**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.3, Definition and equation (36), printed
p. 148; see also §3.4.3, equation (37)(ii), printed p. 149).

A function `u : ℝ → ℝ → ℝ` satisfies the entropy condition if there exists a constant `C ≥ 0`
such that `u (x + z) t - u x t ≤ C / t * z` for all `x ∈ ℝ`, `t > 0`, and `z > 0`. Requiring
`0 ≤ C` explicitly is harmless (since `max C 0` always works) and immediately implies the weaker
entropy-solution bound `u (x + z) t - u x t ≤ C * (1 + 1 / t) * z` of equation (37)(ii) on p. 149
at every `x ∈ ℝ`, `t > 0`, `z > 0`. -/
def SatisfiesEntropyCondition (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x t z : ℝ, 0 < t → 0 < z → u (x + z) t - u x t ≤ C / t * z

/-- **Piecewise-constant initial data for Riemann's problem**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, equation (53), printed p. 153):
`g(x) = u_l` for `x < 0` and `g(x) = u_r` for `x ≥ 0` (the book leaves `x = 0` unspecified since
`{0}` has Lebesgue measure zero). -/
def riemannInit (u_l u_r x : ℝ) : ℝ :=
  if x < 0 then u_l else u_r

/-- **Shock wave formula for Riemann's problem (`u_l > u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, equations (54)–(55), printed
pp. 153–154): `u(x, t) = u_l` if `x / t < σ` and `u_r` otherwise, with Rankine–Hugoniot shock
speed `σ = (F u_l - F u_r) / (u_l - u_r)` (meaningful for `t > 0` and `u_l ≠ u_r`). -/
def riemannShock (F : ℝ → ℝ) (u_l u_r x t : ℝ) : ℝ :=
  if x / t < (F u_l - F u_r) / (u_l - u_r) then u_l else u_r

/-- **Inverse of the flux derivative, `G := (F')⁻¹`**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.2, equation (28), printed p. 144, and
§3.4.4, printed p. 153). When `F` is `C²` and uniformly convex, `deriv F` is strictly increasing
and onto `ℝ`, and `fluxDerivInv_spec` proves that `fluxDerivInv F` is its unique global `C¹`
two-sided inverse. -/
def fluxDerivInv (F : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (deriv F)

/-- **Rarefaction wave formula for Riemann's problem (`u_l < u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, equation (56), printed p. 154):
for `t > 0`, `u(x, t)` equals `u_l` when `x / t < F'(u_l)`, `G(x / t)` when
`F'(u_l) ≤ x / t < F'(u_r)`, and `u_r` when `x / t ≥ F'(u_r)`, where `G = fluxDerivInv F`. Because
`G(F'(u_l)) = u_l` and `G(F'(u_r)) = u_r`, this agrees everywhere on `t > 0` with the book's
formula (56) and is continuous across both bounding rays `x = F'(u_l) t` and `x = F'(u_r) t`. -/
def riemannRarefaction (F : ℝ → ℝ) (u_l u_r x t : ℝ) : ℝ :=
  if x / t < deriv F u_l then u_l
  else if x / t < deriv F u_r then fluxDerivInv F (x / t)
  else u_r

end PDEBase.Hyperbolic

end
