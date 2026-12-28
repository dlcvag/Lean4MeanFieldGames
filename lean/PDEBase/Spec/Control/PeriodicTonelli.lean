/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.Action

/-!
# Specification: the action of a periodic Tonelli Lagrangian

Definitions only, part of the trusted specification layer: the setting of Appendix D
(`appendix-minimizers.tex`) and Definition 7.1 (`chapter-weakkam.tex`, lines 102–109) of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications*. They were moved here unchanged from
`PDEBase.Control.PeriodicActionCompactness`, `PDEBase.Control.PeriodicActionMinimizers` and
`PDEBase.Control.MinimizerRegularity` (`docs/SPEC_CHANGES.md`, 11 December 2026). On 12 December
2026 `fixedEndpointValue` and `IsActionMinimizer` were made to require an integrable action, and
`IsActionMinimizer` to compare paths with the same endpoints on the torus and to require `T > 0`
(`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.IsPeriodicTonelli`: the standing assumption `eq: L Tonelli` of Appendix D.
* `PDEBase.Control.lagAction`: the action `∫₀ᵀ L(γ, γ') ds` of a velocity.
* `PDEBase.Control.EquiAbsolutelyContinuousOnInterval`: equi-absolute continuity of paths.
* `PDEBase.Control.fixedEndpointValue`: the fixed-endpoint value `V(x₀)` of Lemma D.2, with both
  endpoints fixed in `ℝⁿ`.
* `PDEBase.Control.IsActionMinimizer`: Definition 7.1, a minimizer among paths with the same
  endpoints on the torus.
* `PDEBase.Control.velOfMom`, `PDEBase.Control.hamOfTonelli`: the Legendre inversion of `D_v L`
  and the Hamiltonian of `L`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

noncomputable section

namespace PDEBase.Control

variable {n : ℕ}

/-- The standing assumption of Appendix D (display `eq: L Tonelli`, `appendix-minimizers.tex`,
lines 19 to 25). -/
structure IsPeriodicTonelli (L : Euc n → Euc n → ℝ) (θ : ℝ) : Prop where
  theta_pos : 0 < θ
  periodic : ∀ v, AnalysisBase.Domains.IsPeriodic (fun y => L y v)
  contDiff : ContDiff ℝ 2 (Function.uncurry L)
  hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w
  hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2

/-- The action `∫₀ᵀ L(γ, γ') ds` of the path `γ s = x + ∫₀ˢ ω` with velocity `ω ∈ L²(0, T)`.
(New definition.) -/
def lagAction (L : Euc n → Euc n → ℝ) (T : ℝ) (x : Euc n) (ω : ℝ → Euc n) : ℝ :=
  ∫ s in (0 : ℝ)..T, L (path x 0 ω s) (ω s)

/-- A family `γ k` of paths is equi-absolutely continuous on `[a, b]`: the `ε`-`δ` definition
`absolutelyContinuousOnInterval_iff` of Mathlib, with the same `δ` for all `k`. (New definition.) -/
def EquiAbsolutelyContinuousOnInterval (γ : ℕ → ℝ → Euc n) (a b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ E ∈ AbsolutelyContinuousOnInterval.disjWithin a b,
    ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ →
    ∑ i ∈ Finset.range E.1, dist (γ k (E.2 i).1) (γ k (E.2 i).2) < ε

/-- The fixed-endpoint value `V(x₀)` of Lemma D.2 (`appendix-minimizers.tex`, lines 59–66), in
the lift to `ℝⁿ`: the infimum of `lagAction L T x₀ ω` over velocities `ω ∈ L²(0, T)` whose path
`path x₀ 0 ω` ends at `x₁` **in `ℝⁿ`** (both endpoints are fixed in `ℝⁿ`, so this is the value
in one homotopy class; the book's torus value is the infimum of this over the lifts `x₁ + k`,
`k ∈ ℤⁿ`) and whose action integrand `s ↦ L (path x₀ 0 ω s) (ω s)` is interval integrable on
`[0, T]`, as in `CauchyAdmissible`. The integrability excludes paths of action `+∞`, which would
otherwise count with Lean's value `0` for a non-integrable integral. The book has `T > 0`, and every
theorem about `fixedEndpointValue` assumes it: for `T ≤ 0` the value has no meaning.
(New definition.) -/
def fixedEndpointValue (L : Euc n → Euc n → ℝ) (T : ℝ) (x₀ x₁ : Euc n) : ℝ :=
  ⨅ ω : {ω : ℝ → Euc n // Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T},
    lagAction L T x₀ ω.1

/-- **Definition 7.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 102–109), in the lift to `ℝⁿ`: for `T > 0`, a velocity `ω ∈ L²(0, T)`
whose action integrand is interval integrable on `[0, T]` is an action minimizer for `L` on
`[0, T]` starting at `x₀` if `lagAction L T x₀ ω ≤ lagAction L T x₀ ω'` for every velocity
`ω' ∈ L²(0, T)` with interval integrable action integrand whose path ends at the same point of the
torus, that is at `path x₀ 0 ω T + k` for some `k ∈ ℤⁿ`. The integrability, as in
`CauchyAdmissible`, excludes paths of action `+∞`, which would otherwise count with Lean's value
`0` for a non-integrable integral.

The book's curves are absolutely continuous on `[0, T]`. When `L` is `ℤⁿ`-periodic in `y`, a curve
on the torus starting at the class of `x₀` is the projection of a path starting at `x₀`, with the
same action, and two such paths end at the same point of the torus exactly when their endpoints
differ by a vector of `ℤⁿ`. Under `IsPeriodicTonelli L θ`, the quadratic lower bound
`θ / 4 * ‖v‖ ^ 2 - K ≤ L y v` puts the velocity of every absolutely continuous curve with
integrable action in `L²(0, T)`. So under `IsPeriodicTonelli L θ` this is Definition 7.1. -/
def IsActionMinimizer {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < T ∧ Admissible 2 T 0 ω ∧
    IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T ∧
    ∀ ω' : ℝ → EuclideanSpace ℝ (Fin n), Admissible 2 T 0 ω' →
      IntervalIntegrable (fun s => L (path x₀ 0 ω' s) (ω' s)) volume 0 T →
      (∃ k : Fin n → ℤ, path x₀ 0 ω' T = path x₀ 0 ω T + WithLp.toLp 2 (fun i => (k i : ℝ))) →
        lagAction L T x₀ ω ≤ lagAction L T x₀ ω'

/-- The inverse velocity map `(y, p) ↦ v` solving `DvL L y v = p`. Under `IsPeriodicTonelli L θ`,
this is the unique solution and is `C¹` (`contDiff_velOfMom`). -/
def velOfMom {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  open Classical in
  if h : ∃ v, DvL L y v = p then Classical.choose h else 0

/-- The Hamiltonian `H(y, p) = ⟪p, velOfMom L y p⟫ - L(y, velOfMom L y p)` associated to `L`. -/
def hamOfTonelli {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ p (velOfMom L y p) - L y (velOfMom L y p)

end PDEBase.Control

end
