/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Specification: the viscous cell problem and the nonlinear adjoint method

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7, the section "Nonlinear PDE
methods in weak KAM theory" (`chapter-weakkam.tex`, lines 902–1440). Functions on the torus `𝕋ⁿ`
are `ℤⁿ`-periodic functions on `ℝⁿ`, integrals over `𝕋ⁿ` are integrals over the unit cell
`(0, 1]ⁿ`, and functions on `𝕋ⁿ × [0, 1]` are functions on `ℝⁿ × ℝ`, periodic in the space
variable. The Laplacian is written as the trace of the second derivative in the standard basis,
as in `PDEBase.Parabolic.IsViscousHJSolutionL`, and `D_pH(x, p)` is the gradient of `H x` at `p`.

## Main definitions

* `PDEBase.HamiltonJacobi.IsViscousCellSolution`: a classical `C²` periodic solution of the
  viscous cell problem `H(x, Du) = εΔu + c` (`eq: cell 0 ep`).
* `PDEBase.HamiltonJacobi.IsStationaryAdjointDensity`: a nonnegative periodic density of mass `1`
  solving the adjoint equation `eq: adjoint 0 ep` weakly.
* `PDEBase.HamiltonJacobi.IsStandardMollifier`, `PDEBase.HamiltonJacobi.mollify`: a standard
  mollifier `ρ` and the regularization `ρ^δ ⋆ u`.
* `PDEBase.HamiltonJacobi.IsRegularizedCauchySolution`: a classical periodic solution of
  `ε w_t + H(x, Dw) = ε⁴ Δw` on `𝕋ⁿ × (0, 1]` with given initial datum (`eq:C1`, `eq:C2`).
* `PDEBase.HamiltonJacobi.IsBackwardAdjointKernel`: a nonnegative solution of the backward
  adjoint equation `eq:sig` with terminal value `δ_{x₀}`, in space-time weak form.
-/

set_option autoImplicit false

open Set MeasureTheory

open scoped ContDiff

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-- **The viscous cell problem** `eq: cell 0 ep` (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, line 932): `u` is a `C²`, `ℤⁿ`-periodic function with
`H(x, Du(x)) = ε Δu(x) + c` at every `x`. Solutions are classical (the owner's decision 7 of
13 December 2026); the book's `u^ε ∈ C(𝕋ⁿ)` is smooth by its Theorem 7.22. The `C²` hypothesis
makes the gradient and the second derivative the true ones, not Lean's value `0`. For
`H(x, p) = ‖p‖²`, `u = 0` and `c = 0` satisfy it. -/
def IsViscousCellSolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ IsPeriodic u ∧
    ∀ x, H x (gradient u x) =
      ε * (∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) + c

/-- **The stationary adjoint density** of `eq: adjoint 0 ep` (Tran, `chapter-weakkam.tex`,
lines 1039–1048): `σ` is continuous, `ℤⁿ`-periodic, nonnegative, of mass `1` on the unit cell,
and solves `-div(D_pH(x, Du) σ) - ε Δσ = 0` weakly: for every `C²` periodic test function `φ`,
`∫ (D_pH(x, Du(x)) · Dφ(x) - ε Δφ(x)) σ(x) dx = 0` over the cell. The weak form needs no
derivative of `σ` or of `D_pH(x, Du)`. The book asserts that, for a solution `u` of the viscous
cell problem, exactly one such `σ` exists (`existsUnique_stationaryAdjointDensity`). -/
def IsStationaryAdjointDensity {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (u σ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous σ ∧ IsPeriodic σ ∧ (∀ x, 0 ≤ σ x) ∧
    ∫ x in euclideanCell n, σ x = 1 ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 φ → IsPeriodic φ →
      ∫ x in euclideanCell n,
        (inner ℝ (gradient (H x) (gradient u x)) (gradient φ x) -
          ε * (∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1))) * σ x = 0

/-- **A standard mollifier** (Tran, `chapter-weakkam.tex`, line 1176, with the meaning the book
gives the term in `appendix-HJ-notions.tex`, lines 146–149): `ρ : ℝⁿ → ℝ` is smooth,
nonnegative, its support (the closure of the set where it is not `0`) lies in the open unit
ball `B(0, 1)`, and its integral is `1`. -/
def IsStandardMollifier {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ tsupport ρ ⊆ Metric.ball 0 1 ∧ ∫ x, ρ x = 1

/-- **The regularization** `u^δ = ρ^δ ⋆ u` (Tran, `chapter-weakkam.tex`, lines 1176–1178), with
`ρ^δ(y) = δ⁻ⁿ ρ(δ⁻¹ y)`: `u^δ(x) = ∫ δ⁻ⁿ ρ(δ⁻¹ y) u(x - y) dy`. It is meant for `δ > 0` and `ρ` a
standard mollifier. -/
def mollify {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, δ⁻¹ ^ n * ρ (δ⁻¹ • y) * u (x - y)

/-- **The regularized Cauchy problem** `eq:C1` and `eq:C2` (Tran, `chapter-weakkam.tex`,
lines 1186–1201): `w` is a classical solution of `ε w_t + H(x, Dw) = ε⁴ Δw` on `ℝⁿ × (0, 1]`,
periodic in `x`, with `w(·, 0) = g`. Dividing by `ε`, the equation is
`w_t - ε³ Δw + ε⁻¹ H(x, Dw) = 0`, the library's class `IsViscousHJSolutionL` with viscosity `ε³`,
no discount and Hamiltonian `ε⁻¹ H`: `C²` in `x` and `C¹` in `t` for `0 < t ≤ 1`, continuous up
to `t = 0`, bounded with bounded gradient. Only `ℝⁿ × [0, 1]` matters: values of `w` at other
times are not constrained. -/
def IsRegularizedCauchySolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  PDEBase.Parabolic.IsViscousHJSolutionL (ε ^ 3) 0 (fun x p => ε⁻¹ * H x p) 1 w ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsPeriodic (fun x => w (x, t))) ∧ ∀ x, w (x, 0) = g x

/-- **The backward adjoint kernel** of `eq:sig` (Tran, `chapter-weakkam.tex`, lines 1339–1350):
`σ` solves `-ε σ_t - div(D_pH(x, Dw) σ) = ε⁴ Δσ` on `𝕋ⁿ × (0, 1)` with `σ(·, 1) = δ_{x₀}`, in
space-time weak form, which holds the terminal value too. `σ` is continuous on
`ℝⁿ × [0, 1)`, periodic in `x`, nonnegative, integrable on the cell times `(0, 1)`, and for every
`C²` function `φ(x, t)`, periodic in `x`,
`∫₀¹ ∫ σ (ε φ_t + D_pH(x, Dw) · Dφ - ε⁴ Δφ) dx dt = ε φ(x₀, 1) - ε ∫ σ(x, 0) φ(x, 0) dx`.
`σ` need not be defined at `t = 1`; the integrability keeps the left side from being Lean's
value `0` for a non-integrable integrand. Mass `1` at each time (Lemma 7.28) is a theorem, not
part of the definition, and existence is `exists_backwardAdjointKernel`. -/
def IsBackwardAdjointKernel {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ContinuousOn σ (univ ×ˢ Ico 0 1) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, IsPeriodic (fun x => σ (x, t))) ∧
    (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ σ (x, t)) ∧
    IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1) ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 φ →
      (∀ t, IsPeriodic (fun x => φ (x, t))) →
      ∫ t in (0 : ℝ)..1, ∫ x in euclideanCell n,
          σ (x, t) * (ε * deriv (fun s => φ (x, s)) t +
            inner ℝ (gradient (H x) (gradient (fun y => w (y, t)) x))
              (gradient (fun y => φ (y, t)) x) -
            ε ^ 4 * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => φ (y, t))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        = ε * φ (x₀, 1) - ε * ∫ x in euclideanCell n, σ (x, 0) * φ (x, 0)

end PDEBase.HamiltonJacobi

end
