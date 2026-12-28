/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: viscosity solutions of first-order Hamilton–Jacobi equations

Definitions only. This file is part of the trusted specification layer. It follows Evans 2010,
Section 10.1.1, (16)–(17), pp. 582–583, and Section 10.2, p. 586, for the equation
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`, with globally `C^1` test functions.

The extrema of `u - φ` are taken relative to `I × ℝ^d` (`IsLocalMaxOn`, `IsLocalMinOn` on
`I ×ˢ univ`), so the definitions depend only on the values of `u` on `I × ℝ^d` and not on how `u`
is extended outside it (owner's ruling, 3 December 2026; `docs/SPEC_CHANGES.md`). When `I` is open,
`I × ℝ^d` is a neighbourhood of each of its points and relative extrema are ambient local extrema,
so this is exactly Evans's definition. For a time set that is not open, such as a closed interval,
the definitions also test at the points of `I × ℝ^d` on its boundary in time, which goes beyond
Evans, who states the definition on open sets only.

## Main definitions

* `PDEBase.HamiltonJacobi.IsViscositySubsolution`
* `PDEBase.HamiltonJacobi.IsViscositySupersolution`
* `PDEBase.HamiltonJacobi.IsViscositySolution`
-/

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Convolution NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Viscosity subsolution** of the first-order Hamilton–Jacobi equation
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d` (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.1 (16), printed pp. 582–583, and §10.2, printed p. 586).

Following `docs/HAMILTON_JACOBI_PLAN.md`, space-time points have type
`ℝ × EuclideanSpace ℝ (Fin d)` ordered `(t, x)` (matching `AnalysisBase.Sobolev.Cylinder`), the
spatial gradient is represented as the continuous linear functional
`D_x φ(t₀, x₀) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ` (isometrically isomorphic to `ℝ^d` via Riesz
duality), the Hamiltonian `H` may depend on `(t, x, p)` (recovering Evans's autonomous
`H₀(Du, x)` via `fun _ x p => H₀ p x`), the time domain is passed as a set `I : Set ℝ`
(covering both `Set.Ioi 0 = (0, ∞)` in §10.1 and `Set.Ioo 0 T = (0, T)` in §10.2), test
functions are globally `C^1` (`ContDiff ℝ 1 φ`), and the maximum of `u - φ` at `(t₀, x₀)` is
local relative to `I × ℝ^d` (`IsLocalMaxOn … (I ×ˢ univ)`). For open `I` this is the ambient
local maximum of Evans (16); for `I` not open it is an extension beyond Evans. By
`isViscositySubsolution_iff_contDiffOn_infty`, when `I` is open and `u` and `H` are continuous,
this is equivalent to testing against smooth functions `φ ∈ C^∞(I × ℝ^d)` as in Evans §10.1.1
(16). Since `ContDiff ℝ 1 φ` implies differentiability of `φ` everywhere, `fderiv ℝ φ (t₀, x₀)` is
always a genuine Fréchet
derivative. -/
def IsViscositySubsolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ univ) (t₀, x₀) →
        fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0

/-- **Viscosity supersolution** of the first-order Hamilton–Jacobi equation
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d` (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.1 (17), printed pp. 582–583, and §10.2, printed p. 586).

The minimum of `u - φ` at `(t₀, x₀)` is local relative to `I × ℝ^d`
(`IsLocalMinOn … (I ×ˢ univ)`), as in `IsViscositySubsolution`. See `IsViscositySubsolution` for the
representation conventions and equivalence with smooth domain test functions
(`isViscositySupersolution_iff_contDiffOn_infty`). -/
def IsViscositySupersolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMinOn (fun p => u p - φ p) (I ×ˢ univ) (t₀, x₀) →
        0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))

/-- **Viscosity solution** of the first-order Hamilton–Jacobi equation
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d` (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.1, Definition, printed pp. 582–583, and §10.2, printed p. 586): a function that is both a
viscosity subsolution and a viscosity supersolution on `I × ℝ^d`. Initial conditions (`u(0, ·) = g`)
and global regularity hypotheses (`ContinuousOn`, boundedness, or uniform continuity) are kept as
separate hypotheses in theorems rather than bundled into the interior PDE predicate. -/
def IsViscositySolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySubsolution I H u ∧ IsViscositySupersolution I H u

end PDEBase.HamiltonJacobi

end
