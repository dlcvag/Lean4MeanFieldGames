/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: viscosity solutions of terminal value problems

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 3.1 (`chapter3-HJ.tex`, lines
118–133). The definitions were
moved here unchanged from `PDEBase.HamiltonJacobi.TerminalViscosity` on 10 December 2026
(`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution`: Definition 3.1 (a).
* `PDEBase.HamiltonJacobi.IsTerminalViscositySupersolution`: Definition 3.1 (b).
* `PDEBase.HamiltonJacobi.IsTerminalViscositySolution`: Definition 3.1 (c).
-/

set_option autoImplicit false

open scoped ContDiff

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Terminal-value viscosity subsolution** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Definition 3.1 (a), `chapter3-HJ.tex`, lines 118–125; Remark 3.2,
lines 137–139).

A function `u : ℝ × ℝ^d → ℝ` is a terminal-value viscosity subsolution of
`u_t + H(t, x, D_x u) = 0` on `I × ℝ^d` if at every local maximum `(t₀, x₀) ∈ I × ℝ^d` of `u - φ`
against a globally `C¹` test function `φ`, one has `0 ≤ ∂_t φ(t₀, x₀) + H(t₀, x₀, D_x φ(t₀, x₀))`.
The inequality is the reverse of that for initial value problems (`IsViscositySubsolution`).
Continuity (`BUC`) and the terminal condition `u(T, ·) ≤ g` are kept as separate hypotheses,
matching `PDEBase.Spec.HamiltonJacobi.Viscosity`. Uses the corrected reading of misprint row 8
(`TRAN-DEF-TEST-GRADIENT`), where `H` is evaluated at the test function's gradient. -/
def IsTerminalViscositySubsolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMax (fun p => u p - φ p) (t₀, x₀) →
        0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))

/-- **Terminal-value viscosity supersolution** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Definition 3.1 (b), `chapter3-HJ.tex`, lines 126–130; Remark 3.2,
lines 137–139).

At every local minimum `(t₀, x₀) ∈ I × ℝ^d` of `u - φ` against a globally `C¹` test function `φ`,
one has `∂_t φ(t₀, x₀) + H(t₀, x₀, D_x φ(t₀, x₀)) ≤ 0`. Uses the corrected reading of misprint
row 8 (`TRAN-DEF-TEST-GRADIENT`). -/
def IsTerminalViscositySupersolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
    ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      IsLocalMin (fun p => u p - φ p) (t₀, x₀) →
        fderiv ℝ φ (t₀, x₀) (1, 0) +
          H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0

/-- **Terminal-value viscosity solution** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Definition 3.1 (c), `chapter3-HJ.tex`, lines 131–133): a function that is
both a terminal-value viscosity subsolution and a terminal-value viscosity supersolution on
`I × ℝ^d`. -/
def IsTerminalViscositySolution
    {d : ℕ} (I : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsTerminalViscositySubsolution I H u ∧ IsTerminalViscositySupersolution I H u

end PDEBase.HamiltonJacobi

end
