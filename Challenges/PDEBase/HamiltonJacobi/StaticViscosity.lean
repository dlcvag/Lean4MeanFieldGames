/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: consistency of static viscosity solutions

Targets from `PDEBase.HamiltonJacobi.StaticViscosity`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/



noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Consistency (classical subsolution → static viscosity subsolution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `F x (u x) (gradient u x) ≤ 0` for all `x ∈ Ω`, then `u`
is a static viscosity subsolution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySubsolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) ≤ 0) :
    IsStaticViscositySubsolution Ω F u := by
  sorry

/-- **Consistency (classical supersolution → static viscosity supersolution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `0 ≤ F x (u x) (gradient u x)` for all `x ∈ Ω`, then `u`
is a static viscosity supersolution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySupersolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, 0 ≤ F x (u x) (gradient u x)) :
    IsStaticViscositySupersolution Ω F u := by
  sorry

/-- **Consistency (classical solution → static viscosity solution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `F x (u x) (gradient u x) = 0` for all `x ∈ Ω`, then `u`
is a static viscosity solution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) = 0) :
    IsStaticViscositySolution Ω F u := by
  sorry

/-- **Consistency at points of differentiability (subsolution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity subsolution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `F x (u x) (gradient u x) ≤ 0`. -/
theorem staticViscositySubsolution_le_zero_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsub : IsStaticViscositySubsolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    F x (u x) (gradient u x) ≤ 0 := by
  sorry

/-- **Consistency at points of differentiability (supersolution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity supersolution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `0 ≤ F x (u x) (gradient u x)`. -/
theorem staticViscositySupersolution_nonneg_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsup : IsStaticViscositySupersolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    0 ≤ F x (u x) (gradient u x) := by
  sorry

/-- **Consistency at points of differentiability (solution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity solution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `F x (u x) (gradient u x) = 0`. -/
theorem staticViscositySolution_eq_zero_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsStaticViscositySolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    F x (u x) (gradient u x) = 0 := by
  sorry

end PDEBase.HamiltonJacobi

end
