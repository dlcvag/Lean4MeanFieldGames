/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: the sets `F_λ`, `F_0` and the evaluation cones `G_{z,λ}`, `G_0`

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Sections 6.1 and 6.2
(`chapter-convextorus.tex`, lines 105–123 and 314–323). The definitions were moved here from
`PDEBase.HamiltonJacobi.EvaluationCones` on 11 December 2026 (`docs/SPEC_CHANGES.md`), unchanged
except that the three closure proofs of `PeriodicContinuousBall` are written inline instead of
through private lemmas of that file.

## Main definitions

* `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`,
  `PDEBase.HamiltonJacobi.PeriodicContinuousBall`: continuous `ℤⁿ`-periodic functions on
  `ℝⁿ × closedBall 0 h` and their `ℝ`-submodule.
* `PDEBase.HamiltonJacobi.evalHamiltonian`: `H_φ(y, p) = sup_{|v| ≤ h} (p · v - φ(y, v))`.
* `PDEBase.HamiltonJacobi.evalSet`, `PDEBase.HamiltonJacobi.evalCone`: `F_λ` and `G_{z,λ}`.
* `PDEBase.HamiltonJacobi.evalSetZero`, `PDEBase.HamiltonJacobi.evalConeZero`: `F_0` and `G_0`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- A function `φ : ℝⁿ × ℝⁿ → ℝ` that is continuous on `ℝⁿ × closedBall 0 h` and `ℤⁿ`-periodic
in its first argument `y` for every `v ∈ closedBall 0 h`. -/
def IsPeriodicContinuousOnBall {n : ℕ} (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn φ (Set.univ ×ˢ Metric.closedBall 0 h) ∧
    ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h,
      AnalysisBase.Domains.IsPeriodic (fun y => φ (y, v))

/-- The `ℝ`-linear subspace of functions `ℝⁿ × ℝⁿ → ℝ` that are continuous on
`ℝⁿ × closedBall 0 h` and `ℤⁿ`-periodic in `y`. -/
def PeriodicContinuousBall (n : ℕ) (h : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {φ | IsPeriodicContinuousOnBall h φ}
  zero_mem' := ⟨continuousOn_const, fun _ _ _ _ => rfl⟩
  add_mem' := fun hφ hψ =>
    ⟨hφ.1.add hψ.1, fun v hv k x => congrArg₂ (· + ·) (hφ.2 v hv k x) (hψ.2 v hv k x)⟩
  smul_mem' := fun c _ hφ =>
    ⟨continuousOn_const.smul hφ.1, fun v hv k x => congrArg (c • ·) (hφ.2 v hv k x)⟩

/-- **Hamiltonian associated to `φ`** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, lines 105–109):
`H_φ(y, p) = sup_{|v| ≤ h} (p · v - φ(y, v))`. -/
def evalHamiltonian {n : ℕ} (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun v => inner ℝ p v - φ (y, v)) '' Metric.closedBall 0 h)

/-- **Subsolution set `F_λ`** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, lines 111–114):
pairs `(φ, u)` with `φ` continuous on `ℝⁿ × closedBall 0 h` and `ℤⁿ`-periodic in `y`, and `u`
continuous, `ℤⁿ`-periodic, and a static viscosity subsolution of `λ u + H_φ(y, Du) ≤ 0` on `ℝⁿ`. -/
def evalSet {n : ℕ} (h lam : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → ℝ)) :=
  {p | IsPeriodicContinuousOnBall h p.1 ∧ Continuous p.2 ∧
    AnalysisBase.Domains.IsPeriodic p.2 ∧
    IsStaticViscositySubsolution Set.univ
      (fun y r q => lam * r + evalHamiltonian h p.1 y q) p.2}

/-- **Evaluation cone `G_{z,λ}`** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, lines 120–123):
`G_{z,λ} = {φ - λ u(z) : (φ, u) ∈ F_λ}`. -/
def evalCone {n : ℕ} (h : ℝ) (z : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :=
  {f | ∃ φ u, (φ, u) ∈ evalSet h lam ∧ f = fun q => φ q - lam * u z}

/-- **Cell-problem subsolution set `F_0`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 316–319): `F_0 = evalSet h 0`. -/
def evalSetZero {n : ℕ} (h : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → ℝ)) :=
  evalSet h 0

/-- **Cell-problem evaluation cone `G_0`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 320–323):
`G_0 = {φ : ∃ u, (φ, u) ∈ F_0}`. -/
def evalConeZero {n : ℕ} (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :=
  {φ | ∃ u, (φ, u) ∈ evalSetZero h}

end PDEBase.HamiltonJacobi
