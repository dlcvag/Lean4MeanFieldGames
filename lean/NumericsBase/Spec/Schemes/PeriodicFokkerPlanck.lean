/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the periodic finite-difference Fokker–Planck scheme

Definitions only. This file is part of the trusted specification layer. On the periodic grid
`ZMod N` with mesh `h`, it defines the centred first difference and the three-point second
difference, the frozen linearized Hamilton–Jacobi–Bellman operator
`-ν Δₕ U - b Dᶜ U` and its formal adjoint, the Fokker–Planck operator `-Δₕ(ν m) + Dᶜ(b m)`, a
matrix of the latter, one midpoint (Crank–Nicolson) time step, the discrete moments, and the
two-dimensional Strang splitting made of three such steps.

## Main definitions

* `NumericsBase.Schemes.periodicCentralDiff`, `NumericsBase.Schemes.periodicLaplacian`.
* `NumericsBase.Schemes.periodicGridViscosity`: the stabilized viscosity `max ν (h |b| / 2)`.
* `NumericsBase.Schemes.periodicHJBOp`, `NumericsBase.Schemes.periodicFPOp`,
  `NumericsBase.Schemes.periodicFPMatrix`.
* `NumericsBase.Schemes.periodicGridNode`: the node `x_i = xMin + h i`. The node is a function
  of the representative `i.val` in `[0, N)`, so it is not periodic.
* `NumericsBase.Schemes.periodicMass`, `.periodicFirstMoment`, `.periodicSecondMoment`.
* `NumericsBase.Schemes.IsPeriodicFPMidpointStep`: one midpoint step.
* `NumericsBase.Schemes.periodicMass2D`, `NumericsBase.Schemes.IsPeriodicStrangStep2D`.
-/

set_option autoImplicit false

noncomputable section

namespace NumericsBase.Schemes

/-- Periodic central difference `(Dᶜ U)_i = (U_{i+1} - U_{i-1}) / (2 h)` on `ZMod N`. -/
def periodicCentralDiff {N : ℕ} (h : ℝ) (U : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (U (i + 1) - U (i - 1)) / (2 * h)

/-- Periodic three-point second difference `(Δₕ U)_i = (U_{i+1} - 2 U_i + U_{i-1}) / h²` on
`ZMod N`. -/
def periodicLaplacian {N : ℕ} (h : ℝ) (U : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (U (i + 1) - 2 * U i + U (i - 1)) / h ^ 2

/-- The stabilized viscosity `max ν (h |b| / 2)`, which satisfies the Péclet condition
`h |b| / 2 ≤ ν`. -/
def periodicGridViscosity (h ν b : ℝ) : ℝ :=
  max ν (h * |b| / 2)

/-- The frozen linearized Hamilton–Jacobi–Bellman operator
`(L_HJB U)_i = -ν_i (Δₕ U)_i - b_i (Dᶜ U)_i`. -/
def periodicHJBOp {N : ℕ} (h : ℝ) (ν b U : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -ν i * periodicLaplacian h U i - b i * periodicCentralDiff h U i

/-- The frozen Fokker–Planck operator `(L_FP m)_i = -Δₕ(ν m)_i + Dᶜ(b m)_i`. -/
def periodicFPOp {N : ℕ} (h : ℝ) (ν b m : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -periodicLaplacian h (fun j => ν j * m j) i + periodicCentralDiff h (fun j => b j * m j) i

/-- The matrix of `periodicFPOp h ν b`: column `j` carries the coefficients of `m j`. -/
def periodicFPMatrix {N : ℕ} (h : ℝ) (ν b : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  fun i j =>
    (if j = i then 2 * ν j / h ^ 2 else 0) +
      (if j = i + 1 then -ν j / h ^ 2 + b j / (2 * h) else 0) +
      (if j = i - 1 then -ν j / h ^ 2 - b j / (2 * h) else 0)

/-- The grid node `x_i = xMin + h * i.val`, with `i.val ∈ [0, N)`. -/
def periodicGridNode {N : ℕ} (xMin h : ℝ) (i : ZMod N) : ℝ :=
  xMin + h * (i.val : ℝ)

/-- The discrete mass `h ∑ᵢ mᵢ`. -/
def periodicMass {N : ℕ} [NeZero N] (h : ℝ) (m : ZMod N → ℝ) : ℝ :=
  h * ∑ i : ZMod N, m i

/-- The discrete first moment `h ∑ᵢ xᵢ mᵢ`. -/
def periodicFirstMoment {N : ℕ} [NeZero N] (xMin h : ℝ) (m : ZMod N → ℝ) : ℝ :=
  h * ∑ i : ZMod N, periodicGridNode xMin h i * m i

/-- The discrete second moment `h ∑ᵢ xᵢ² mᵢ`. -/
def periodicSecondMoment {N : ℕ} [NeZero N] (xMin h : ℝ) (m : ZMod N → ℝ) : ℝ :=
  h * ∑ i : ZMod N, periodicGridNode xMin h i ^ 2 * m i

/-- One midpoint (Crank–Nicolson) step of the Fokker–Planck scheme from `m0` to `m1` with
midpoint `mHalf = (m0 + m1) / 2`: `(m1 - m0) / Δt + L_FP mHalf = 0`. -/
def IsPeriodicFPMidpointStep {N : ℕ} (h Δt : ℝ) (ν b m0 mHalf m1 : ZMod N → ℝ) : Prop :=
  (∀ i : ZMod N, mHalf i = (m0 i + m1 i) / 2) ∧
    (∀ i : ZMod N, (m1 i - m0 i) / Δt + periodicFPOp h ν b mHalf i = 0)

/-- The discrete mass `h² ∑ᵢⱼ mᵢⱼ` on the grid `ZMod N × ZMod N`. -/
def periodicMass2D {N : ℕ} [NeZero N] (h : ℝ) (m : ZMod N → ZMod N → ℝ) : ℝ :=
  h ^ 2 * ∑ i : ZMod N, ∑ j : ZMod N, m i j

/-- One Strang-splitting step on `ZMod N × ZMod N`: a midpoint step of length `Δt / 2` in the first
coordinate on each column (coefficients `ν₁, b₁`, from `m0` to `m13` with midpoint `mHalf1`), a
midpoint step of length `Δt` in the second coordinate on each row (coefficients `ν₂, b₂`, from
`m13` to `m23` with midpoint `mHalf2`), and a second midpoint step of length `Δt / 2` in the first
coordinate on each column (coefficients `ν₁', b₁'`, from `m23` to `m1` with midpoint `mHalf3`). -/
def IsPeriodicStrangStep2D {N : ℕ} (h Δt : ℝ)
    (ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ) : Prop :=
  (∀ j : ZMod N, IsPeriodicFPMidpointStep h (Δt / 2) (fun i => ν₁ i j) (fun i => b₁ i j)
      (fun i => m0 i j) (fun i => mHalf1 i j) (fun i => m13 i j)) ∧
    (∀ i : ZMod N, IsPeriodicFPMidpointStep h Δt (ν₂ i) (b₂ i) (m13 i) (mHalf2 i) (m23 i)) ∧
    (∀ j : ZMod N, IsPeriodicFPMidpointStep h (Δt / 2) (fun i => ν₁' i j) (fun i => b₁' i j)
      (fun i => m23 i j) (fun i => mHalf3 i j) (fun i => m1 i j))

end NumericsBase.Schemes
