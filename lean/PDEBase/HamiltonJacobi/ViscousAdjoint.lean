/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.ViscousAdjoint
import PDEBase.HamiltonJacobi.ViscousAdjointMass

/-!
# The viscous cell problem and the nonlinear adjoint method: solutions of the targets

Solutions of the targets of `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint` (Tran, Chapter 7,
"Nonlinear PDE methods in weak KAM theory"). Proved so far:

* `integral_backwardAdjointKernel_eq_one` (Lemma 7.28), from
  `PDEBase.HamiltonJacobi.ViscousAdjointMass`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains PDEBase.Control

/-- **Lemma 7.28** (Tran, `chapter-weakkam.tex`, lines 1350–1355): let `L` be a periodic Tonelli
Lagrangian, `ε > 0`, `w` a solution of `ε w_t + H(x, Dw) = ε⁴ Δw` with some initial datum `g`,
and `σ` a backward adjoint kernel of `eq:sig` with terminal value `δ_{x₀}`. Then
`∫ σ(x, t) dx = 1` over the torus for every `t ∈ (0, 1)`. -/
theorem integral_backwardAdjointKernel_eq_one {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw : IsRegularizedCauchySolution (hamOfTonelli L) ε g w) {x₀ : EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hσ : IsBackwardAdjointKernel (hamOfTonelli L) ε w x₀ σ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∫ x in euclideanCell n, σ (x, t) = 1 :=
  integral_backwardAdjointKernel_eq_one_aux hε hσ

end PDEBase.HamiltonJacobi

end
