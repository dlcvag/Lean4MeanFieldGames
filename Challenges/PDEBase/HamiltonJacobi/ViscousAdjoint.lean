/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.ViscousAdjoint

/-!
# Challenge: the viscous cell problem and the nonlinear adjoint method

Targets for Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, the
section "Nonlinear PDE methods in weak KAM theory" (`chapter-weakkam.tex`, lines 902–1440):
Theorem 7.22, Lemmas 7.24, 7.25, 7.26 and 7.28, and three existence statements that the book
asserts without a number and that keep the other statements from being vacuous: the stationary
adjoint density of `eq: adjoint 0 ep` (lines 1044–1048), the solutions of `eq:C1` and `eq:C2`
(Remark 7.27, lines 1329–1333) and the backward adjoint kernel of `eq:sig` (lines 1348–1350).
The statements are open targets, with `sorry` for their proofs.

The Lagrangian `L` is a periodic Tonelli Lagrangian (`IsPeriodicTonelli L θ`: `C²`,
`ℤⁿ`-periodic in `x`, with `θ I ≤ D²ᵥᵥL ≤ θ⁻¹ I`), and `H = hamOfTonelli L` is its Hamiltonian.
The book assumes `eq: H weak KAM` of `H` and derives these properties of `L`; the library assumes
them of `L`. The book's level `H̄(0)` is a number `c` at which the cell problem at `0` has a
continuous periodic solution (`IsCellConstant (hamOfTonelli L) 0 c`, or a given solution), which
forces `c = H̄(0)`; the normalization `H̄(0) = 0` of the book's subsection on large time averages
is the hypothesis that a solution at level `0` exists. Functions on `𝕋ⁿ` are `ℤⁿ`-periodic
functions on `ℝⁿ`, and integrals over `𝕋ⁿ` are integrals over the unit cell.

Theorem 7.22, Lemmas 7.24, 7.25 and 7.26 and the existence for `eq:C1` and `eq:C2` also assume
`PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L)`: `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` tends to
`+∞` as `|p| → ∞`, uniformly in `x`. This is Chapter 1's hypothesis `Lec7-coercivity of H`
(`chapter1-HJ.tex`, line 1290), the predicate of Theorem 1.25, which the book's Bernstein steps use
(lines 993–996 and 1255–1258) and Chapter 7's standing assumptions do not imply; it is added by the
owner's decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`,
`docs/SPEC_CHANGES.md`). `D_xH` in it is the Fréchet derivative of `(x, p) ↦ H(x, p)`, which is the
true derivative here: `hamOfTonelli L` is differentiable for a periodic Tonelli `L`. It holds for
the mechanical Hamiltonian `½|p|² + V(x)` with `V` periodic and `C²`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains PDEBase.Control

/-- **Theorem 7.22** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 947–960): let `L` be a periodic Tonelli Lagrangian and `c₀ = H̄(0)`.
(i) For every `ε > 0` there is exactly one constant `c = H̄^ε(0)` for which the viscous cell
problem `H(x, Du) = εΔu + c` has a classical periodic solution;
(ii) such a solution is unique up to an additive constant;
(iii) `H̄^ε(0) → H̄(0)` as `ε → 0⁺`; and
(iv) along every sequence `ε_k → 0⁺`, a subsequence of `u^{ε_k} - min u^{ε_k}` converges
uniformly to a continuous periodic solution of the cell problem `H(x, Du) = H̄(0)`.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof bounds `Dv^λ` by the
Bernstein method (lines 993–996). -/
theorem viscousCell_properties {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {c₀ : ℝ} (hc₀ : IsCellConstant (hamOfTonelli L) 0 c₀) :
    (∀ ε : ℝ, 0 < ε → ∃! c : ℝ, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsViscousCellSolution (hamOfTonelli L) ε c u) ∧
    (∀ (ε c : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < ε →
      IsViscousCellSolution (hamOfTonelli L) ε c u₁ →
      IsViscousCellSolution (hamOfTonelli L) ε c u₂ → ∃ a : ℝ, ∀ x, u₁ x = u₂ x + a) ∧
    (∀ cε : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsViscousCellSolution (hamOfTonelli L) ε (cε ε) u) →
      Tendsto cε (𝓝[>] 0) (𝓝 c₀)) ∧
    (∀ (ε cε : ℕ → ℝ) (uε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ), (∀ k, 0 < ε k) →
      Tendsto ε atTop (𝓝 0) →
      (∀ k, IsViscousCellSolution (hamOfTonelli L) (ε k) (cε k) (uε k)) →
      ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), StrictMono φ ∧ Continuous u ∧
        IsPeriodic u ∧ IsCellSolution (hamOfTonelli L) 0 c₀ u ∧
        TendstoUniformly (fun j x => uε (φ j) x - ⨅ y, uε (φ j) y) u atTop) := by
  sorry

/-- **Existence and uniqueness of the stationary adjoint density** (Tran,
`chapter-weakkam.tex`, lines 1039–1048, asserted there without proof): let `L` be a periodic
Tonelli Lagrangian, `ε > 0`, and `u` a classical solution of the viscous cell problem
`H(x, Du) = εΔu + c`. Then `eq: adjoint 0 ep`, `-div(D_pH(x, Du) σ) - εΔσ = 0`, has exactly one
continuous, periodic, nonnegative weak solution `σ` of mass `1` on the torus. -/
theorem existsUnique_stationaryAdjointDensity {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ε c : ℝ} (hε : 0 < ε) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscousCellSolution (hamOfTonelli L) ε c u) :
    ∃! σ : EuclideanSpace ℝ (Fin n) → ℝ, IsStationaryAdjointDensity (hamOfTonelli L) ε u σ := by
  sorry

/-- **Lemma 7.24** (Tran, `chapter-weakkam.tex`, lines 1117–1123), an `L²` form of the Lipschitz
graph theorem: let `L` be a periodic Tonelli Lagrangian. There is `C` such that for every
`ε ∈ (0, 1)`, every classical solution `u` of the viscous cell problem `H(x, Du) = εΔu + c` and
its stationary adjoint density `σ`, `∫ |D²u|² σ dx ≤ C` over the torus, with `|D²u|²` the sum of
the squares of the second partial derivatives.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof bounds `H_xx` and
`H_xp` along `Du^ε` by the gradient bound of Theorem 7.22. -/
theorem integral_hessian_sq_mul_adjoint_le {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L)) :
    ∃ C : ℝ, ∀ (ε c : ℝ) (u σ : EuclideanSpace ℝ (Fin n) → ℝ), ε ∈ Ioo 0 1 →
      IsViscousCellSolution (hamOfTonelli L) ε c u →
      IsStationaryAdjointDensity (hamOfTonelli L) ε u σ →
      ∫ x in euclideanCell n, (∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2)
          * σ x ≤ C := by
  sorry

/-- **Existence and uniqueness for the regularized Cauchy problems** `eq:C1` and `eq:C2` (Tran,
`chapter-weakkam.tex`, lines 1186–1201 and Remark 7.27, lines 1329–1333, which assert them
without proof): let `L` be a periodic Tonelli Lagrangian, `ε > 0`, and `g` Lipschitz and
periodic. Then `ε w_t + H(x, Dw) = ε⁴ Δw` on `𝕋ⁿ × (0, 1]` with `w(·, 0) = g` has a classical
solution, unique on `ℝⁿ × [0, 1]`.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): the classical solution is
obtained, as in Chapter 1's Theorem 1.25, from a Bernstein gradient bound. -/
theorem existsUnique_regularizedCauchySolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : ∃ K : NNReal, LipschitzWith K g) (hg_per : IsPeriodic g) :
    ∃ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsRegularizedCauchySolution (hamOfTonelli L) ε g w ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        IsRegularizedCauchySolution (hamOfTonelli L) ε g w' →
        ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, w' (x, t) = w (x, t) := by
  sorry

/-- **Lemma 7.25** (Tran, label `lem:grad-bound`, `chapter-weakkam.tex`, lines 1216–1222): let
`L` be a periodic Tonelli Lagrangian, `u` a continuous periodic solution of the cell problem
`H(x, Du) = c` (so `c = H̄(0)`), and `ρ` a standard mollifier. There is `C` such that for every
`ε ∈ (0, 1)` the solution `w` of `eq:C1`, `ε w_t + H(x, Dw) = ε⁴ Δw` with
`w(·, 0) = ρ^{ε⁴} ⋆ u`, satisfies `ε |w_t| + |Dw| ≤ C` on `𝕋ⁿ × (0, 1]`.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof bounds `Dw` by the
Bernstein method (lines 1255–1258). -/
theorem regularizedCauchy_gradient_bound {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsStandardMollifier ρ) :
    ∃ C : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsRegularizedCauchySolution (hamOfTonelli L) ε (mollify ρ (ε ^ 4) u) w →
      ∀ x, ∀ t ∈ Ioc (0 : ℝ) 1,
        ε * |derivWithin (fun s => w (x, s)) (Ioc 0 1) t| +
          ‖gradient (fun y => w (y, t)) x‖ ≤ C := by
  sorry

/-- **Lemma 7.26** (Tran, label `lem:ep`, `chapter-weakkam.tex`, lines 1261–1268): let `L` be a
periodic Tonelli Lagrangian with `H̄(0) = 0`, `u` a continuous periodic solution of the cell
problem `H(x, Du) = 0`, and `ρ` a standard mollifier. There is `C` such that for every
`ε ∈ (0, 1)`, the solutions `w` of `eq:C1` (initial datum `ρ^{ε⁴} ⋆ u`) and `φ` of `eq:C2`
(initial datum `u`) satisfy `|w - u| + |φ - u| ≤ C ε` on `𝕋ⁿ × [0, 1]`.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof uses the uniform
Lipschitz bound of Lemma 7.25. -/
theorem regularizedCauchy_sub_le {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 0 u)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsStandardMollifier ρ) :
    ∃ C : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsRegularizedCauchySolution (hamOfTonelli L) ε (mollify ρ (ε ^ 4) u) w →
      IsRegularizedCauchySolution (hamOfTonelli L) ε u φ →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, |w (x, t) - u x| + |φ (x, t) - u x| ≤ C * ε := by
  sorry

/-- **Existence of the backward adjoint kernel** (Tran, `chapter-weakkam.tex`, lines 1339–1350,
asserted there without proof): let `L` be a periodic Tonelli Lagrangian, `ε > 0`, `g` a `C²`
periodic function, `w` the solution of `ε w_t + H(x, Dw) = ε⁴ Δw` with `w(·, 0) = g`, and
`x₀ ∈ ℝⁿ`. Then the backward adjoint equation `eq:sig`,
`-ε σ_t - div(D_pH(x, Dw) σ) = ε⁴ Δσ` with `σ(·, 1) = δ_{x₀}`, has a weak solution, positive on
`ℝⁿ × (0, 1)`. -/
theorem exists_backwardAdjointKernel {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_per : IsPeriodic g) {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw : IsRegularizedCauchySolution (hamOfTonelli L) ε g w) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsBackwardAdjointKernel (hamOfTonelli L) ε w x₀ σ ∧
      ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ (x, t) := by
  sorry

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
    ∀ t ∈ Ioo (0 : ℝ) 1, ∫ x in euclideanCell n, σ (x, t) = 1 := by
  sorry

end PDEBase.HamiltonJacobi

end
