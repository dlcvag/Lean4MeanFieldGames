/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LagrangianFlow
import PDEBase.Spec.Control.MatherMeasures
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.ViscousAdjoint

/-!
# Challenge: Mather measures from the nonlinear adjoint method

Targets for Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, the
section "Nonlinear PDE methods in weak KAM theory" (`chapter-weakkam.tex`, lines 902–1440), that
join the viscous cell problem and its adjoints (`Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`)
to Mather measures (`Challenges.PDEBase.Control.MatherMeasures`): Theorem 7.23 (lines 1050–1072),
Theorem 7.29 (lines 1365–1390) and Theorem 7.30 (lines 1422–1431). The statements are open
targets, with `sorry` for their proofs.

The Lagrangian `L` is a periodic Tonelli Lagrangian (`IsPeriodicTonelli L θ`), and
`H = hamOfTonelli L` is its Hamiltonian; the book assumes `eq: H weak KAM` of `H`, the library
assumes the corresponding properties of `L`. Measures are probability measures on `𝕋ⁿ × ℝⁿ`
(`TorusPhase n`), and their convergence is narrow convergence, the topology of
`MeasureTheory.ProbabilityMeasure`. Functions on `𝕋ⁿ` are `ℤⁿ`-periodic functions on `ℝⁿ`, and
integrals over `𝕋ⁿ` are integrals over the unit cell. The book's constructions of the measures
`μ^ε`, `μ` and `ν` become hypotheses that characterize them, and the subsequence along which the
book lets `μ^ε` converge is a sequence that converges. The normalization `H̄(0) = 0` is the
hypothesis that the cell problem at level `0` has a continuous periodic solution.

Theorems 7.23, 7.29 and 7.30 also assume `PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L)`, Chapter
1's coercivity `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290) of `Φ(x, p) = ½ H(x, p)² +
D_xH(x, p) · p`, uniformly in `x`, added by the owner's decision of 15 December 2026 (finding
`TRAN-BERNSTEIN-PHI-COERCIVE`): their proofs use the gradient bounds of Theorem 7.22 and Lemma 7.25,
which the book obtains by the Bernstein method under it.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

open scoped BoundedContinuousFunction

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains PDEBase.Control

/-- **Theorem 7.23** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: PDE to have Mather measure 1`, `chapter-weakkam.tex`, lines 1068–1072, with the
construction of lines 1050–1066): let `L` be a periodic Tonelli Lagrangian and `ε_k → 0⁺`. For
each `k` let `u_k` be a classical solution of the viscous cell problem `H(x, Du) = ε_k Δu + c_k`,
`σ_k` its stationary adjoint density, and `μ_k` the probability measure on `𝕋ⁿ × ℝⁿ` with
`∫ ψ dμ_k = ∫ ψ(x, Du_k(x)) σ_k(x) dx` for bounded continuous `ψ`. If `μ_k → μ` narrowly and `ν`
is the probability measure with `∫ ψ(x, p) dμ = ∫ ψ(x, D_vL(x, v)) dν` for bounded continuous
`ψ`, then `ν` is a Mather measure.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof passes to the limit
in integrands unbounded in `p` using the support bound `spt μ^ε ⊆ 𝕋ⁿ × B̄(0, C)` from the gradient
bound of Theorem 7.22, and uses `H̄^ε(0) → H̄(0)`. -/
theorem isMatherMeasure_of_viscousAdjoint {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (cε : ℕ → ℝ) (uε σε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ k, IsViscousCellSolution (hamOfTonelli L) (ε k) (cε k) (uε k))
    (hσ : ∀ k, IsStationaryAdjointDensity (hamOfTonelli L) (ε k) (uε k) (σε k))
    (με : ℕ → ProbabilityMeasure (TorusPhase n))
    (hμε : ∀ k (ψ : TorusPhase n →ᵇ ℝ), ∫ q, ψ q ∂(με k : Measure (TorusPhase n)) =
      ∫ x in euclideanCell n, ψ (torusQuotient n x, gradient (uε k) x) * σε k x)
    (μ : ProbabilityMeasure (TorusPhase n)) (hlim : Tendsto με atTop (𝓝 μ))
    (ν : ProbabilityMeasure (TorusPhase n))
    (hν : ∀ ψ : TorusPhase n →ᵇ ℝ, ∫ q, ψ q ∂(μ : Measure (TorusPhase n)) =
      ∫ q, ψ (q.1, DvL L (torusSection n q.1) q.2) ∂(ν : Measure (TorusPhase n))) :
    IsMatherMeasure L ν := by
  sorry

/-- **Theorem 7.29** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: PDE to have Mather measure 2`, `chapter-weakkam.tex`, lines 1385–1390, with the
construction of lines 1365–1384): let `L` be a periodic Tonelli Lagrangian with `H̄(0) = 0`, `u`
a continuous periodic solution of the cell problem `H(x, Du) = 0`, `ρ` a standard mollifier,
`x₀ ∈ ℝⁿ` and `ε_j → 0⁺`. For each `j` let `w_j` solve `eq:C1`,
`ε_j w_t + H(x, Dw) = ε_j⁴ Δw` with `w(·, 0) = ρ^{ε_j⁴} ⋆ u`, let `σ_j` be a backward adjoint
kernel of `eq:sig` with terminal value `δ_{x₀}`, and `μ_j` the probability measure on
`𝕋ⁿ × ℝⁿ` with `∫ ψ dμ_j = ∫₀¹ ∫ ψ(x, Dw_j(x, t)) σ_j(x, t) dx dt` for bounded continuous `ψ`
(the book prints `Du^ε` here, a misprint for `Dw^ε(x, t)`). If `μ_j → μ` narrowly and `ν` is the
probability measure with `∫ ψ(x, p) dμ = ∫ ψ(x, D_vL(x, v)) dν` for bounded continuous `ψ`,
then `ν` is a Mather measure.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof uses the support
bound from Lemma 7.25 and the convergence `w^ε → u` of Lemma 7.26. -/
theorem isMatherMeasure_of_backwardAdjoint {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 0 u)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hε0 : Tendsto ε atTop (𝓝 0)) (wε σε : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hw : ∀ j, IsRegularizedCauchySolution (hamOfTonelli L) (ε j)
      (mollify ρ (ε j ^ 4) u) (wε j))
    (hσ : ∀ j, IsBackwardAdjointKernel (hamOfTonelli L) (ε j) (wε j) x₀ (σε j))
    (με : ℕ → ProbabilityMeasure (TorusPhase n))
    (hμε : ∀ j (ψ : TorusPhase n →ᵇ ℝ), ∫ q, ψ q ∂(με j : Measure (TorusPhase n)) =
      ∫ t in (0 : ℝ)..1, ∫ x in euclideanCell n,
        ψ (torusQuotient n x, gradient (fun y => wε j (y, t)) x) * σε j (x, t))
    (μ : ProbabilityMeasure (TorusPhase n)) (hlim : Tendsto με atTop (𝓝 μ))
    (ν : ProbabilityMeasure (TorusPhase n))
    (hν : ∀ ψ : TorusPhase n →ᵇ ℝ, ∫ q, ψ q ∂(μ : Measure (TorusPhase n)) =
      ∫ q, ψ (q.1, DvL L (torusSection n q.1) q.2) ∂(ν : Measure (TorusPhase n))) :
    IsMatherMeasure L ν := by
  sorry

/-- **Theorem 7.30, Mather measures and comparison** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `thm: CP with Mather measures`, `chapter-weakkam.tex`,
lines 1422–1431): let `L` be a periodic Tonelli Lagrangian with `H̄(0) = 0`, and `u`, `ū`
continuous periodic solutions of the cell problem `H(x, Du) = 0`. If `∫ ū dν ≤ ∫ u dν` for every
Mather measure `ν` (the functions read at the position `x` of `(x, v) ∈ 𝕋ⁿ × ℝⁿ`), then
`ū ≤ u`.
The hypothesis `hΦ`, that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` is coercive in `p` uniformly in
`x`, is Chapter 1's `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), added by the owner's
decision of 15 December 2026 (finding `TRAN-BERNSTEIN-PHI-COERCIVE`): its proof constructs the
solutions of `eq:C1` and uses Lemmas 7.25 and 7.26 and Theorem 7.29. -/
theorem le_of_integral_le_matherMeasures {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))
    {u ū : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 0 u)
    (hū_cont : Continuous ū) (hū_per : IsPeriodic ū)
    (hū : IsCellSolution (hamOfTonelli L) 0 0 ū)
    (hle : ∀ ν : ProbabilityMeasure (TorusPhase n), IsMatherMeasure L ν →
      ∫ q, ū (torusSection n q.1) ∂(ν : Measure (TorusPhase n)) ≤
        ∫ q, u (torusSection n q.1) ∂(ν : Measure (TorusPhase n))) :
    ∀ x, ū x ≤ u x := by
  sorry

end PDEBase.HamiltonJacobi

end
