/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LagrangianFlow
import PDEBase.Spec.Control.MatherMeasures
import PDEBase.Spec.HamiltonJacobi.AubrySet

/-!
# Challenge: flow-invariant measures, Mather measures and closed measures

Targets for Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`), the sections on flow invariance, Mather measures, the Lipschitz graph
theorem and the relaxed problem: Theorem 7.9 (lines 337–343), Lemmas 7.12 and 7.13
(lines 427–461), Theorems 7.14–7.16 (lines 475–591), Lemma 7.17 (lines 665–668), Theorems 7.18
and 7.19 (lines 692–767), Lemma 7.20 in its corrected form (lines 773–780, finding
`TRAN-LEM-7-20-CONSTANT`), Theorem 7.21 (lines 792–797) and Theorem 7.45 (lines 1970–1976),
with the project lemma `isFlowInvariant_iff_integral` that connects Definition 7.8 as printed to
`IsFlowInvariant`. The statements are open targets, with `sorry` for their proofs. The flow they
use is the subject of `Challenges.PDEBase.Control.EulerLagrangeFlow`, whose targets (existence and
uniqueness of Euler–Lagrange curves, the group law, continuity) come first.

The Lagrangian `L` is a periodic Tonelli Lagrangian (`IsPeriodicTonelli L θ`), and
`H = hamOfTonelli L` is its Hamiltonian. The book assumes `eq: H weak KAM` of `H` and derives
these properties of `L`; the library assumes them of `L`. The book's level `H̄(0)` is a number
`c` at which the cell problem at `0` has a continuous periodic solution
(`IsCellConstant (hamOfTonelli L) 0 c`, or a given solution), which forces `c = H̄(0)`. Measures
are probability measures on `𝕋ⁿ × ℝⁿ` (`TorusPhase n`); functions on `𝕋ⁿ` are `ℤⁿ`-periodic
functions on `ℝⁿ`, the Mather and Aubry sets are given by their lifts, and infima are written with
`IsLeast`.
-/

set_option autoImplicit false

open scoped BoundedContinuousFunction

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

/-- **Definition 7.8 as printed** (project lemma for Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `def: flow invariant`, `chapter-weakkam.tex`, lines 327–333): for a
periodic Tonelli Lagrangian and a finite measure `μ` on `𝕋ⁿ × ℝⁿ`, `μ` is flow invariant in the
sense of `IsFlowInvariant` (every time-`t` map preserves `μ`) if and only if
`∫ ψ(Φ_t(x, v)) dμ = ∫ ψ dμ` for every bounded continuous `ψ` and every `t`, the book's form. -/
theorem isFlowInvariant_iff_integral {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (μ : MeasureTheory.Measure (TorusPhase n))
    [MeasureTheory.IsFiniteMeasure μ] :
    IsFlowInvariant L μ ↔ ∀ (t : ℝ) (ψ : TorusPhase n →ᵇ ℝ),
      ∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ := by
  sorry

/-- **Lemma 7.17** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 665–668): for a periodic Tonelli Lagrangian, a flow-invariant
probability measure `μ` on `𝕋ⁿ × ℝⁿ` with `∫ |v| dμ < ∞` is closed. The integrability is not in
the book; its proof differentiates `∫ φ(π Φ_t) dμ` under the integral, which needs it, and an
invariant probability measure need not have it. -/
theorem isClosedMeasure_of_isFlowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hμ : IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)))
    (hv : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖)
      (μ : MeasureTheory.Measure (TorusPhase n))) :
    IsClosedMeasure (μ : MeasureTheory.Measure (TorusPhase n)) := by
  sorry

/-- **Theorem 7.9** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: another char of H bar at 0`, `chapter-weakkam.tex`, lines 337–343): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, `-c` is the least value of `∫ L dμ` over the flow-invariant
probability measures `μ` on `𝕋ⁿ × ℝⁿ` for which `L` is integrable. The book writes an infimum;
its proof (lines 355–397) shows that it is attained, which is what `IsLeast` says. -/
theorem isLeast_integral_flowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ μ : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(μ : MeasureTheory.Measure (TorusPhase n))} (-c) := by
  sorry

/-- **Lemma 7.12** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: invariant of points in Mather set`, `chapter-weakkam.tex`, lines 427–435): for a periodic
Tonelli Lagrangian `L`, a continuous periodic solution `u` of the cell problem `H(x, Du) = c`
(so `c = H̄(0)`), a point `(x, v)` of the Mather set (in the lift) and `t ≤ t'`,
`u(π Φ_{t'}(x, v)) - u(π Φ_t(x, v)) = ∫ₜ^{t'} (L(Φ_s(x, v)) + c) ds`. -/
theorem isCalibrated_matherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ matherSet L)
    {t t' : ℝ} (htt' : t ≤ t') :
    u (eulerLagrangeFlow L t' z).1 - u (eulerLagrangeFlow L t z).1 =
      ∫ s in t..t', (L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c) := by
  sorry

/-- **Lemma 7.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 455–461): for a periodic Tonelli Lagrangian `L` and `c = H̄(0)`, the
Mather set lies in the energy level `H(x, D_vL(x, v)) = c`. -/
theorem matherSet_subset_energyLevel {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    matherSet L ⊆
      {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        hamOfTonelli L z.1 (DvL L z.1 z.2) = c} := by
  sorry

/-- **Theorem 7.14, the projected Mather set is a uniqueness set** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `thm: Mather set as uniqueness set`,
`chapter-weakkam.tex`, lines 475–480): for a periodic Tonelli Lagrangian `L`, two continuous
periodic solutions of the cell problem `H(x, Du) = c` that agree on the projected Mather set are
equal. -/
theorem eq_of_eqOn_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁_cont : Continuous u₁) (hu₁_per : IsPeriodic u₁)
    (hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsPeriodic u₂)
    (hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)
    (heq : Set.EqOn u₁ u₂ (projectedMatherSet L)) : u₁ = u₂ := by
  sorry

/-- **Theorem 7.15** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Lipschitz graph thm 1`, `chapter-weakkam.tex`, lines 516–523): for a periodic Tonelli
Lagrangian `L` there is `C`, depending only on `L`, such that every continuous periodic solution
`u` of the cell problem `H(x, Du) = c` satisfies `|u(x + h) + u(x - h) - 2u(x)| ≤ C|h|²` for all
`x` in the projected Mather set and all `h`. -/
theorem secondDifference_le_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u → ∀ x ∈ projectedMatherSet L,
        ∀ h : EuclideanSpace ℝ (Fin n), |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 := by
  sorry

/-- **Theorem 7.16, the Lipschitz graph theorem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: Lipschitz graph thm 2`, `chapter-weakkam.tex`, lines 577–591): for a
periodic Tonelli Lagrangian `L` there is `C`, depending only on `L`, such that every continuous
periodic solution `u` of the cell problem `H(x, Du) = c` is differentiable at every point `x` of
the projected Mather set, with (i) `|u(y) - u(x) - Du(x) · (y - x)| ≤ C|y - x|²` for all `y`, and
(ii) `|Du(x) - Du(y)| ≤ C|x - y|` for all `x, y` in the projected Mather set. -/
theorem lipschitzGraph_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u →
        (∀ x ∈ projectedMatherSet L, DifferentiableAt ℝ u x ∧
          ∀ y : EuclideanSpace ℝ (Fin n),
            |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C * ‖y - x‖ ^ 2) ∧
        ∀ x ∈ projectedMatherSet L, ∀ y ∈ projectedMatherSet L,
          ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ := by
  sorry

/-- **Theorem 7.18, the relaxed problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: relaxed problem for H bar at 0`, `chapter-weakkam.tex`, lines
692–698): for a periodic Tonelli Lagrangian `L` and `c = H̄(0)`, `-c` is the least value of
`∫ L dν` over the closed probability measures `ν` on `𝕋ⁿ × ℝⁿ` for which `L` is integrable. -/
theorem isLeast_integral_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ ν : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n))} (-c) := by
  sorry

/-- **Lemma 7.20, corrected** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: f invariant`, `chapter-weakkam.tex`, lines 773–780, and finding `TRAN-LEM-7-20-CONSTANT`):
for a periodic Tonelli Lagrangian `L`, a closed probability measure `ν` on `𝕋ⁿ × ℝⁿ` and a `C¹`
`ℤⁿ`-periodic `f`, the function `t ↦ ∫ f(π Φ_t(x, v)) dν(x, v)` has derivative `0` at `t = 0`.
The book says that the function is constant, which is false (see the finding); its proof shows
this derivative at `0`. -/
theorem hasDerivAt_integral_flow_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hf_per : IsPeriodic f) :
    HasDerivAt (fun t : ℝ => ∫ q, f (eulerLagrangeFlow L t (torusPhaseLift n q)).1
      ∂(ν : MeasureTheory.Measure (TorusPhase n))) 0 0 := by
  sorry

/-- **Theorem 7.21** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: weak invariance Lip graph`, `chapter-weakkam.tex`, lines 792–797): for a periodic Tonelli
Lagrangian `L`, a continuous periodic solution `u` of the cell problem `H(x, Du) = c`, and a
closed probability measure `ν` on `𝕋ⁿ × ℝⁿ` with `∫ L dν = -c`: at every point `(x, v)` over the
support of `ν`, `u` is differentiable at `x` with `Du(x) = D_vL(x, v)`; and `ν` is supported on
a Lipschitz graph, `|v - w| ≤ C|x - y|` for `(x, v)` and `(y, w)` over its support. -/
theorem closed_minimizing_lipschitzGraph {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    (hνL : MeasureTheory.Integrable (torusLagrangian L)
      (ν : MeasureTheory.Measure (TorusPhase n)))
    (hmin : ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n)) = -c) :
    (∀ z ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
      DifferentiableAt ℝ u z.1 ∧ gradient u z.1 = DvL L z.1 z.2) ∧
    ∃ C : ℝ, ∀ z ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
      ∀ w ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
        ‖z.2 - w.2‖ ≤ C * ‖z.1 - w.1‖ := by
  sorry

/-- **Theorem 7.19** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: weak invariance implies strong one`, `chapter-weakkam.tex`, lines 760–767): for a periodic
Tonelli Lagrangian `L` and `c = H̄(0)`, a closed probability measure `ν` on `𝕋ⁿ × ℝⁿ` with
`∫ L dν = -c` is a Mather measure. -/
theorem isMatherMeasure_of_closed_minimizing {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    (hνL : MeasureTheory.Integrable (torusLagrangian L)
      (ν : MeasureTheory.Measure (TorusPhase n)))
    (hmin : ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n)) = -c) :
    IsMatherMeasure L ν := by
  sorry

/-- **Theorem 7.45** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Mather subset Aubry`, `chapter-weakkam.tex`, lines 1970–1976): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, the projected Mather set is contained in the projected Aubry set
(both in the lift to `ℝⁿ`). -/
theorem projectedMatherSet_subset_projectedAubrySet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c := by
  sorry

end PDEBase.Control

end
