/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.LagrangianFlow

/-!
# Specification: flow-invariant, closed and Mather measures, and the Mather sets

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7 (`chapter-weakkam.tex`):
Definition 7.8 (flow-invariant measures, lines 327–333), the holonomic measures of the
subsection "A relaxed problem" (lines 610–619), and Definition 7.11 (Mather measures, the Mather
set and the projected Mather set, lines 411–423), as the proposal
`docs/proposals/TRAN-CH7-STATEMENTS.md` (sections 1.3–1.5) sets them out.

Measures live on the real phase space `𝕋ⁿ × ℝⁿ` (`TorusPhase n`), as in the book: on `ℝⁿ × ℝⁿ`
an invariant probability measure need not exist. The Mather set and the projected Mather set are
given by their lifts, `ℤⁿ`-invariant subsets of `ℝⁿ × ℝⁿ` and `ℝⁿ`.

## Main definitions

* `PDEBase.Control.IsFlowInvariant`: Definition 7.8.
* `PDEBase.Control.IsClosedMeasure`: the closed (holonomic) measures, the book's class `𝓕`.
* `PDEBase.Control.IsMatherMeasure`: Definition 7.11, Mather measures.
* `PDEBase.Control.matherSetTorus`, `PDEBase.Control.matherSet`: the Mather set `M̃₀`, on
  `𝕋ⁿ × ℝⁿ` and in the lift.
* `PDEBase.Control.projectedMatherSet`: the projected Mather set `M₀`, in the lift.
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.Control

/-- **Definition 7.8, flow-invariant measures** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `def: flow invariant`, `chapter-weakkam.tex`, lines 327–333): a measure `μ`
on `𝕋ⁿ × ℝⁿ` is invariant under the Euler–Lagrange flow of `L` if every time-`t` map of the flow
preserves it. The book tests the invariance against bounded continuous functions; for finite
measures that is equivalent once the flow is measurable (the target
`isFlowInvariant_iff_integral`). Probability is required separately, through
`MeasureTheory.ProbabilityMeasure`, where the statements use it. -/
def IsFlowInvariant {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : MeasureTheory.Measure (TorusPhase n)) : Prop :=
  ∀ t : ℝ, MeasureTheory.MeasurePreserving (torusEulerLagrangeFlow L t) μ μ

/-- **Closed (holonomic) measures** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, the class `𝓕` of lines 610–619): a measure `ν` on
`𝕋ⁿ × ℝⁿ` is closed if the speed `|v|` is `ν`-integrable and `∫ v · Dφ(x) dν(x, v) = 0` for every
`C¹` function `φ` on the torus, here a `C¹` `ℤⁿ`-periodic function on `ℝⁿ` evaluated at the lift
of `x`. The integrability of `|v|` is not printed in the book; it makes the integral in the
constraint a true integral (without it, Lean's value `0` for a non-integrable integral would
satisfy the constraint), and every measure of finite action has it. -/
def IsClosedMeasure {n : ℕ} (ν : MeasureTheory.Measure (TorusPhase n)) : Prop :=
  MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ν ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → AnalysisBase.Domains.IsPeriodic φ →
      ∫ q, inner ℝ q.2 (gradient φ (AnalysisBase.Domains.torusSection n q.1)) ∂ν = 0

/-- **Definition 7.11, Mather measures** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 411–423): a probability measure `μ` on `𝕋ⁿ × ℝⁿ` is a
Mather measure of `L` if it minimizes the problem `eq: H bar at 0 Mather` of Theorem 7.9: `μ` is
flow invariant, `L` is `μ`-integrable, and `∫ L dμ ≤ ∫ L dν` for every flow-invariant probability
measure `ν` for which `L` is `ν`-integrable. Measures of infinite action are left out of the
comparison: under the standing assumption `L` is bounded below, so they cannot lower the
infimum. Mather measures exist under the standing assumption (Theorem 7.9,
`isLeast_integral_flowInvariant`). -/
def IsMatherMeasure {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)) : Prop :=
  IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)) ∧
    MeasureTheory.Integrable (torusLagrangian L) (μ : MeasureTheory.Measure (TorusPhase n)) ∧
    ∀ ν : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (ν : MeasureTheory.Measure (TorusPhase n)) →
      MeasureTheory.Integrable (torusLagrangian L) (ν : MeasureTheory.Measure (TorusPhase n)) →
        ∫ q, torusLagrangian L q ∂(μ : MeasureTheory.Measure (TorusPhase n)) ≤
          ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n))

/-- **The Mather set `M̃₀` on `𝕋ⁿ × ℝⁿ`** (Tran, `chapter-weakkam.tex`, Definition 7.11,
lines 411–423): the closure of the union of the supports of all Mather measures of `L`. -/
def matherSetTorus {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Set (TorusPhase n) :=
  closure (⋃ (μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)) (_ : IsMatherMeasure L μ),
    (μ : MeasureTheory.Measure (TorusPhase n)).support)

/-- **The Mather set `M̃₀` in the lift** (Tran, `chapter-weakkam.tex`, Definition 7.11): the
points `(x, v)` of `ℝⁿ × ℝⁿ` whose projection `([x], v)` lies in `matherSetTorus L`. It is
invariant under integer translations of `x`. -/
def matherSet {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  torusPhaseProj n ⁻¹' matherSetTorus L

/-- **The projected Mather set `M₀ = π(M̃₀)` in the lift** (Tran, `chapter-weakkam.tex`,
Definition 7.11, lines 418–422): the positions `x ∈ ℝⁿ` of the points of `matherSet L`. -/
def projectedMatherSet {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Prod.fst '' matherSet L

end PDEBase.Control

end
