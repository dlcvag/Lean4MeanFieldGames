/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongBridge

/-!
# Definitions for Theorem `weak.is.strong` on the cylinder model

* `HighestOrderFree D`: Assumption 5 (`onH.highest-order-p.has-no-txm`, `main.tex` 661-668),
  mirroring `TimeDependentMFGChallenge.HypothesisHighestOrderFree`. It is not a field of `Data`
  (which carries only A1 and A2).
* `IsMFGSolutionCyl D m u gr τ a bT`: Definition `def.strong.sol` (`main.tex` 243-282) for the
  library's cylinder model, mirroring `TimeDependentMFGChallenge.IsMFGSolution`; `gr` is `Du`,
  `τ` the time derivative `u_t`, `a`, `bT` the initial and terminal traces. `τ.rnDeriv` and
  `τ.singularPart` are Mathlib's for the finite measure `cylinderMeasure d T`.

These definitions are new and need the owner's approval.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Defs

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]

/-- Assumption 5 (`onH.highest-order-p.has-no-txm`): the highest-order momentum part of `H` does
not depend on `(t,x,m)`; the iterated almost-everywhere quantifiers are the paper's. -/
structure HighestOrderFree (D : Data d T α β b g) where
  R : ℝ≥0 → ℝ
  R_mono : Monotone R
  R_ge_one : ∀ m, 1 ≤ R m
  bound : ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ z' ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0),
    |D.H z p m - D.H z' p 0| ≤ D.C * R m * (‖p‖ ^ α + D.V z + D.V z') ^ (1 - 1 / D.C)

/-- Definition `def.strong.sol` on the cylinder model (`main.tex` 243-282). -/
structure IsMFGSolutionCyl (D : Data d T α β b g) (m u : Q d → ℝ) (gr : Q d → E d)
    (τ : SignedMeasure (Q d)) (a bT : UnitAddTorus (Fin d) → ℝ) : Prop where
  density_integrable : Integrable m (cylinderMeasure d T)
  density_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z
  value_bv : HasAnisotropicBV T u gr τ
  traces : HasTimeTraces T u a bT
  flux_integrable :
    Integrable (fun z => m z • D.G z (gr z) (Real.toNNReal (m z))) (cylinderMeasure d T)
  energy_integrable : Integrable (fun z => m z * (τ.rnDeriv (cylinderMeasure d T) z -
      inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z))) (cylinderMeasure d T)
  hj_singular_nonneg : ∀ A : Set (Q d), MeasurableSet A →
    0 ≤ τ.singularPart (cylinderMeasure d T) A
  hj_le : ∀ᵐ z ∂cylinderMeasure d T,
    -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0
  hj_eq : ∀ᵐ z ∂cylinderMeasure d T, 0 < m z →
    -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) = 0
  transport : ∀ φ : C1PeriodicTest d, (∀ x, φ.toCylinder (T, x) = 0) →
    (∫ z, m z * (-φ.timeDeriv z +
        inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient φ z))
      ∂cylinderMeasure d T) = ∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d
  terminal_le : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x
  energy_ineq : (∫ x, D.m₀ x * (terminalValue D x - a x) ∂torusMeasure d) ≤
    ∫ z, m z * (τ.rnDeriv (cylinderMeasure d T) z +
      inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z))
      ∂cylinderMeasure d T

end Defs

end

end Papers.GomesUcer2026
