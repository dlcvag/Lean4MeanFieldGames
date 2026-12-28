/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.DiscountedValue
import PDEBase.Spec.Control.ControlHamiltonian
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: the discounted value function solves the static equation

Targets from `PDEBase.Control.DiscountedViscosity`, for Theorem 2.11 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 364–373). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

/-- Uniform continuity of the infinite-horizon discounted value function `discountedValue b lam f`
on `ℝⁿ` under the standing hypotheses of Tran Section 2.1. -/
theorem uniformContinuous_discountedValue {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    UniformContinuous (discountedValue b lam f) := by
  sorry

/-- **Theorem 2.11** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 360–465):
Under the standing hypotheses of Section 2.1, the discounted value function
`u = discountedValue b lam f` is a static viscosity solution on `ℝⁿ` of the Hamilton–Jacobi
equation `λ u(x) + H(x, Du(x)) = 0`, where `H = controlHamiltonian b f`. -/
theorem discountedValue_isStaticViscositySolution {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
      (fun x r p => lam * r + controlHamiltonian b f x p)
      (discountedValue b lam f) := by
  sorry

end PDEBase.Control

end
