/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: existence and uniqueness for a controlled ODE

Targets from `PDEBase.Control.ControlledODEExistence`, for the claim of Section 2.1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 66–72), that the
controlled ODE has a unique solution. Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology Nat

namespace PDEBase.Control

section Existence

variable {n : ℕ} {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
  {v : ℝ → V} {x : EuclideanSpace ℝ (Fin n)}

/-- Existence for the controlled ODE of Tran, Section 2.1 (`chapter2-HJ.tex`, lines 44–73, the
equation `Lec13ODE` and the solution notion at line 71): if `b` is continuous, bounded by `C` and
`C`-Lipschitz in the space variable uniformly in the control, `V` is a compact metric space and
`v : ℝ → V` is measurable, then for every `x` there is a curve `y`, continuous on `[0, ∞)`, with
`y t = x + ∫₀ᵗ b (y s, v s) ds` for all `t ≥ 0`.

The hypotheses are exactly those of `controlledODE_unique` (a single constant `C` for the bound and
the Lipschitz constant, as in the book), so together the two give the book's "unique solution".
The book states the control on `[0, ∞)`; here it is a measurable `v : ℝ → V`, of which only the
restriction to `[0, ∞)` matters. The book gives no proof; this one is Picard iteration. -/
theorem controlledODE_exists
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hv : Measurable v) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ) := by
  sorry

/-- Existence, uniqueness and the Lipschitz bound for the controlled ODE of Tran, Section 2.1
(`chapter2-HJ.tex`, lines 44–73, with Lemma 2.2(a) at lines 76–79): under the hypotheses of
`controlledODE_exists`, there is a trajectory `y`, continuous on `[0, ∞)`, solving the integral
equation, which is `C`-Lipschitz in time on `[0, ∞)`, and any curve continuous on `[0, ∞)` that
solves the same integral equation agrees with `y` on `[0, ∞)`. This is the book's "unique
solution" together with Lemma 2.2(a). -/
theorem controlledODE_exists_unique_lipschitz
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hv : Measurable v) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Set.Ici 0) ∧
      (∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ)) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖y t - y s‖ ≤ C * |t - s|) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn z (Set.Ici 0) →
        (∀ t, 0 ≤ t → z t = x + ∫ τ in (0 : ℝ)..t, b (z τ) (v τ)) →
        ∀ t, 0 ≤ t → z t = y t := by
  sorry

end Existence

end PDEBase.Control
