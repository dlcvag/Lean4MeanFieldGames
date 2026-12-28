/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue

/-!
# Challenge: regularity of the Cauchy value function with zero initial data

Targets from `PDEBase.Control.CauchyValueZeroDataLipschitz`. The regularity is used implicitly in
the proof of Theorem 4.16 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 1034–1047), and has no printed statement. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

noncomputable section

namespace PDEBase.Control

/-- For a continuous Lagrangian `L` bounded below by `cL` and bounded above by `M` on velocities
with `‖v‖ ≤ 1`, the Cauchy value function with zero initial data has linear growth in `t ≥ 0` and
is Lipschitz in `t` and in `x`, with one constant `K`. -/
theorem cauchyValue_zeroData_lipschitz {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x t, 0 ≤ t → |cauchyValue L (fun _ => 0) x t| ≤ K * t) ∧
      (∀ x s t, 0 ≤ s → 0 ≤ t →
        |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) x s| ≤ K * |t - s|) ∧
      (∀ x y t, 0 ≤ t →
        |cauchyValue L (fun _ => 0) x t - cauchyValue L (fun _ => 0) y t| ≤ K * ‖x - y‖) := by
  sorry

/-- Under the hypotheses of `cauchyValue_zeroData_lipschitz`, `(t, x) ↦ cauchyValue L 0 x t` is
continuous and bounded on `[0, T] × ℝⁿ` for every `T : ℝ`. -/
theorem cauchyValue_zeroData_continuousOn_isBounded {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
    (hL_lb : ∀ z v, cL ≤ L z v) (hL_ub : ∀ z v, ‖v‖ ≤ 1 → L z v ≤ M) (T : ℝ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => cauchyValue L (fun _ => 0) q.2 q.1)
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      Bornology.IsBounded
        ((fun q : ℝ × EuclideanSpace ℝ (Fin n) => cauchyValue L (fun _ => 0) q.2 q.1) ''
          (Set.Icc 0 T ×ˢ Set.univ)) := by
  sorry

end PDEBase.Control

end
