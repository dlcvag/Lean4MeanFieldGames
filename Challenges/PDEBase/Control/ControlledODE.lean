/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: trajectories of a controlled ODE

Targets from `PDEBase.Control.ControlledODE`, for Lemma 2.2 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 76–86). Each statement is the proved
one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Topology

namespace PDEBase.Control

/-- **Lemma 2.2(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 76–79; proof at line 92):
For any trajectory `y` satisfying `y t = x + ∫ τ in 0..t, b (y τ) (v τ)` on `[0, ∞)` with
`‖b z a‖ ≤ C`, we have `‖y t - y s‖ ≤ C * |t - s|` for all `t, s ≥ 0`. -/
theorem controlledODE_lipschitz_time {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    {v : ℝ → V} {x : EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (y τ) (v τ)) MeasureTheory.volume 0 t)
    (hy_eq : ∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖y t - y s‖ ≤ C * |t - s| := by
  sorry

/-- **Lemma 2.2(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 80–86; proof at lines 95–106):
For any two trajectories `yx`, `yz` with the same control `v` starting at `x`, `z` respectively,
where `b` is bounded by `C ≥ 0` and `C`-Lipschitz in space, we have
`‖yx t - yz t‖ ≤ Real.exp (C * t) * ‖x - z‖` for all `t ≥ 0`. -/
theorem controlledODE_gronwall_initial {n : ℕ} {V : Type*}
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C)
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {v : ℝ → V} {x z : EuclideanSpace ℝ (Fin n)}
    {yx yz : ℝ → EuclideanSpace ℝ (Fin n)}
    (hyx_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (yx τ) (v τ)) MeasureTheory.volume 0 t)
    (hyz_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => b (yz τ) (v τ)) MeasureTheory.volume 0 t)
    (hyx_eq : ∀ t, 0 ≤ t → yx t = x + ∫ τ in (0 : ℝ)..t, b (yx τ) (v τ))
    (hyz_eq : ∀ t, 0 ≤ t → yz t = z + ∫ τ in (0 : ℝ)..t, b (yz τ) (v τ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖yx t - yz t‖ ≤ Real.exp (C * t) * ‖x - z‖ := by
  sorry

end PDEBase.Control
