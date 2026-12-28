/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat

/-!
# The heat kernel and its integral

The fundamental solution of the heat equation on `ℝⁿ`,
`Φ(x, t) = (4πt)^{-n/2} exp(-|x|²/(4t))` for `t > 0`, and the fact that `∫ Φ(x, t) dx = 1`,
following L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, Lemma (p. 46).

## Main declarations

* `PDEBase.Parabolic.heatKernel`: the fundamental solution `Φ`.
* `PDEBase.Parabolic.integral_heatKernel`: `∫ Φ(x, t) dx = 1` for every `t > 0`.
-/

open MeasureTheory Real

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ}

/-- **Evans §2.3.1, Lemma (p. 46).** For every `t > 0`, `∫_{ℝⁿ} Φ(x, t) dx = 1`. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), heatKernel n x t = 1 := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  unfold heatKernel
  rw [integral_const_mul]
  have e : ∀ x : EuclideanSpace ℝ (Fin n),
      rexp (-‖x‖ ^ 2 / (4 * t)) = rexp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
    intro x; congr 1; field_simp
  simp_rw [e]
  rw [h]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have h1 : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [h1, ← Real.rpow_add (by positivity)]
  have : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [this, Real.rpow_zero]

end PDEBase.Parabolic
