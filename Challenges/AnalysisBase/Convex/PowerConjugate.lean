/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Conjugates of powers and half-line costs

Source: Ekeland–Temam, I §4, pp. 17–20, and Proposition I.5.1, p. 21.
The uniform growth estimates and half-line threshold are derived consequences, used in
Gomes–Ricciardi (2026), lines 608–659 of `final_version.tex`.
-/

open Set

namespace AnalysisBase.Convex

/-- Normalized power conjugacy on a real normed space. -/
theorem conjugate_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 1 < r) (p : StrongDual ℝ E) :
    conjugate (fun x : E => ((‖x‖ ^ r / r : ℝ) : EReal)) p =
      ((‖p‖ ^ (r / (r - 1)) / (r / (r - 1)) : ℝ) : EReal) := by
  sorry

/-- Uniform two-sided power growth transfers to the conjugate exponent. -/
theorem conjugate_power_bounds {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Z → E → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hbound : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧
      H z x ≤ C * (‖x‖ ^ r + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z (p : StrongDual ℝ E),
      ((K⁻¹ * ‖p‖ ^ (r / (r - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun x => (H z x : EReal)) p ∧
      conjugate (fun x => (H z x : EReal)) p ≤
        ((K * (‖p‖ ^ (r / (r - 1)) + 1) : ℝ) : EReal) := by
  sorry

/-- Positive-part growth is the correct global estimate for a half-line conjugate. -/
theorem conjugate_halfLine_power_bounds {Z : Type*} (F : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hzero : ∀ z, F z 0 = 0)
    (hbound : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m ∧
      F z m ≤ C * (m ^ q + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z s,
      ((K⁻¹ * (max s 0) ^ (q / (q - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ∧
      conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ≤
        ((K * ((max s 0) ^ (q / (q - 1)) + 1) : ℝ) : EReal) := by
  sorry

/-- The half-line conjugate is monotone and vanishes below a supporting slope at zero. -/
theorem conjugate_halfLine_threshold (F : ℝ → ℝ) (a : ℝ) (hzero : F 0 = 0)
    (hsupport : ∀ m, 0 ≤ m → a * m ≤ F m) :
    Monotone (fun s : ℝ => conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ)) ∧
    ∀ s, s ≤ a →
      conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = 0 := by
  sorry

end AnalysisBase.Convex
