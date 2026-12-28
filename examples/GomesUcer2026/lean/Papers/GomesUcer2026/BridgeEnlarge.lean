/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.Regularized

/-!
# Enlarging the constant of the standing data

Every field of `Data` that mentions the constant `C` is monotone in `C`, because the potential
`V` is at least one and all other quantities are nonnegative. So `C` may be replaced by a larger
constant, and in particular one may assume `1 ≤ C`. This is the first piece of the bridge to the
challenge (`docs/proposals/GU-BRIDGE.md`, D0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.GomesUcer2026

noncomputable section

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}

/-- The three growth inequalities stay true when `C` is replaced by a larger constant. -/
theorem growth_enlarge {C C' V A N Hp Hz : ℝ} (hC : 0 < C) (h : C ≤ C') (hV : 1 ≤ V)
    (hA : 0 ≤ A) (hm : 0 ≤ N)
    (h1 : Hz ≤ -N / C + C * V) (h3 : A / C - C * (N + V) ≤ Hp) :
    Hz ≤ -N / C' + C' * V ∧ A / C' - C' * (N + V) ≤ Hp := by
  have hC' : 0 < C' := lt_of_lt_of_le hC h
  have e1 : N / C' ≤ N / C := div_le_div_of_nonneg_left hm hC h
  have e2 : A / C' ≤ A / C := div_le_div_of_nonneg_left hA hC h
  have e3 : C * V ≤ C' * V := mul_le_mul_of_nonneg_right h (by linarith)
  have e4 : C * (N + V) ≤ C' * (N + V) := mul_le_mul_of_nonneg_right h (by linarith)
  have e5 : -N / C = -(N / C) := neg_div _ _
  have e6 : -N / C' = -(N / C') := neg_div _ _
  constructor <;> linarith

/-- The same data with the constant `C` replaced by a larger `C'`. Only `hC`, `potential_bound`
and `growth` change; the proofs use that `V ≥ 1` and that the right-hand sides are nonnegative. -/
def Data.enlarge (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') : Data d T α β b g :=
  { D with
    C := C'
    hC := lt_of_lt_of_le D.hC h
    potential_bound := D.potential_bound.trans h
    growth := by
      filter_upwards [D.growth, D.potential_one] with z hz hV p m
      obtain ⟨h1, h2, h3⟩ := hz p m
      have hm : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg m.2 _
      have hV0 : 0 ≤ D.V z := by linarith
      have hA : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have hP : 0 ≤ ‖p‖ ^ (α - 1) := Real.rpow_nonneg (norm_nonneg _) _
      have hM : 0 ≤ (m : ℝ) ^ (((α - 1) / α) * (β - 1)) := Real.rpow_nonneg m.2 _
      have hVV : 0 ≤ D.V z ^ ((α - 1) / α) := Real.rpow_nonneg hV0 _
      have hbr : 0 ≤ ‖p‖ ^ (α - 1) + (m : ℝ) ^ (((α - 1) / α) * (β - 1)) +
          D.V z ^ ((α - 1) / α) := by positivity
      obtain ⟨k1, k3⟩ := growth_enlarge D.hC h hV hA hm h1 h3
      refine ⟨k1, ?_, k3⟩
      exact h2.trans (mul_le_mul_of_nonneg_right h hbr) }

@[simp] theorem Data.enlarge_C (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).C = C' := rfl

@[simp] theorem Data.enlarge_H (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).H = D.H := rfl

@[simp] theorem Data.enlarge_G (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).G = D.G := rfl

@[simp] theorem Data.enlarge_V (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).V = D.V := rfl

@[simp] theorem Data.enlarge_m₀ (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).m₀ = D.m₀ := rfl

@[simp] theorem Data.enlarge_uT (D : Data d T α β b g) (C' : ℝ) (h : D.C ≤ C') :
    (D.enlarge C' h).uT = D.uT := rfl

end

end Papers.GomesUcer2026
