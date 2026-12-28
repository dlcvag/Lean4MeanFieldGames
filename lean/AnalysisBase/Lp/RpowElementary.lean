/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary inequalities for real powers

Growth estimates for `x ↦ x ^ s` that Mathlib states only for `s ≥ 1` or for sums of norms, in the
form the `L^p` and growth-condition arguments use.

* `AnalysisBase.Lp.add_rpow_le_two_rpow_mul`: `(x + y)^s ≤ 2^s (x^s + y^s)` for every `s ≥ 0`.
* `AnalysisBase.Lp.add_add_rpow_le_three_rpow_mul`: the three-term version with the constant `3^s`.
* `AnalysisBase.Lp.rpow_le_one_add_rpow`: `x^a ≤ 1 + x^b` for `0 ≤ a ≤ b`.
* `AnalysisBase.Lp.pi_norm_rpow_le_sum_abs_rpow`: `‖p‖^r ≤ ∑ |p i|^r` for the supremum norm.
* `AnalysisBase.Lp.norm_rpow_le_sum_abs_rpow`: `‖p‖^r ≤ (√d)^r ∑ |p i|^r` for the Euclidean norm
  of `ℝ^d`.

Mathlib already has the other elementary inequalities of this kind, which are therefore not
restated: Young's inequality `Real.young_inequality_of_nonneg`, Cauchy-Schwarz
`real_inner_le_norm` and `inner_le_nnorm_mul_nnorm`, the sharp constant for `s ≥ 1` in
`Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`, and the subadditivity for `0 ≤ s ≤ 1` in
`Real.rpow_add_le_add_rpow`.

The proofs are adapted from the author's formalization of a paper on a mean field game system.
-/

namespace AnalysisBase.Lp

/-- `max x y ^ s ≤ x ^ s + y ^ s` for `x, y, s ≥ 0`. -/
private lemma max_rpow_le_add {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ^ s ≤ x ^ s + y ^ s := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx s]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy s]

/-- `(x + y)^s ≤ 2^s (x^s + y^s)` for `x, y, s ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s) := by
  have h2 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ s ≤ (2 * max x y) ^ s := Real.rpow_le_rpow (by positivity) h2 hs
    _ = 2 ^ s * max x y ^ s := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ s * (x ^ s + y ^ s) := by
      gcongr
      exact max_rpow_le_add hx hy

/-- `(x + y + z)^s ≤ 3^s (x^s + y^s + z^s)` for `x, y, z, s ≥ 0`. -/
theorem add_add_rpow_le_three_rpow_mul {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 ≤ s) : (x + y + z) ^ s ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s) := by
  have h3 : x + y + z ≤ 3 * max (max x y) z := by
    linarith [le_max_left x y, le_max_right x y, le_max_left (max x y) z,
      le_max_right (max x y) z]
  have hm : max (max x y) z ^ s ≤ x ^ s + y ^ s + z ^ s := by
    have h1 := max_rpow_le_add (x := max x y) (y := z) (s := s)
      (hx.trans (le_max_left x y)) hz
    have h2 := max_rpow_le_add (s := s) hx hy
    have hz' := Real.rpow_nonneg hz s
    have hx' := Real.rpow_nonneg hx s
    have hy' := Real.rpow_nonneg hy s
    rcases le_total (max x y) z with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (x + y + z) ^ s ≤ (3 * max (max x y) z) ^ s :=
        Real.rpow_le_rpow (by positivity) h3 hs
    _ = 3 ^ s * max (max x y) z ^ s :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left (le_max_of_le_left hx))
    _ ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s) := by gcongr

/-- `x^a ≤ 1 + x^b` for `x ≥ 0` and `0 ≤ a ≤ b`. -/
theorem rpow_le_one_add_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  by_cases h1 : x ≤ 1
  · have := Real.rpow_le_one hx h1 ha
    linarith [Real.rpow_nonneg hx b]
  · have := Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le hab
    linarith

/-- `‖p‖^r ≤ ∑ |p i|^r` for the supremum norm on `Fin d → ℝ` and `r > 0`. -/
theorem pi_norm_rpow_le_sum_abs_rpow {d : ℕ} (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖p‖ ^ r ≤ ∑ i, |p i| ^ r := by
  set S := ∑ i, |p i| ^ r with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hle : ‖p‖ ≤ S ^ (1 / r) := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hS0 _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    calc |p i| = (|p i| ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ S ^ (1 / r) := by
          apply Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) _ (by positivity)
          exact Finset.single_le_sum (f := fun i => |p i| ^ r)
            (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  calc ‖p‖ ^ r ≤ (S ^ (1 / r)) ^ r := Real.rpow_le_rpow (norm_nonneg _) hle hr.le
    _ = S := by rw [← Real.rpow_mul hS0, one_div_mul_cancel hr.ne', Real.rpow_one]

/-- `‖p‖^r ≤ (√d)^r ∑ |p i|^r` for the Euclidean norm on `ℝ^d` and `r > 0`. -/
theorem norm_rpow_le_sum_abs_rpow {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ‖p‖ ^ r ≤ Real.sqrt d ^ r * ∑ i, |p i| ^ r := by
  set S := ∑ i, |p i| ^ r with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hi : ∀ i, |p i| ≤ S ^ (1 / r) := fun i => by
    calc |p i| = (|p i| ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ S ^ (1 / r) := by
          apply Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) _ (by positivity)
          exact Finset.single_le_sum (f := fun i => |p i| ^ r)
            (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  have hle : ‖p‖ ≤ Real.sqrt d * S ^ (1 / r) := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i, ‖p i‖ ^ 2) ≤ Real.sqrt (d * (S ^ (1 / r)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc ∑ i, ‖p i‖ ^ 2 ≤ ∑ _i : Fin d, (S ^ (1 / r)) ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  rw [Real.norm_eq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
            _ = d * (S ^ (1 / r)) ^ 2 := by simp
      _ = Real.sqrt d * S ^ (1 / r) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hS0 _)]
  calc ‖p‖ ^ r ≤ (Real.sqrt d * S ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) hle hr.le
    _ = Real.sqrt d ^ r * S := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hS0 _),
          ← Real.rpow_mul hS0, one_div_mul_cancel hr.ne', Real.rpow_one]

end AnalysisBase.Lp
