/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Absorbing a sublinear power

Elementary inequalities for nonnegative real numbers that close the Gagliardo–Nirenberg estimates
of Section 3.5 of D. A. Gomes, E. A. Pimentel and V. Voskanyan, *Regularity Theory for Mean-Field
Game Systems* (2016), and Proposition 3.22 and Theorem 3.23 of that section as statements about
numbers.

In Proposition 3.22 and Theorem 3.23 the numbers `D`, `N`, `V`, `U` stand for the norms of
`D²u`, `Du`, `V` and `u`. The analysis that produces the two hypotheses (Lemma 3.21 and
Proposition 3.20 of the book) is not part of this file.

## Main results

* `AnalysisBase.Lp.le_of_le_mul_rpow_add`: absorption of a sublinear power.
* `AnalysisBase.Lp.le_of_le_add_sum_mul_rpow`: the same for a finite sum of sublinear powers.
* `AnalysisBase.Lp.hessian_bound_of_absorption`: Proposition 3.22 for numbers.
* `AnalysisBase.Lp.gradient_bound_of_absorption`: Theorem 3.23 for numbers.
-/

open Finset
open scoped BigOperators

namespace AnalysisBase.Lp

/-- Absorption of a sublinear power (the elementary step closing Section 3.5 of Gomes, Pimentel
and Voskanyan (2016), used in the proof of Proposition 3.22, printed p. 32): if `x ≤ a x ^ θ + b`
with `0 ≤ θ < 1` then `x ≤ 2 b + 2 ^ (1 / (1 - θ)) * a ^ (1 / (1 - θ))`. The constants depend only
on `θ`. The book says "a weighted Young inequality"; the case split used here gives the same
statement with explicit constants. -/
theorem le_of_le_mul_rpow_add {x a b θ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ1 : θ < 1) (h : x ≤ a * x ^ θ + b) :
    x ≤ 2 * b + 2 ^ (1 / (1 - θ)) * a ^ (1 / (1 - θ)) := by
  have hs : 0 < 1 / (1 - θ) := by apply div_pos one_pos; linarith
  have hpos : 0 ≤ 2 ^ (1 / (1 - θ)) * a ^ (1 / (1 - θ)) := by positivity
  rcases hx.eq_or_lt with rfl | hxpos
  · linarith
  by_cases hcase : a * x ^ θ ≤ b
  · linarith
  · push Not at hcase
    have h2 : x ≤ 2 * (a * x ^ θ) := by linarith
    have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
    have h3 : x ^ (1 - θ) ≤ 2 * a := by
      have : x = x ^ θ * x ^ (1 - θ) := by
        rw [← Real.rpow_add hxpos]; simp
      have h4 : x ^ θ * x ^ (1 - θ) ≤ x ^ θ * (2 * a) := by nlinarith
      exact le_of_mul_le_mul_left h4 hxθ
    have h5 : x ≤ (2 * a) ^ (1 / (1 - θ)) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h3 hs.le
      rwa [← Real.rpow_mul hx, show (1 - θ) * (1 / (1 - θ)) = 1 by
        field_simp [sub_ne_zero.mpr hθ1.ne'], Real.rpow_one] at this
    rw [Real.mul_rpow (by norm_num) ha] at h5
    linarith

/-- Closing a finite family of sublinear powers (used with two exponents in the subquadratic
time-dependent setting; the same absorption step as `le_of_le_mul_rpow_add`): if
`x ≤ c + ∑ i, a i * x ^ θ i` with `0 ≤ θ i < 1` and `a i ≥ 0`, then
`x ≤ 2 c + ∑ i, (2 n a i) ^ (1 / (1 - θ i))` where `n` is the number of indices. -/
theorem le_of_le_add_sum_mul_rpow {ι : Type*} [Fintype ι] {x c : ℝ} {a θ : ι → ℝ}
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i) (hθ1 : ∀ i, θ i < 1)
    (h : x ≤ c + ∑ i, a i * x ^ θ i) :
    x ≤ 2 * c + ∑ i, (2 * (Fintype.card ι : ℝ) * a i) ^ (1 / (1 - θ i)) := by
  by_contra hcon
  push Not at hcon
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hterm : ∀ i, 0 ≤ (2 * n * a i) ^ (1 / (1 - θ i)) := fun i =>
    Real.rpow_nonneg (by have := ha i; positivity) _
  have hsum0 : 0 ≤ ∑ i, (2 * n * a i) ^ (1 / (1 - θ i)) := sum_nonneg fun i _ => hterm i
  have hxpos : 0 < x := by linarith
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp at h hcon
    linarith
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hlt : ∀ i, a i * x ^ θ i < x / (2 * n) := by
    intro i
    have hle : (2 * n * a i) ^ (1 / (1 - θ i)) < x := by
      have := single_le_sum (fun j _ => hterm j) (mem_univ i)
      linarith
    have hs : 0 < 1 / (1 - θ i) := by apply div_pos one_pos; linarith [hθ1 i]
    have h1 : 2 * n * a i < x ^ (1 - θ i) := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (by have := ha i; positivity) _) hle
        (show 0 < 1 - θ i by linarith [hθ1 i])
      rwa [← Real.rpow_mul (by have := ha i; positivity), show 1 / (1 - θ i) * (1 - θ i) = 1 by
        field_simp [sub_ne_zero.mpr (hθ1 i).ne'], Real.rpow_one] at this
    have hxθ : 0 < x ^ θ i := Real.rpow_pos_of_pos hxpos _
    have hx' : x = x ^ θ i * x ^ (1 - θ i) := by
      rw [← Real.rpow_add hxpos]; simp
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hsum : ∑ i, a i * x ^ θ i < ∑ _i : ι, x / (2 * n) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hlt i
  rw [sum_const, card_univ, nsmul_eq_mul, ← hn] at hsum
  have : (n : ℝ) * (x / (2 * n)) = x / 2 := by field_simp
  rw [this] at hsum
  linarith

/-- **Proposition 3.22** of Gomes, Pimentel and Voskanyan (2016), printed p. 32, for numbers.
Here `D`, `N`, `V`, `U` stand for the norms of `D²u`, `Du`, `V` and `u`; the hypothesis `hD` is
Lemma 3.21 and `hN` is Proposition 3.20 (the Gagliardo–Nirenberg step), neither of which is proved
here. Conclusion: `D ≤ 2 C₀ V + (2 C₀ C₁ ^ γ) ^ (2 / (2 - γ)) * U ^ (γ / (2 - γ))`, which is the
book's `D ≤ C V + C U ^ (γ / (2 - γ))` with `C` depending only on `C₀`, `C₁`, `γ`
(see `hessian_bound_of_absorption'`). The proof applies `le_of_le_mul_rpow_add` with
`θ = γ / 2`. The book's exponent `γ / (2 - γ)` is correct. -/
theorem hessian_bound_of_absorption {C₀ C₁ γ D N V U : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (_hγ1 : 1 < γ) (hγ2 : γ < 2) (hD0 : 0 ≤ D) (hN0 : 0 ≤ N) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hD : D ≤ C₀ * (V + N ^ γ)) (hN : N ≤ C₁ * D ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) :
    D ≤ 2 * C₀ * V + (2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ)) * U ^ (γ / (2 - γ)) := by
  have hγ0 : 0 < γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have hNγ : N ^ γ ≤ C₁ ^ γ * (D ^ (γ / 2) * U ^ (γ / 2)) := by
    calc N ^ γ ≤ (C₁ * D ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) ^ γ :=
          Real.rpow_le_rpow hN0 hN hγ0.le
      _ = C₁ ^ γ * (D ^ (γ / 2) * U ^ (γ / 2)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₁ (by positivity),
            ← Real.rpow_mul hD0, ← Real.rpow_mul hU, show (1 / 2 : ℝ) * γ = γ / 2 by ring]
          ring
  have hab : D ≤ (C₀ * C₁ ^ γ * U ^ (γ / 2)) * D ^ (γ / 2) + C₀ * V := by
    have := mul_le_mul_of_nonneg_left hNγ hC₀
    nlinarith [this]
  have key := le_of_le_mul_rpow_add (θ := γ / 2) hD0 (by positivity) (by positivity)
    (by linarith) hab
  have hs : 1 / (1 - γ / 2) = 2 / (2 - γ) := by field_simp
  rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hU,
    show γ / 2 * (2 / (2 - γ)) = γ / (2 - γ) by field_simp,
    ] at key
  have e : (2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ)) =
      2 ^ (2 / (2 - γ)) * (C₀ * C₁ ^ γ) ^ (2 / (2 - γ)) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  rw [e]
  linarith

/-- **Proposition 3.22** (printed p. 32) in the book's form: under the hypotheses of
`hessian_bound_of_absorption` there is a constant `C ≥ 0`, depending only on `C₀`, `C₁`, `γ`, with
`D ≤ C * V + C * U ^ (γ / (2 - γ))`. -/
theorem hessian_bound_of_absorption' {C₀ C₁ γ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D N V U : ℝ, 0 ≤ D → 0 ≤ N → 0 ≤ V → 0 ≤ U →
      D ≤ C₀ * (V + N ^ γ) → N ≤ C₁ * D ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) →
      D ≤ C * V + C * U ^ (γ / (2 - γ)) := by
  refine ⟨max (2 * C₀) ((2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ))), by positivity, ?_⟩
  intro D N V U hD0 hN0 hV hU hD hN
  have := hessian_bound_of_absorption hC₀ hC₁ hγ1 hγ2 hD0 hN0 hV hU hD hN
  have h1 : 2 * C₀ * V ≤ max (2 * C₀) ((2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ))) * V :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hV
  have h2 : (2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ)) * U ^ (γ / (2 - γ)) ≤
      max (2 * C₀) ((2 * C₀ * C₁ ^ γ) ^ (2 / (2 - γ))) * U ^ (γ / (2 - γ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

/-- **Theorem 3.23** of Gomes, Pimentel and Voskanyan (2016), printed p. 32, for numbers.
`hD` is the conclusion of Proposition 3.22 (with constant `C₀`) and `hN` is Proposition 3.20
(constant `C₁`); neither is proved here. Conclusion: `N ≤ C (1 + V + U ^ (1 / (2 - γ)))` with
`C = 2 C₁ √C₀`.

**Finding.** The book's proof arrives at `‖u‖ ^ (2 / (2 - γ))`, but combining
`D ≲ V + U ^ (γ / (2 - γ))` with `N ≲ D ^ (1 / 2) U ^ (1 / 2)` gives
`U ^ (1 / 2 + γ / (2 (2 - γ))) = U ^ (1 / (2 - γ))`, so the sharp exponent is `1 / (2 - γ)`, which
is what is proved. The book's exponent follows when `U ≥ 1` (see `gradient_bound_of_absorption'`)
but the sharp one is strictly better. The book's separate hypothesis that `V` is bounded is not
needed: the term `√(V U)` is bounded by `V + 1 + U ^ (1 / (2 - γ))` instead. -/
theorem gradient_bound_of_absorption {C₀ C₁ γ D N V U : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (_hγ1 : 1 < γ) (hγ2 : γ < 2) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hD : D ≤ C₀ * (V + U ^ (γ / (2 - γ)))) (hN : N ≤ C₁ * D ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) :
    N ≤ 2 * C₁ * Real.sqrt C₀ * (1 + V + U ^ (1 / (2 - γ))) := by
  have h2γ : 0 < 2 - γ := by linarith
  set W := U ^ (γ / (2 - γ)) with hW
  have hW0 : 0 ≤ W := by positivity
  have hq : 1 ≤ 1 / (2 - γ) := by rw [le_div_iff₀ h2γ]; linarith
  have hUle : U ≤ 1 + U ^ (1 / (2 - γ)) := by
    rcases le_total U 1 with h | h
    · have : 0 ≤ U ^ (1 / (2 - γ)) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hq
      rw [Real.rpow_one] at this
      linarith [this, show (0:ℝ) ≤ 1 from zero_le_one]
  -- D^(1/2) ≤ √C₀ (√V + √W)
  have hsqrtD : D ^ (1 / 2 : ℝ) ≤ Real.sqrt C₀ * (Real.sqrt V + Real.sqrt W) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt D ≤ Real.sqrt (C₀ * (V + W)) := Real.sqrt_le_sqrt hD
      _ = Real.sqrt C₀ * Real.sqrt (V + W) := Real.sqrt_mul hC₀ _
      _ ≤ Real.sqrt C₀ * (Real.sqrt V + Real.sqrt W) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt hV, Real.sq_sqrt hW0, Real.sqrt_nonneg V, Real.sqrt_nonneg W]
  have hUh : U ^ (1 / 2 : ℝ) = Real.sqrt U := (Real.sqrt_eq_rpow U).symm
  have hVU : Real.sqrt V * Real.sqrt U ≤ (V + U) / 2 := by
    nlinarith [Real.sq_sqrt hV, Real.sq_sqrt hU, sq_nonneg (Real.sqrt V - Real.sqrt U)]
  have hWU : Real.sqrt W * Real.sqrt U = U ^ (1 / (2 - γ)) := by
    rw [← Real.sqrt_mul hW0, Real.sqrt_eq_rpow]
    have hWU' : W * U = U ^ (2 / (2 - γ)) := by
      calc W * U = U ^ (γ / (2 - γ)) * U ^ (1 : ℝ) := by rw [hW, Real.rpow_one]
        _ = U ^ (γ / (2 - γ) + 1) := (Real.rpow_add' hU (by positivity)).symm
        _ = U ^ (2 / (2 - γ)) := by congr 1; field_simp; ring
    rw [hWU', ← Real.rpow_mul hU]
    congr 1; ring
  have hS : 0 ≤ C₁ * Real.sqrt C₀ := mul_nonneg hC₁ (Real.sqrt_nonneg _)
  calc N ≤ C₁ * D ^ (1 / 2 : ℝ) * Real.sqrt U := by rw [← hUh]; exact hN
    _ ≤ C₁ * (Real.sqrt C₀ * (Real.sqrt V + Real.sqrt W)) * Real.sqrt U := by
        gcongr
    _ = (C₁ * Real.sqrt C₀) * (Real.sqrt V * Real.sqrt U + Real.sqrt W * Real.sqrt U) := by ring
    _ ≤ (C₁ * Real.sqrt C₀) * ((V + U) / 2 + U ^ (1 / (2 - γ))) := by
        rw [hWU]; gcongr
    _ ≤ (C₁ * Real.sqrt C₀) * (2 * (1 + V + U ^ (1 / (2 - γ)))) := by
        gcongr
        have : 0 ≤ U ^ (1 / (2 - γ)) := by positivity
        linarith
    _ = 2 * C₁ * Real.sqrt C₀ * (1 + V + U ^ (1 / (2 - γ))) := by ring

/-- **Theorem 3.23** (printed p. 32) in the exponent the book states: for `U ≥ 1` the sharp bound
of `gradient_bound_of_absorption` implies `N ≤ C (1 + V + U ^ (2 / (2 - γ)))`. -/
theorem gradient_bound_of_absorption' {C₀ C₁ γ D N V U : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hU1 : 1 ≤ U)
    (hD : D ≤ C₀ * (V + U ^ (γ / (2 - γ)))) (hN : N ≤ C₁ * D ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) :
    N ≤ 2 * C₁ * Real.sqrt C₀ * (1 + V + U ^ (2 / (2 - γ))) := by
  have h := gradient_bound_of_absorption hC₀ hC₁ hγ1 hγ2 hV hU hD hN
  have h2γ : 0 < 2 - γ := by linarith
  have hle : U ^ (1 / (2 - γ)) ≤ U ^ (2 / (2 - γ)) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by gcongr; norm_num)
  have hS : 0 ≤ 2 * C₁ * Real.sqrt C₀ := by positivity
  calc N ≤ _ := h
    _ ≤ _ := by gcongr

end AnalysisBase.Lp
