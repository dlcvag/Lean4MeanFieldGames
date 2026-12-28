/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.GrowthBounds

/-!
# Pointwise Young estimates for the basic estimates

The paper's Step 1 of `prop:uinitial.and.m.bound` (`main.tex` lines 1641–1667) bounds the
integrands of `basic-equality` below by "Young's inequality ... choosing `δ` sufficiently small".
Here these absorptions are done pointwise, for real parameters, with explicit existence of the
constants:

* `rpow_le_eps`: `x^e ≤ θ x^r + c` for `0 < e < r`;
* `pointwise_energy`: the lower bound on `m(D_pH·p - H) - m D_pH·q` of `first-estimate-crude`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.GomesUcer2026

noncomputable section

/-- `x^e ≤ θ x^r + c` for `0 < e < r`. -/
theorem rpow_le_eps {e r : ℝ} (he : 0 < e) (her : e < r) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x ^ e ≤ θ * x ^ r + c := by
  have hq : 1 < r / e := (one_lt_div he).2 her
  have hpq : (r / e).HolderConjugate (r / e).conjExponent :=
    Real.HolderConjugate.conjExponent hq
  obtain ⟨c, hc, h⟩ := young_eps (p := (r / e).conjExponent) (q := r / e) hpq.symm hθ
  refine ⟨c, hc, fun x hx => ?_⟩
  have h1 := h 1 (x ^ e) zero_le_one (Real.rpow_nonneg hx e)
  rw [one_mul, ← Real.rpow_mul hx, Real.one_rpow, mul_one] at h1
  have e2 : e * (r / e) = r := by field_simp
  rw [e2] at h1
  exact h1

/-- Young for the product `m V` with the conjugate pair `(β, β′)`. -/
theorem mul_le_eps_bp {β : ℝ} (hβ : 1 < β) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m W : ℝ, 0 ≤ m → 0 ≤ W → m * W ≤ θ * m ^ β + c * W ^ (β / (β - 1)) := by
  have hpq : β.HolderConjugate β.conjExponent := Real.HolderConjugate.conjExponent hβ
  obtain ⟨c, hc, h⟩ := young_eps (p := β.conjExponent) (q := β) hpq.symm hθ
  refine ⟨c, hc, fun m W hm hW => ?_⟩
  have := h W m hW hm
  rw [mul_comm m W]
  exact this

theorem exists_small {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : ∃ θ : ℝ, 0 < θ ∧ r * θ ≤ s :=
  ⟨s / r, div_pos hs hr, le_of_eq (by field_simp)⟩

theorem mul_rpow_self {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) : m * m ^ s = m ^ (1 + s) := by
  rcases hm.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hs.ne', Real.zero_rpow (by linarith)]; simp
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The lower bound on `Y - Z` of `first-estimate-crude`, absorbed by Young's inequality.

`Y` stands for `m (D_pH · p - H)` and `Z` for `m D_pH · D u_T`; `a = |p|`. -/
theorem pointwise_energy {α β c₁ c₂ K : ℝ} (hα : 1 < α) (hβ : 1 < β) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hK : 0 ≤ K) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ m a V Y Z : ℝ, 0 ≤ m → 0 ≤ a → 1 ≤ V →
      m * a ^ α / c₁ + m ^ β / c₁ - c₁ * (m * V) ≤ Y →
      Z ≤ K * c₂ * (m * (a ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α))) →
      (m * a ^ α + m ^ β) / C₃ - C₃ * (V ^ (β / (β - 1)) + 1) ≤ Y - Z := by
  have hκ0 : 0 < K * c₂ + 1 := by positivity
  set κ : ℝ := K * c₂ + 1 with hκ
  have hκK : K * c₂ ≤ κ := by linarith
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hs0 : 0 < (α - 1) / α * (β - 1) := by positivity
  have hs1 : (α - 1) / α < 1 := by rw [div_lt_one hα0]; linarith
  have hc1i : 0 < 1 / (4 * c₁) := by positivity
  have hc1j : 0 < 1 / (2 * c₁) := by positivity
  have hc1k : 0 < 1 / (8 * c₁) := by positivity
  obtain ⟨θV, hθV, hθV'⟩ := exists_small hc₁ hc1i
  obtain ⟨θA, hθA, hθA'⟩ := exists_small hκ0 hc1j
  obtain ⟨θB, hθB, hθB'⟩ := exists_small hκ0 hc1k
  obtain ⟨θW, hθW, hθW'⟩ := exists_small hκ0 hc1k
  obtain ⟨cV, hcV, hV⟩ := mul_le_eps_bp hβ hθV
  obtain ⟨cA, hcA, hA⟩ := rpow_le_eps (e := α - 1) (r := α) hα1 (by linarith) hθA
  obtain ⟨cB, hcB, hB⟩ := rpow_le_eps (e := 1 + (α - 1) / α * (β - 1)) (r := β)
    (by linarith) (by nlinarith) hθB
  obtain ⟨cW, hcW, hW⟩ := mul_le_eps_bp hβ hθW
  obtain ⟨θM, hθM, hθM'⟩ := exists_small (mul_pos hκ0 hcA) hc1k
  obtain ⟨cM, hcM, hM⟩ := rpow_le_eps (e := 1) (r := β) one_pos hβ hθM
  refine ⟨4 * c₁ + c₁ * cV + κ * cW + κ * (cA * cM + cB), by positivity,
    fun m a V Y Z hm ha hV1 hY hZ => ?_⟩
  set P := m * a ^ α with hP
  set X := m ^ β with hX
  set Vb := V ^ (β / (β - 1)) with hVb
  have hP0 : 0 ≤ P := mul_nonneg hm (Real.rpow_nonneg ha _)
  have hX0 : 0 ≤ X := Real.rpow_nonneg hm _
  have hVb0 : 0 ≤ Vb := Real.rpow_nonneg (by linarith) _
  have hV0 : 0 ≤ V := by linarith
  -- the four Young bounds
  have e1 : m * a ^ (α - 1) ≤ θA * P + cA * m := by
    have := mul_le_mul_of_nonneg_left (hA a ha) hm
    rw [hP]; linarith
  have e2 : m * m ^ ((α - 1) / α * (β - 1)) ≤ θB * X + cB := by
    rw [mul_rpow_self hm hs0]; exact hB m hm
  have e3 : m * V ^ ((α - 1) / α) ≤ θW * X + cW * Vb := by
    have h1 := hW m (V ^ ((α - 1) / α)) hm (Real.rpow_nonneg hV0 _)
    rw [← Real.rpow_mul hV0] at h1
    have h2 : V ^ ((α - 1) / α * (β / (β - 1))) ≤ V ^ (β / (β - 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      have : 0 < β / (β - 1) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hcW.le
    rw [mul_comm m]
    linarith
  have e4 : m ≤ θM * X + cM := by
    have := hM m hm
    rwa [Real.rpow_one] at this
  have e5 : m * V ≤ θV * X + cV * Vb := by
    have := hV m V hm hV0
    exact this
  -- combine
  have hsum : 0 ≤ m * (a ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) := by
    positivity
  have hZ' : Z ≤ κ * (m * (a ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α))) :=
    hZ.trans (mul_le_mul_of_nonneg_right hκK hsum)
  have hexp : m * (a ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) =
      m * a ^ (α - 1) + m * m ^ ((α - 1) / α * (β - 1)) + m * V ^ ((α - 1) / α) := by ring
  rw [hexp] at hZ'
  have f1 := mul_le_mul_of_nonneg_left e1 hκ0.le
  have f2 := mul_le_mul_of_nonneg_left e2 hκ0.le
  have f3 := mul_le_mul_of_nonneg_left e3 hκ0.le
  have f4 := mul_le_mul_of_nonneg_left e4 (mul_pos hκ0 hcA).le
  have f5 := mul_le_mul_of_nonneg_left e5 hc₁.le
  have g1 := mul_le_mul_of_nonneg_right hθA' hP0
  have g2 := mul_le_mul_of_nonneg_right hθB' hX0
  have g3 := mul_le_mul_of_nonneg_right hθW' hX0
  have g4 := mul_le_mul_of_nonneg_right hθM' hX0
  have g5 := mul_le_mul_of_nonneg_right hθV' hX0
  have hCpos : 0 < 4 * c₁ + c₁ * cV + κ * cW + κ * (cA * cM + cB) := by positivity
  set C₃ := 4 * c₁ + c₁ * cV + κ * cW + κ * (cA * cM + cB) with hC₃
  have q1 := mul_pos hc₁ hcV
  have q2 := mul_pos hκ0 hcW
  have q3 := mul_pos hκ0 (add_pos (mul_pos hcA hcM) hcB)
  have hc3 : 4 * c₁ ≤ C₃ := by linarith
  have hdiv : (P + X) / C₃ ≤ (P + X) / (4 * c₁) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hc3
  have hKV : c₁ * cV + κ * cW ≤ C₃ := by linarith
  have hKc : κ * (cA * cM + cB) ≤ C₃ := by linarith
  have hVb1 : (c₁ * cV + κ * cW) * Vb ≤ C₃ * Vb := mul_le_mul_of_nonneg_right hKV hVb0
  have hpp : (P + X) / (4 * c₁) = (P + X) * (1 / (4 * c₁)) := by ring
  have hlow : (P + X) / (4 * c₁) ≤ P * (1 / (2 * c₁)) + X * (3 / (8 * c₁)) := by
    rw [hpp]
    have a1 : P * (1 / (4 * c₁)) ≤ P * (1 / (2 * c₁)) := by
      refine mul_le_mul_of_nonneg_left ?_ hP0
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have a2 : X * (1 / (4 * c₁)) ≤ X * (3 / (8 * c₁)) := by
      refine mul_le_mul_of_nonneg_left ?_ hX0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have : (P + X) * (1 / (4 * c₁)) = P * (1 / (4 * c₁)) + X * (1 / (4 * c₁)) := by ring
    linarith
  have hmain : P * (1 / (2 * c₁)) + X * (3 / (8 * c₁)) - (c₁ * cV + κ * cW) * Vb -
      κ * (cA * cM + cB) ≤ Y - Z := by
    have hPc : P / c₁ = P * (1 / c₁) := by ring
    have hXc : X / c₁ = X * (1 / c₁) := by ring
    have hc : 1 / c₁ = 1 / (2 * c₁) + 1 / (2 * c₁) := by field_simp; ring
    have hc' : 1 / c₁ = 3 / (8 * c₁) + 1 / (4 * c₁) + 3 / (8 * c₁) := by field_simp; ring
    have k1 : P * (1 / c₁) = P * (1 / (2 * c₁)) + P * (1 / (2 * c₁)) := by rw [hc]; ring
    have k2 : X * (1 / c₁) = X * (3 / (8 * c₁)) + X * (1 / (4 * c₁)) + X * (3 / (8 * c₁)) := by
      rw [hc']; ring
    have hZ2 : Z ≤ κ * θA * P + κ * cA * m + κ * θB * X + κ * cB + κ * θW * X + κ * cW * Vb := by
      linarith [hZ', f1, f2, f3]
    have hZ3 : Z ≤ κ * θA * P + κ * θB * X + κ * θW * X + κ * cA * θM * X + κ * cA * cM +
        κ * cB + κ * cW * Vb := by
      linarith [hZ2, f4]
    have hY2 : P * (1 / c₁) + X * (1 / c₁) - c₁ * θV * X - c₁ * cV * Vb ≤ Y := by
      linarith [hY, f5, hPc, hXc]
    have k3 : X * (3 / (8 * c₁)) = 3 * (X * (1 / (8 * c₁))) := by ring
    linarith [hZ3, hY2, g1, g2, g3, g4, g5, k1, k2, k3]
  linarith [hmain, hlow, hKc, hVb1, hdiv]

section Regularizer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem rpow_sub_two_mul_sq {γ : ℝ} (x : ℝ) (hγ : 0 < γ) :
    |x| ^ (γ - 2) * x * x = |x| ^ γ := by
  rcases eq_or_ne x 0 with h | h
  · simp [h, Real.zero_rpow hγ.ne']
  · have h1 : x * x = |x| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]; ring
    rw [mul_assoc, h1, ← Real.rpow_add (abs_pos.2 h)]
    congr 1; ring

theorem inner_rpow_self {γ : ℝ} (p : F) (hγ : 0 < γ) :
    inner ℝ (‖p‖ ^ (γ - 2) • p) p = ‖p‖ ^ γ := by
  rcases eq_or_ne p 0 with h | h
  · simp [h, Real.zero_rpow hγ.ne']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : ‖p‖ ^ 2 = ‖p‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
    rw [h1, ← Real.rpow_add (norm_pos_iff.2 h)]
    congr 1; ring

theorem abs_inner_rpow_le {γ : ℝ} (hγ : 1 < γ) (p q : F) :
    |inner ℝ (‖p‖ ^ (γ - 2) • p) q| ≤ ‖p‖ ^ (γ - 1) * ‖q‖ := by
  rcases eq_or_ne p 0 with h | h
  · simp [h, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
  · rw [real_inner_smul_left, abs_mul]
    have h0 : 0 < ‖p‖ := norm_pos_iff.2 h
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    calc ‖p‖ ^ (γ - 2) * |inner ℝ p q| ≤ ‖p‖ ^ (γ - 2) * (‖p‖ * ‖q‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.rpow_nonneg h0.le _)
      _ = ‖p‖ ^ (γ - 1) * ‖q‖ := by
        rw [← mul_assoc, ← Real.rpow_add_one h0.ne']
        congr 2; ring

end Regularizer

end

end Papers.GomesUcer2026
