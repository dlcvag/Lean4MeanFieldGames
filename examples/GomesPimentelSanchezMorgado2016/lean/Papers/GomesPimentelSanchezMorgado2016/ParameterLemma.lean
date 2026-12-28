/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # The parameter lemma of the superquadratic paper

Lemma 7.2 of Gomes–Pimentel–Sánchez-Morgado, *Time-Dependent Mean-Field Games in the
Superquadratic Case* (2016). The proof follows the paper's: with `M = 1 + μ` and
`w = α (d M - 2)`, it is enough to find `θ, θ' > 1` and `υ, υ'` with the paper's conditions

* (I) `(θ + υ - θ υ) w < M θ`, and
* (II) `(υ + υ') w < 2 - M`,

and then to take `β₀ = d M lam / (d M - 2)` with `lam < 1` close to `1`
(`exists_of_conditions`). The paper finds `θ, υ, υ'` in three cases: `w ≤ 2 - M`,
`2 - M < w ≤ M` and `M < w < 2`.

The target is `Challenges.Papers.GomesPimentelSanchezMorgado2016.ParameterLemma`. The only change
from the paper's statement is the hypothesis `0 < α`, which the paper leaves to its
assumption on the coupling.
-/

set_option autoImplicit false
noncomputable section

namespace Papers.GomesPimentelSanchezMorgado2016.ParameterLemma

/-- The second term of the exponent in (38) is at most `d υ / 2`, because `d (θ - 1) + 2 ≤ d θ`. -/
private lemma term_le {d θ υ : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hυ : 0 ≤ υ) :
    (d * (θ - 1) + 2) / 2 * υ / θ ≤ d * υ / 2 := by
  have hθ0 : 0 < θ := by linarith
  rw [div_le_iff₀ hθ0]
  nlinarith [mul_nonneg hυ (by linarith : (0:ℝ) ≤ d - 2)]

/-- The paper's reduction: conditions (I) and (II) give the lemma, with `lam` close to `1`.
Here `M = 1 + μ`, so `1 - μ = 2 - M`. -/
private lemma exists_of_conditions {d M α θ θ' υ υ' : ℝ} (hd : 2 < d) (hM1 : 1 ≤ M)
    (hM2 : M < 2) (hα : 0 < α) (hw : α * (d * M - 2) < 2) (hθ : 1 < θ) (hθ' : 1 < θ')
    (hυ0 : 0 ≤ υ) (hυ1 : υ ≤ 1) (hυ'0 : 0 ≤ υ') (hυ'1 : υ' ≤ 1)
    (hI : (θ + υ - θ * υ) * (α * (d * M - 2)) < M * θ)
    (hII : (υ + υ') * (α * (d * M - 2)) < 2 - M) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ β₀ < d * M / (d * M - 2) ∧
      d < θ * β₀ / (θ + υ - θ * υ) / α ∧
      d / 2 < θ' * β₀ / (θ' + υ' - θ' * υ') / α ∧
      2 * M * α / ((2 - M) * β₀)
        * ((d * (θ - 1) + 2) / 2 * υ / θ + (d * (θ' - 1) + 2) / 2 * υ' / θ') < 1 := by
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have h2M : 0 < 2 - M := by linarith
  have hθ0 : 0 < θ := by linarith
  have hθ'0 : 0 < θ' := by linarith
  have hK : 0 < d * M - 2 := by nlinarith
  have hdM : 0 < d * M := mul_pos hd0 hM0
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = α * (d * M - 2) := ⟨_, rfl⟩
  rw [← hwdef] at hw hI hII
  have hw0 : 0 < w := by rw [hwdef]; exact mul_pos hα hK
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = θ + υ - θ * υ := ⟨_, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S' : ℝ, S' = θ' + υ' - θ' * υ' := ⟨_, rfl⟩
  rw [← hSdef] at hI ⊢
  rw [← hS'def]
  have hS : 0 < S := by rw [hSdef]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - υ) hθ0.le]
  have hS' : 0 < S' := by
    rw [hS'def]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - υ') hθ'0.le]
  have hS'le : S' ≤ θ' := by
    rw [hS'def]; nlinarith [mul_nonneg hυ'0 (by linarith : (0:ℝ) ≤ θ' - 1)]
  -- the two terms of the exponent
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ,
      E = (d * (θ - 1) + 2) / 2 * υ / θ + (d * (θ' - 1) + 2) / 2 * υ' / θ' := ⟨_, rfl⟩
  rw [← hEdef]
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    have h1 : 0 ≤ (d * (θ - 1) + 2) / 2 * υ / θ :=
      div_nonneg (mul_nonneg (by nlinarith) hυ0) hθ0.le
    have h2 : 0 ≤ (d * (θ' - 1) + 2) / 2 * υ' / θ' :=
      div_nonneg (mul_nonneg (by nlinarith) hυ'0) hθ'0.le
    linarith
  have hEle : 2 * E ≤ d * (υ + υ') := by
    rw [hEdef]; linarith [term_le hd hθ hυ0, term_le hd hθ' hυ'0]
  -- the four lower bounds on `lam`, each less than `1`
  have hb1 : (d * M - 2) / (d * M) < 1 := by rw [div_lt_one hdM]; linarith
  have hb2 : S * w / (θ * M) < 1 := by
    rw [div_lt_one (mul_pos hθ0 hM0)]; linarith
  have hb3 : S' * w / (2 * θ' * M) < 1 := by
    rw [div_lt_one (mul_pos (mul_pos two_pos hθ'0) hM0)]
    nlinarith [mul_le_mul_of_nonneg_right hS'le hw0.le, mul_pos hθ'0 hM0,
      mul_lt_mul_of_pos_left hw hθ'0]
  have hb4 : 2 * E * w / ((2 - M) * d) < 1 := by
    rw [div_lt_one (mul_pos h2M hd0)]
    nlinarith [mul_le_mul_of_nonneg_right hEle hw0.le, mul_lt_mul_of_pos_left hII hd0]
  obtain ⟨lam, hlo, hlam1⟩ :=
    exists_between (max_lt (max_lt (max_lt hb1 hb2) hb3) hb4)
  have h1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hlo
  have h2 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hlo
  have h3 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlo
  have h4 := lt_of_le_of_lt (le_max_right _ _) hlo
  rw [div_lt_iff₀ hdM] at h1
  rw [div_lt_iff₀ (mul_pos hθ0 hM0)] at h2
  rw [div_lt_iff₀ (mul_pos (mul_pos two_pos hθ'0) hM0)] at h3
  rw [div_lt_iff₀ (mul_pos h2M hd0)] at h4
  have hlam0 : 0 < lam := by
    have : 0 < lam * (d * M) := by linarith
    exact (mul_pos_iff_of_pos_right hdM).mp this
  obtain ⟨β₀, hβdef⟩ : ∃ β₀ : ℝ, β₀ = d * M * lam / (d * M - 2) := ⟨_, rfl⟩
  have hβm : β₀ * (d * M - 2) = d * M * lam := by
    rw [hβdef]; exact div_mul_cancel₀ _ hK.ne'
  have hβ0 : 0 < β₀ := by rw [hβdef]; exact div_pos (mul_pos hdM hlam0) hK
  refine ⟨β₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβdef, le_div_iff₀ hK]; linarith
  · rw [hβdef, div_lt_div_iff_of_pos_right hK]; nlinarith
  · -- `p > d`: `S w < θ M lam`
    rw [lt_div_iff₀ hα, lt_div_iff₀ hS]
    have : d * α * S * (d * M - 2) < θ * β₀ * (d * M - 2) := by
      have e1 : d * α * S * (d * M - 2) = d * (S * w) := by rw [hwdef]; ring
      have e2 : θ * β₀ * (d * M - 2) = d * (lam * (θ * M)) := by
        rw [mul_assoc, hβm]; ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_left h2 hd0
    exact lt_of_mul_lt_mul_right this hK.le
  · -- `p' > d/2`: `S' w < 2 θ' M lam`
    rw [lt_div_iff₀ hα, lt_div_iff₀ hS']
    have : d / 2 * α * S' * (d * M - 2) < θ' * β₀ * (d * M - 2) := by
      have e1 : d / 2 * α * S' * (d * M - 2) = d / 2 * (S' * w) := by rw [hwdef]; ring
      have e2 : θ' * β₀ * (d * M - 2) = d / 2 * (lam * (2 * θ' * M)) := by
        rw [mul_assoc, hβm]; ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_left h3 (by linarith)
    exact lt_of_mul_lt_mul_right this hK.le
  · -- the exponent: `2 w E < (2 - M) d lam`
    rw [div_mul_eq_mul_div, div_lt_one (mul_pos h2M hβ0)]
    have : 2 * M * α * E * (d * M - 2) < (2 - M) * β₀ * (d * M - 2) := by
      have e1 : 2 * M * α * E * (d * M - 2) = M * (2 * E * w) := by rw [hwdef]; ring
      have e2 : (2 - M) * β₀ * (d * M - 2) = M * (lam * ((2 - M) * d)) := by
        rw [mul_assoc, hβm]; ring
      rw [e1, e2]; exact mul_lt_mul_of_pos_left h4 hM0
    exact lt_of_mul_lt_mul_right this hK.le

end Papers.GomesPimentelSanchezMorgado2016.ParameterLemma

namespace SuperquadraticMFGParameters.Theorems

open Papers.GomesPimentelSanchezMorgado2016.ParameterLemma

/-- **Lemma 7.2.** Below the exponent `2 / (d (1 + μ) - 2)`, the parameters of Section 7 of the
paper can be chosen. Here `r_θ = (d (θ - 1) + 2) / 2` is the paper's (7), and
`p_{υ,θ} = θ β₀ / (θ + υ - θ υ) / α` is its (8). -/
theorem exists_parameters {d μ α : ℝ} (hd : 2 < d) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hα₀ : 0 < α) (hα : α < 2 / (d * (1 + μ) - 2)) :
    ∃ β₀ θ θ' υ υ' : ℝ,
      1 ≤ β₀ ∧ β₀ < d * (1 + μ) / (d * (1 + μ) - 2) ∧
      1 < θ ∧ 1 < θ' ∧ 0 ≤ υ ∧ υ ≤ 1 ∧ 0 ≤ υ' ∧ υ' ≤ 1 ∧
      d < θ * β₀ / (θ + υ - θ * υ) / α ∧
      d / 2 < θ' * β₀ / (θ' + υ' - θ' * υ') / α ∧
      2 * (1 + μ) * α / ((1 - μ) * β₀)
          * ((d * (θ - 1) + 2) / 2 * υ / θ + (d * (θ' - 1) + 2) / 2 * υ' / θ') < 1 := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + μ := ⟨_, rfl⟩
  have hμ : 1 - μ = 2 - M := by rw [hMdef]; ring
  rw [← hMdef] at hα ⊢
  rw [hμ]
  have hM1 : 1 ≤ M := by linarith
  have hM2 : M < 2 := by linarith
  have hK : 0 < d * M - 2 := by nlinarith
  rw [lt_div_iff₀ hK] at hα
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = α * (d * M - 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact mul_pos hα₀ hK
  have hw2 : w < 2 := by rw [hwdef]; exact hα
  -- it is enough to give `θ, θ', υ, υ'` with (I) and (II)
  suffices h : ∃ θ θ' υ υ' : ℝ, 1 < θ ∧ 1 < θ' ∧ 0 ≤ υ ∧ υ ≤ 1 ∧ 0 ≤ υ' ∧ υ' ≤ 1 ∧
      (θ + υ - θ * υ) * w < M * θ ∧ (υ + υ') * w < 2 - M by
    obtain ⟨θ, θ', υ, υ', hθ, hθ', hυ0, hυ1, hυ'0, hυ'1, hI, hII⟩ := h
    rw [hwdef] at hI hII
    obtain ⟨β₀, hb1, hb2, hp, hp', hexp⟩ :=
      exists_of_conditions hd hM1 hM2 hα₀ hα hθ hθ' hυ0 hυ1 hυ'0 hυ'1 hI hII
    exact ⟨β₀, θ, θ', υ, υ', hb1, hb2, hθ, hθ', hυ0, hυ1, hυ'0, hυ'1, hp, hp', hexp⟩
  rcases le_or_gt w (2 - M) with hc1 | hc1
  · -- Case I: `w ≤ 2 - M`
    refine ⟨2, 2, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · rcases le_or_gt w M with hc2 | hc2
    · -- Case II: `2 - M < w ≤ M`
      have hυw : (2 - M) / (2 * w) * w = (2 - M) / 2 := by field_simp
      have hυ'w : (2 - M) / (4 * w) * w = (2 - M) / 4 := by field_simp
      refine ⟨2, 2, (2 - M) / (2 * w), (2 - M) / (4 * w), by norm_num, by norm_num,
        div_nonneg (by linarith) (by linarith), ?_, div_nonneg (by linarith) (by linarith),
        ?_, ?_, ?_⟩
      · rw [div_le_one (by linarith)]; linarith
      · rw [div_le_one (by linarith)]; linarith
      · have e : (2 + (2 - M) / (2 * w) - 2 * ((2 - M) / (2 * w))) * w
            = 2 * w - (2 - M) / (2 * w) * w := by ring
        rw [e, hυw]; linarith
      · rw [add_mul, hυw, hυ'w]; linarith
    · -- Case III: `M < w < 2`
      have h2w : 0 < 2 - w := by linarith
      have hn : 0 < w + 2 - 2 * M := by linarith
      obtain ⟨υ, hυdef⟩ : ∃ υ : ℝ, υ = (w + 2 - 2 * M) / (2 * w) := ⟨_, rfl⟩
      obtain ⟨υ', hυ'def⟩ : ∃ υ' : ℝ, υ' = (2 - w) / (4 * w) := ⟨_, rfl⟩
      obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 1 + (w + 2 - 2 * M) / (2 - w) := ⟨_, rfl⟩
      have hυw : υ * w = (w + 2 - 2 * M) / 2 := by rw [hυdef]; field_simp
      have hυ'w : υ' * w = (2 - w) / 4 := by rw [hυ'def]; field_simp
      have hθm : (θ - 1) * (2 - w) = w + 2 - 2 * M := by
        rw [hθdef, add_sub_cancel_left]; exact div_mul_cancel₀ _ h2w.ne'
      refine ⟨θ, 2, υ, υ', ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hθdef]; linarith [div_pos hn h2w]
      · rw [hυdef]; exact div_nonneg hn.le (by linarith)
      · rw [hυdef, div_le_one (by linarith)]; linarith
      · rw [hυ'def]; exact div_nonneg h2w.le (by linarith)
      · rw [hυ'def, div_le_one (by linarith)]; linarith
      · -- `M θ - (θ + υ - θ υ) w = θ (M - w + υ w) - υ w = (2 - w) / 2`
        have e : (θ + υ - θ * υ) * w = θ * w + υ * w - θ * (υ * w) := by ring
        rw [e, hυw]; nlinarith
      · rw [add_mul, hυw, hυ'w]; linarith

end SuperquadraticMFGParameters.Theorems
