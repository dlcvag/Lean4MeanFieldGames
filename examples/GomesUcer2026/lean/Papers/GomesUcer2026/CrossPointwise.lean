/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicPointwise

/-!
# Pointwise Young inequalities for `cross-estimate`

The paper's `crude-estimate.epsi-delta-shifted` (`main.tex` 1939) is turned into
`estimate.epsi-delta-shifted` (1943) by Young's inequality "to absorb the terms involving
`|Du_ε^{[s,y]}|` multiplied by `C m_δ` into the left-hand side" and "again to the remaining
terms". The pointwise inequalities used in these two applications are collected here;
`CrossEstimate.lean` integrates them term by term.

* `cross_young`: `M (a^(α-1) + M^((α-1)(β-1)/α) + V^((α-1)/α)) (P + q) ≤ θ M P^α + c (M a^α +
  M^β + V^β′ + 1)`, the `m_δ`-weighted `G`-term, with `P = |Du_ε^{[s,y]}|`, `a = |Du_δ|`;
* `reg_young`: `x^(γ-1) y ≤ x^γ + y^γ`, the `ε`-terms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.GomesUcer2026

noncomputable section

theorem rpow_rpow_conj {x r s α : ℝ} (hx : 0 ≤ x) (hα : 1 < α) (hr : r * (α / (α - 1)) = s) :
    (x ^ r) ^ (α / (α - 1)) = x ^ s := by
  rw [← Real.rpow_mul hx, hr]

/-- The `m_δ`-weighted growth term of `crude-estimate.epsi-delta-shifted`, after Young's
inequality (`main.tex` 1941–1943). -/
theorem cross_young {α β K : ℝ} (hα : 1 < α) (hβ : 1 < β) (hK : 0 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ M a P V q : ℝ, 0 ≤ M → 0 ≤ a → 0 ≤ P → 1 ≤ V → 0 ≤ q → q ≤ K →
      M * (a ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) * (P + q) ≤
        θ * (M * P ^ α) + c * (M * a ^ α + M ^ β + V ^ (β / (β - 1)) + 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hs0 : 0 < (α - 1) / α * (β - 1) := by positivity
  have hs1 : (α - 1) / α < 1 := by rw [div_lt_one hα0]; linarith
  have hpq : (α / (α - 1)).HolderConjugate α := (Real.HolderConjugate.conjExponent hα).symm
  have hθ3 : 0 < θ / 3 := by positivity
  obtain ⟨c1, hc1, hY⟩ := young_eps hpq hθ3
  obtain ⟨cV, hcV, hV⟩ := mul_le_eps_bp hβ one_pos
  obtain ⟨cA, hcA, hA⟩ := rpow_le_eps (e := α - 1) (r := α) hα1 (by linarith) one_pos
  obtain ⟨cB, hcB, hB⟩ := rpow_le_eps (e := 1 + (α - 1) / α * (β - 1)) (r := β)
    (by linarith) (by nlinarith) one_pos
  obtain ⟨cM, hcM, hM⟩ := rpow_le_eps (e := 1) (r := β) one_pos hβ one_pos
  -- constants
  have hKcA : 0 ≤ K * cA := by positivity
  have hc1cV : 0 ≤ c1 * cV := by positivity
  have hKcV : 0 ≤ K * cV := by positivity
  have hKcB : 0 ≤ K * cB := by positivity
  have hKcAcM : 0 ≤ K * cA * cM := by positivity
  set c : ℝ := (c1 + K) + (2 * c1 + 2 * K + K * cA) + (c1 * cV + K * cV) +
    (K * cB + K * cA * cM) + 1 with hc
  refine ⟨c, by positivity, fun M a P V q hM0 ha hP hV1 hq0 hqK => ?_⟩
  have hV0 : 0 ≤ V := by linarith
  have hX1 : 0 ≤ a ^ (α - 1) := Real.rpow_nonneg ha _
  have hX2 : 0 ≤ M ^ ((α - 1) / α * (β - 1)) := Real.rpow_nonneg hM0 _
  have hX3 : 0 ≤ V ^ ((α - 1) / α) := Real.rpow_nonneg hV0 _
  have hMa : 0 ≤ M * a ^ α := mul_nonneg hM0 (Real.rpow_nonneg ha _)
  have hMβ : 0 ≤ M ^ β := Real.rpow_nonneg hM0 _
  have hVb : 0 ≤ V ^ (β / (β - 1)) := Real.rpow_nonneg hV0 _
  -- the `P`-part
  have p1 := hY (a ^ (α - 1)) P hX1 hP
  have p2 := hY (M ^ ((α - 1) / α * (β - 1))) P hX2 hP
  have p3 := hY (V ^ ((α - 1) / α)) P hX3 hP
  rw [rpow_rpow_conj ha hα (by field_simp)] at p1
  rw [rpow_rpow_conj hM0 hα (s := β - 1) (by field_simp)] at p2
  rw [rpow_rpow_conj hV0 hα (s := 1) (by field_simp), Real.rpow_one] at p3
  have q1 := mul_le_mul_of_nonneg_left p1 hM0
  have q2 := mul_le_mul_of_nonneg_left p2 hM0
  have q3 := mul_le_mul_of_nonneg_left p3 hM0
  have eMβ : M * M ^ (β - 1) = M ^ β := by
    rw [mul_rpow_self hM0 hβ1]; congr 1; ring
  have eMV : M * V ≤ 1 * M ^ β + cV * V ^ (β / (β - 1)) := hV M V hM0 hV0
  -- the `q`-part
  have r1 : M * a ^ (α - 1) ≤ M * a ^ α + cA * M := by
    have := mul_le_mul_of_nonneg_left (hA a ha) hM0
    linarith
  have r2 : M * M ^ ((α - 1) / α * (β - 1)) ≤ M ^ β + cB := by
    rw [mul_rpow_self hM0 hs0]; have := hB M hM0; linarith
  have r3 : M * V ^ ((α - 1) / α) ≤ 1 * M ^ β + cV * V ^ (β / (β - 1)) := by
    have h1 := hV M (V ^ ((α - 1) / α)) hM0 hX3
    rw [← Real.rpow_mul hV0] at h1
    have h2 : V ^ ((α - 1) / α * (β / (β - 1))) ≤ V ^ (β / (β - 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      have : 0 < β / (β - 1) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hcV.le
    rw [mul_comm M]
    linarith
  have r4 : M ≤ M ^ β + cM := by
    have := hM M hM0; rw [Real.rpow_one] at this; linarith
  have hexp : M * (a ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) * (P + q) =
      (M * a ^ (α - 1) * P + M * M ^ ((α - 1) / α * (β - 1)) * P + M * V ^ ((α - 1) / α) * P) +
      (M * a ^ (α - 1) + M * M ^ ((α - 1) / α * (β - 1)) + M * V ^ ((α - 1) / α)) * q := by
    ring
  rw [hexp]
  have hq1 : (M * a ^ (α - 1) + M * M ^ ((α - 1) / α * (β - 1)) + M * V ^ ((α - 1) / α)) * q ≤
      (M * a ^ (α - 1) + M * M ^ ((α - 1) / α * (β - 1)) + M * V ^ ((α - 1) / α)) * K :=
    mul_le_mul_of_nonneg_left hqK (by positivity)
  have hnn : 0 ≤ M * V := mul_nonneg hM0 hV0
  have hPpart : M * a ^ (α - 1) * P + M * M ^ ((α - 1) / α * (β - 1)) * P +
      M * V ^ ((α - 1) / α) * P ≤ θ * (M * P ^ α) + c1 * (M * a ^ α) + c1 * M ^ β +
        c1 * (1 * M ^ β + cV * V ^ (β / (β - 1))) := by
    have e1 : M * (a ^ (α - 1) * P) = M * a ^ (α - 1) * P := by ring
    have e2 : M * (M ^ ((α - 1) / α * (β - 1)) * P) = M * M ^ ((α - 1) / α * (β - 1)) * P := by
      ring
    have e3 : M * (V ^ ((α - 1) / α) * P) = M * V ^ ((α - 1) / α) * P := by ring
    have f1 : M * (a ^ (α - 1) * P) ≤ θ / 3 * (M * P ^ α) + c1 * (M * a ^ α) := by
      linarith [q1]
    have eMβ' : c1 * (M * M ^ (β - 1)) = c1 * M ^ β := by rw [eMβ]
    have f2 : M * (M ^ ((α - 1) / α * (β - 1)) * P) ≤ θ / 3 * (M * P ^ α) + c1 * M ^ β := by
      linarith [q2, eMβ']
    have f3 : M * (V ^ ((α - 1) / α) * P) ≤ θ / 3 * (M * P ^ α) + c1 * (M * V) := by
      linarith [q3]
    have f4 := mul_le_mul_of_nonneg_left eMV hc1.le
    rw [← e1, ← e2, ← e3]
    linarith [f1, f2, f3, f4]
  have hqpart : (M * a ^ (α - 1) + M * M ^ ((α - 1) / α * (β - 1)) + M * V ^ ((α - 1) / α)) * K ≤
      K * (M * a ^ α + cA * M + (M ^ β + cB) + (1 * M ^ β + cV * V ^ (β / (β - 1)))) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have hKM : K * (cA * M) ≤ K * (cA * (M ^ β + cM)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r4 hcA.le) hK
  -- collect
  have g1 : (c1 + K) * (M * a ^ α) ≤ c * (M * a ^ α) :=
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) hMa
  have g2 : (2 * c1 + 2 * K + K * cA) * M ^ β ≤ c * M ^ β :=
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) hMβ
  have g3 : (c1 * cV + K * cV) * V ^ (β / (β - 1)) ≤ c * V ^ (β / (β - 1)) :=
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) hVb
  have g4 : (K * cB + K * cA * cM) * 1 ≤ c * 1 :=
    mul_le_mul_of_nonneg_right (by rw [hc]; linarith) zero_le_one
  linarith [hPpart, hq1, hqpart, hKM, g1, g2, g3, g4]

theorem reg_young {γ : ℝ} (hγ : 1 < γ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (γ - 1) * y ≤ x ^ γ + y ^ γ := by
  have hpq : (γ / (γ - 1)).HolderConjugate γ := (Real.HolderConjugate.conjExponent hγ).symm
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (γ - 1)) hy hpq
  rw [rpow_rpow_conj hx hγ (s := γ) (by field_simp)] at h
  have hp1 : 1 < γ / (γ - 1) := hpq.lt
  have h1 : x ^ γ / (γ / (γ - 1)) ≤ x ^ γ :=
    div_le_self (Real.rpow_nonneg hx _) hp1.le
  have h2 : y ^ γ / γ ≤ y ^ γ := div_le_self (Real.rpow_nonneg hy _) hγ.le
  linarith

end

end Papers.GomesUcer2026
