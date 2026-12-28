/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicPointwise

/-!
# Young's inequality for the `G`-term of `first-estimate-crude`

The third line of `first-estimate-crude` (`main.tex` 1655–1660) is
`C ∫ m (|Du|^(α-1) + m^((α-1)(β-1)/α) + V^((α-1)/α)) |Du_T|`; the paper bounds it, term by term,
by `δ (m |Du|^α + m^β) + C_δ (V^β′ + 1)` (lines 1661–1665). `W3_young` is this bound, at the
level of the integrand.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.GomesUcer2026

noncomputable section

/-- Young's inequality for `m (a^(α-1) + m^((α-1)(β-1)/α) + V^((α-1)/α))`
(`main.tex` 1661–1665): with a small weight on `m a^α + m^β` and a constant times `V^β′ + 1`. -/
theorem W3_young {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ M a V : ℝ, 0 ≤ M → 0 ≤ a → 1 ≤ V →
      M * (a ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) ≤
        θ * (M * a ^ α + M ^ β) + c * (V ^ (β / (β - 1)) + 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hs0 : 0 < (α - 1) / α * (β - 1) := by positivity
  have hs1 : (α - 1) / α < 1 := by rw [div_lt_one hα0]; linarith
  have hθ3 : 0 < θ / 3 := by positivity
  obtain ⟨cA, hcA, hA⟩ := rpow_le_eps (e := α - 1) (r := α) hα1 (by linarith) hθ
  have hθM : 0 < θ / (3 * (cA + 1)) := by positivity
  obtain ⟨cM, hcM, hM⟩ := rpow_le_eps (e := 1) (r := β) one_pos hβ hθM
  obtain ⟨cB, hcB, hB⟩ := rpow_le_eps (e := 1 + (α - 1) / α * (β - 1)) (r := β)
    (by linarith) (by nlinarith) hθ3
  obtain ⟨cW, hcW, hW⟩ := mul_le_eps_bp hβ hθ3
  refine ⟨cA * cM + cB + cW, by positivity, fun M a V hM0 ha hV1 => ?_⟩
  have hV0 : 0 ≤ V := by linarith
  have hMβ : 0 ≤ M ^ β := Real.rpow_nonneg hM0 _
  have hMa : 0 ≤ M * a ^ α := mul_nonneg hM0 (Real.rpow_nonneg ha _)
  have hVb : 0 ≤ V ^ (β / (β - 1)) := Real.rpow_nonneg hV0 _
  have e1 : M * a ^ (α - 1) ≤ θ * (M * a ^ α) + cA * M := by
    have := mul_le_mul_of_nonneg_left (hA a ha) hM0
    linarith
  have e2 : M * M ^ ((α - 1) / α * (β - 1)) ≤ θ / 3 * M ^ β + cB := by
    rw [mul_rpow_self hM0 hs0]; exact hB M hM0
  have e3 : M * V ^ ((α - 1) / α) ≤ θ / 3 * M ^ β + cW * V ^ (β / (β - 1)) := by
    have h1 := hW M (V ^ ((α - 1) / α)) hM0 (Real.rpow_nonneg hV0 _)
    rw [← Real.rpow_mul hV0] at h1
    have h2 : V ^ ((α - 1) / α * (β / (β - 1))) ≤ V ^ (β / (β - 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      have : 0 < β / (β - 1) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hcW.le
    rw [mul_comm M]
    linarith
  have e4 : M ≤ θ / (3 * (cA + 1)) * M ^ β + cM := by
    have := hM M hM0; rwa [Real.rpow_one] at this
  have f4 := mul_le_mul_of_nonneg_left e4 hcA.le
  have hcθ : cA * (θ / (3 * (cA + 1))) ≤ θ / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have f5 : cA * (θ / (3 * (cA + 1)) * M ^ β) ≤ θ / 3 * M ^ β := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcθ hMβ
  have hexp : M * (a ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + V ^ ((α - 1) / α)) =
      M * a ^ (α - 1) + M * M ^ ((α - 1) / α * (β - 1)) + M * V ^ ((α - 1) / α) := by ring
  rw [hexp]
  have hcc : 0 ≤ cA * cM := by positivity
  have hq := mul_nonneg (add_nonneg hcc hcB.le) hVb
  linarith [e1, e2, e3, f4, f5, hq, hcW.le]

end

end Papers.GomesUcer2026
