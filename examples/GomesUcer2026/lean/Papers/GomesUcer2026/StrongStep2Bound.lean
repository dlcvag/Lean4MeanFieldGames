/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Meas
import Papers.GomesUcer2026.StrongDeviation
import AnalysisBase.BoundedVariation.HalfMollifierLq

/-!
# Step 2: the pointwise `L^q` estimate of `h^c`

Gomes and Üçer, `main.tex` 2558-2570 (`integrand-estimated-devH-bound`): with the constant
`c > 1` of `lem:deviation-bound` (`deviation_quadruple`) and `q = c/(c-1)`,
`|h^c(z'; z)|^q ≤ C (|Dυ(z')|^α + V(z) + V(z'))` for `t' < T`.

* `rpow_dev_le`, `sum_rpow_le`: the real inequalities (the exponent `(1 - 1/c) q = 1`, and the
  `α`-powers of a sum);
* `hcA_rpow_le`: the estimate for `hcA`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Real

/-- `|a| ≤ c δ S^{1-1/c}` gives `|a|^q ≤ (c δ)^q S` for `q = c/(c-1)`. -/
theorem rpow_dev_le {c a δ S : ℝ} (hc : 1 < c) (hδ : 0 ≤ δ) (hS : 0 ≤ S)
    (ha : |a| ≤ c * δ * S ^ (1 - 1 / c)) :
    |a| ^ (c / (c - 1)) ≤ (c * δ) ^ (c / (c - 1)) * S := by
  have hc1 : 0 < c - 1 := by linarith
  have hq : 0 ≤ c / (c - 1) := by positivity
  have hc0 : 0 < c := by linarith
  calc |a| ^ (c / (c - 1)) ≤ (c * δ * S ^ (1 - 1 / c)) ^ (c / (c - 1)) :=
        Real.rpow_le_rpow (abs_nonneg _) ha hq
    _ = (c * δ) ^ (c / (c - 1)) * (S ^ (1 - 1 / c)) ^ (c / (c - 1)) :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hS _)
    _ = (c * δ) ^ (c / (c - 1)) * S := by
        rw [← Real.rpow_mul hS]
        have : (1 - 1 / c) * (c / (c - 1)) = 1 := by field_simp
        rw [this, Real.rpow_one]

/-- `(x + B)^α ≤ 2^{α-1}(x^α + B^α)`, summed: the bound of `S`. -/
theorem sum_rpow_le {α : ℝ} (hα : 1 ≤ α) {x B L Vz Vz' n₁ n₂ : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hVz : 1 ≤ Vz) (hVz' : 0 ≤ Vz') (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hp₁ : n₁ ≤ x + B) (hp₂ : n₂ ≤ x + L) :
    n₁ ^ α + n₂ ^ α + Vz + Vz' ≤
      (2 ^ α + 2 ^ (α - 1) * (B ^ α + L ^ α) + 1) * (x ^ α + Vz + Vz') := by
  have h1 : n₁ ^ α ≤ 2 ^ (α - 1) * (x ^ α + B ^ α) :=
    (Real.rpow_le_rpow hn₁ hp₁ (by linarith)).trans
      (rpow_add_le_two_pow hα hx hB)
  have h2 : n₂ ^ α ≤ 2 ^ (α - 1) * (x ^ α + L ^ α) :=
    (Real.rpow_le_rpow hn₂ hp₂ (by linarith)).trans
      (rpow_add_le_two_pow hα hx hL)
  have h2α : (2 : ℝ) ^ α = 2 ^ (α - 1) * 2 := by
    rw [← Real.rpow_add_one (by norm_num)]; ring_nf
  have hxα : 0 ≤ x ^ α := Real.rpow_nonneg hx _
  have hA0 : 0 ≤ 2 ^ (α - 1) * (B ^ α + L ^ α) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hL _))
  have h2pos : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  nlinarith [mul_nonneg hA0 (sub_nonneg.2 hVz), mul_nonneg hA0 hxα, mul_nonneg hA0 hVz',
    mul_nonneg h2pos hVz', mul_nonneg h2pos (by linarith : 0 ≤ Vz), mul_nonneg hxα hVz']

end Real

section Dev

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The constant of `integrand-estimated-devH-bound`. -/
def devConst (hR : HighestOrderFree D) (c B L M : ℝ) : ℝ :=
  (c * (hR.R (Real.toNNReal M + Real.toNNReal M) + (B + B + L))) ^ (c / (c - 1)) *
    (2 ^ α + 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) + 1)

/-- **`integrand-estimated-devH-bound`** (`main.tex` 2558-2570): the `q`-th power of the first
branch of `h^c` is bounded by `C (|Dυ(z')|^α + V(z') + V(z))`. -/
theorem hcA_rpow_le (hR : HighestOrderFree D) {c : ℝ} (hc : 1 < c) {B L M : ℝ} (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hBd : ∀ x, ‖duTV D x‖ ≤ B) {ℓ gυ : Q d → E d} (hℓ : ∀ z, ‖ℓ z‖ ≤ L)
    {μt : Q d → ℝ} (hμ : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) (z z' : Q d) (hV : 1 ≤ D.V z)
    (hV' : 1 ≤ D.V z')
    (hdev : ∀ (p₁ p₂ : E d) (m₁ m₂ : ℝ≥0), |D.H z p₁ m₁ - D.H z' p₂ m₂| ≤
      c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * (‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z') ^ (1 - 1 / c)) :
    |hcA D ℓ gυ μt z z'| ^ (c / (c - 1)) ≤
      devConst D hR c B L M * (‖gυ z'‖ ^ α + D.V z' + D.V z) := by
  have hα : 1 < α := D.hα
  have hdc : 0 ≤ devConst D hR c B L M := by
    unfold devConst
    have : 0 < hR.R (Real.toNNReal M + Real.toNNReal M) := by
      have := hR.R_ge_one (Real.toNNReal M + Real.toNNReal M); linarith
    refine mul_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _) ?_
    have : 0 ≤ 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hL _))
    have h2 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    linarith
  by_cases hz' : z'.1 < T
  swap
  · have : hcA D ℓ gυ μt z z' = 0 := by simp [hcA, hz']
    rw [this, abs_zero, Real.zero_rpow (by have : 0 < c - 1 := by linarith
                                           positivity)]
    refine mul_nonneg hdc ?_
    have := Real.rpow_nonneg (norm_nonneg (gυ z')) α
    linarith
  · simp only [hcA, hz', if_true]
    set p₁ : E d := gυ z' + duTV D z.2 - duTV D z'.2 with hp₁
    set p₂ : E d := gυ z' + ℓ z' with hp₂
    set m₁ : ℝ≥0 := Real.toNNReal (μt z) with hm₁
    set m₂ : ℝ≥0 := Real.toNNReal (μt z') with hm₂
    have hM : ∀ w, Real.toNNReal (μt w) ≤ Real.toNNReal M := fun w =>
      Real.toNNReal_le_toNNReal (hμ w).2
    have hRle : hR.R (m₁ + m₂) ≤ hR.R (Real.toNNReal M + Real.toNNReal M) :=
      hR.R_mono (add_le_add (hM z) (hM z'))
    have hdiff : ‖p₁ - p₂‖ ≤ B + B + L := by
      have : p₁ - p₂ = duTV D z.2 - duTV D z'.2 - ℓ z' := by rw [hp₁, hp₂]; abel
      rw [this]
      calc ‖duTV D z.2 - duTV D z'.2 - ℓ z'‖ ≤ ‖duTV D z.2 - duTV D z'.2‖ + ‖ℓ z'‖ :=
            norm_sub_le _ _
        _ ≤ (‖duTV D z.2‖ + ‖duTV D z'.2‖) + ‖ℓ z'‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ B + B + L := by linarith [hBd z.2, hBd z'.2, hℓ z']
    have hR1 : 0 < hR.R (m₁ + m₂) := by have := hR.R_ge_one (m₁ + m₂); linarith
    have hδ : hR.R (m₁ + m₂) + ‖p₁ - p₂‖ ≤
        hR.R (Real.toNNReal M + Real.toNNReal M) + (B + B + L) := add_le_add hRle hdiff
    have hδ0 : 0 ≤ hR.R (m₁ + m₂) + ‖p₁ - p₂‖ := by positivity
    have hS0 : 0 ≤ ‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z' := by
      have := Real.rpow_nonneg (norm_nonneg p₁) α
      have := Real.rpow_nonneg (norm_nonneg p₂) α
      linarith
    have hp1 : ‖p₁‖ ≤ ‖gυ z'‖ + (B + B) := by
      calc ‖p₁‖ ≤ ‖gυ z' + duTV D z.2‖ + ‖duTV D z'.2‖ := norm_sub_le _ _
        _ ≤ (‖gυ z'‖ + ‖duTV D z.2‖) + ‖duTV D z'.2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith [hBd z.2, hBd z'.2]
    have hp2 : ‖p₂‖ ≤ ‖gυ z'‖ + L := by
      calc ‖p₂‖ ≤ ‖gυ z'‖ + ‖ℓ z'‖ := norm_add_le _ _
        _ ≤ _ := by linarith [hℓ z']
    have hSb := sum_rpow_le hα.le (norm_nonneg (gυ z')) (by linarith : 0 ≤ B + B) hL hV
      (by linarith : 0 ≤ D.V z') (norm_nonneg p₁) (norm_nonneg p₂) hp1 hp2
    have h1 := rpow_dev_le hc hδ0 hS0 (hdev p₁ p₂ m₁ m₂)
    have hc0 : 0 < c := by linarith
    have h2 : (c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖)) ^ (c / (c - 1)) ≤
        (c * (hR.R (Real.toNNReal M + Real.toNNReal M) + (B + B + L))) ^ (c / (c - 1)) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hδ hc0.le)
        (by have : 0 < c - 1 := by linarith
            positivity)
    have hfin : 0 ≤ (2 ^ α + 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) + 1) *
        (‖gυ z'‖ ^ α + D.V z + D.V z') := by
      have : 0 ≤ ‖gυ z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have h3 : 0 ≤ 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hL _))
      have h4 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
      positivity
    unfold devConst
    calc |D.H z p₁ m₁ - D.H z' p₂ m₂| ^ (c / (c - 1))
        ≤ (c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖)) ^ (c / (c - 1)) *
          (‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z') := h1
      _ ≤ (c * (hR.R (Real.toNNReal M + Real.toNNReal M) + (B + B + L))) ^ (c / (c - 1)) *
          ((2 ^ α + 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) + 1) *
            (‖gυ z'‖ ^ α + D.V z + D.V z')) := by
          have hnn : 0 ≤ (c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖)) ^ (c / (c - 1)) :=
            Real.rpow_nonneg (by positivity) _
          calc _ ≤ (c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖)) ^ (c / (c - 1)) *
                ((2 ^ α + 2 ^ (α - 1) * ((B + B) ^ α + L ^ α) + 1) *
                  (‖gυ z'‖ ^ α + D.V z + D.V z')) := mul_le_mul_of_nonneg_left hSb hnn
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 hfin
      _ = _ := by ring

end Dev

end

end Papers.GomesUcer2026
