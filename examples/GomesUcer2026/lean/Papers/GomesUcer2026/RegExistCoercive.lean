/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistHemi

/-!
# Regularized existence, step 6: coercivity of `A_ε` (pointwise part)

Gomes and Üçer, `main.tex` 1521–1546 (`eq:coercive-test.Aepsi`, `eq:coercive.Aepsi`). With the base
point `(μ̄, ῡ) = (0, u_T)`, the difference `⟨A_ε[μ, υ] - A_ε[0, u_T], (μ, υ - u_T)⟩` has the
integrand `μ [D_pH · Dυ - H(Dυ, μ) + H(Du_T, 0) - D_pH · Du_T]
+ ε [(J Dυ - J Du_T) · (Dυ - Du_T) + |υ_t|^γ]`
(with `J = |·|^{γ-2}·`), after the cancellation of the terms `υ_t μ` and of the boundary terms.
This file proves the pointwise lower bounds of both brackets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section PointwiseA

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The first bracket of `eq:coercive-test.Aepsi`, bounded below with
`dphdotp-minus-h.lower.bound` (the Lagrangian), `eq:assH.lower.simple` for `H(Du_T, 0)` and
`eq:assH.DpH.upper.simple` for `D_pH · Du_T`, and absorbed with Young's inequality
(`pointwise_energy`). -/
theorem coercive_pointwise_A {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ᵐ z ∂cylinderMeasure d T, ‖dxT D z‖ ≤ K) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (P : E d) (m : ℝ), 0 ≤ m →
      (m * ‖P‖ ^ α + m ^ β) / C₃ - C₃ * (D.V z ^ bp β + 1) ≤
        m * (inner ℝ (D.G z P (Real.toNNReal m)) (P - dxT D z) -
          D.H z P (Real.toNNReal m)) + m * D.H z (dxT D z) 0 := by
  obtain ⟨C₂, hC₂, hlag⟩ := lagrangian_pointwise D
  have hC := D.hC
  obtain ⟨C₃, hC₃, hpe⟩ := pointwise_energy (α := α) (β := β) (c₁ := C₂ + D.C) (c₂ := D.C)
    D.hα D.hβ (by positivity) D.hC hK
  refine ⟨C₃, hC₃, ?_⟩
  filter_upwards [hlag, hKb, D.growth, D.potential_one] with z hl hk hg hV1 P m hm
  have hβ0 : (0 : ℝ) < β := by linarith [D.hβ]
  have hβ1 : (0 : ℝ) < β - 1 := by linarith [D.hβ]
  have hV0 : 0 ≤ D.V z := by linarith
  have hMnn : ((Real.toNNReal m : ℝ≥0) : ℝ) = m := Real.coe_toNNReal _ hm
  -- the lower bound of `H(Du_T, 0)`
  have hH0 : -(D.C * D.V z) ≤ D.H z (dxT D z) 0 := by
    have h := (hg (dxT D z) 0).2.2
    simp only [NNReal.coe_zero, Real.zero_rpow hβ1.ne', zero_add] at h
    have := Real.rpow_nonneg (norm_nonneg (dxT D z)) α
    have : 0 ≤ ‖dxT D z‖ ^ α / D.C := div_nonneg this hC.le
    linarith
  have hY : m * ‖P‖ ^ α / (C₂ + D.C) + m ^ β / (C₂ + D.C) - (C₂ + D.C) * (m * D.V z) ≤
      m * (inner ℝ (D.G z P (Real.toNNReal m)) P - D.H z P (Real.toNNReal m)) +
        m * D.H z (dxT D z) 0 := by
    rcases hm.eq_or_lt with h0 | hpos
    · subst h0
      simp [Real.zero_rpow hβ0.ne']
    · have hpos' : 0 < Real.toNNReal m := Real.toNNReal_pos.2 hpos
      have h1 := hl P (Real.toNNReal m) hpos'
      rw [hMnn] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hm
      have e : m * m ^ (β - 1) = m ^ β := by
        rw [mul_rpow_self hm hβ1]; congr 1; ring
      have h3 := mul_le_mul_of_nonneg_left hH0 hm
      have a1 : m * ‖P‖ ^ α / (C₂ + D.C) ≤ m * ‖P‖ ^ α / C₂ :=
        div_le_div_of_nonneg_left (mul_nonneg hm (Real.rpow_nonneg (norm_nonneg _) _)) hC₂
          (by linarith)
      have a2 : m ^ β / (C₂ + D.C) ≤ m ^ β / C₂ :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hm _) hC₂ (by linarith)
      have e2 : m * (‖P‖ ^ α / C₂ + m ^ (β - 1) / C₂ - C₂ * D.V z) =
          m * ‖P‖ ^ α / C₂ + m ^ β / C₂ - C₂ * (m * D.V z) := by
        rw [← e]; ring
      rw [e2] at h2
      nlinarith [mul_nonneg hm hV0]
  have hZ : m * inner ℝ (D.G z P (Real.toNNReal m)) (dxT D z) ≤
      K * D.C * (m * (‖P‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) +
        D.V z ^ ((α - 1) / α))) := by
    have hG := (hg P (Real.toNNReal m)).2.1
    rw [hMnn] at hG
    have hsum : 0 ≤ ‖P‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + D.V z ^ ((α - 1) / α) := by
      have := Real.rpow_nonneg (norm_nonneg P) (α - 1)
      have := Real.rpow_nonneg hm ((α - 1) / α * (β - 1))
      have := Real.rpow_nonneg hV0 ((α - 1) / α)
      positivity
    have h1 : inner ℝ (D.G z P (Real.toNNReal m)) (dxT D z) ≤
        ‖D.G z P (Real.toNNReal m)‖ * ‖dxT D z‖ := real_inner_le_norm _ _
    have h2 : ‖D.G z P (Real.toNNReal m)‖ * ‖dxT D z‖ ≤
        D.C * (‖P‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + D.V z ^ ((α - 1) / α)) * K :=
      mul_le_mul hG hk (norm_nonneg _) (mul_nonneg hC.le hsum)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hm
    nlinarith [h3]
  have h := hpe m ‖P‖ (D.V z) _ _ hm (norm_nonneg _) hV1 hY hZ
  have e3 : m * (inner ℝ (D.G z P (Real.toNNReal m)) (P - dxT D z) -
      D.H z P (Real.toNNReal m)) + m * D.H z (dxT D z) 0 =
      (m * (inner ℝ (D.G z P (Real.toNNReal m)) P - D.H z P (Real.toNNReal m)) +
        m * D.H z (dxT D z) 0) - m * inner ℝ (D.G z P (Real.toNNReal m)) (dxT D z) := by
    rw [inner_sub_right]; ring
  rw [e3]
  exact h

end PointwiseA

section PointwiseB

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `‖x - y‖^γ ≤ 2^γ (‖x‖^γ + ‖y‖^γ)`. -/
theorem norm_sub_rpow_le {γ : ℝ} (hγ : 1 < γ) (x y : F) :
    ‖x - y‖ ^ γ ≤ 2 ^ γ * (‖x‖ ^ γ + ‖y‖ ^ γ) := by
  have hγ1 : 1 ≤ γ := hγ.le
  have h1 : ‖x - y‖ ≤ 2 * ((1 / 2) * ‖x‖ + (1 / 2) * ‖y‖) := by
    have := norm_sub_le x y
    linarith
  have h2 := (convexOn_rpow hγ1).2 (Set.mem_Ici.2 (norm_nonneg x)) (Set.mem_Ici.2 (norm_nonneg y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  have h3 : ‖x - y‖ ^ γ ≤ (2 * ((1 / 2) * ‖x‖ + (1 / 2) * ‖y‖)) ^ γ :=
    Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
  have h4 : (0 : ℝ) ≤ 2 ^ γ := by positivity
  nlinarith [Real.rpow_nonneg (norm_nonneg x) γ, Real.rpow_nonneg (norm_nonneg y) γ]

/-- The `ε`-bracket of `eq:coercive-test.Aepsi`, bounded below
(`main.tex` 1542–1544): `(J x - J y) · (x - y) + |s|^γ ≥ c ‖x - y‖^γ + |s|^γ - c'` for `‖y‖ ≤ K`. -/
theorem coercive_pointwise_B {γ K : ℝ} (hγ : 1 < γ) (hK : 0 ≤ K) :
    ∃ c₅ c₈ : ℝ, 0 < c₅ ∧ 0 ≤ c₈ ∧ ∀ (x y : F) (s : ℝ), ‖y‖ ≤ K →
      c₅ * ‖x - y‖ ^ γ + |s| ^ γ - c₈ ≤
        inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y) +
          |s| ^ (γ - 2) * s * s := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C₄, hC₄, hlow⟩ := AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound
    (E := F) hγ
  have h2 : (0 : ℝ) < 2 ^ γ := by positivity
  refine ⟨(1 / 2) * (2 ^ γ)⁻¹, (1 / 2 + C₄) * K ^ γ, by positivity, by positivity, ?_⟩
  intro x y s hy
  have e := rpow_sub_two_mul_sq s hγ0
  have h1 := hlow x y
  have h3 := norm_sub_rpow_le hγ x y
  have hKy : ‖y‖ ^ γ ≤ K ^ γ := Real.rpow_le_rpow (norm_nonneg _) hy hγ0.le
  have hx0 := Real.rpow_nonneg (norm_nonneg x) γ
  have hy0 := Real.rpow_nonneg (norm_nonneg y) γ
  have h4 : (2 ^ γ)⁻¹ * ‖x - y‖ ^ γ ≤ ‖x‖ ^ γ + ‖y‖ ^ γ := by
    rw [inv_mul_le_iff₀ h2]; exact h3
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hKy (by positivity : (0 : ℝ) ≤ 1 / 2 + C₄)]

end PointwiseB

end

end Papers.GomesUcer2026
