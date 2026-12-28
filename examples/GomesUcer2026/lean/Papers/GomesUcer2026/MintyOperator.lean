/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyBounds

/-!
# Monotonicity of the regularized operator in the Minty comparison (`main.tex` 2074-2077)

The first two inequalities of `variational-ineq-epsi`:
`0 ≤ ⟨A_ε[m_ε,u_ε], (μ-m_ε, υ-u_ε)⟩ ≤ ⟨A_ε[μ,υ], (μ-m_ε, υ-u_ε)⟩`.
The first is the variational inequality `Regularized`; the second is the monotonicity of `A_ε`,
which here is the pointwise coupled monotonicity of `(H, D_pH)` (`Data.monotone_HG`) together with
the monotonicity of the `γ`-power map; the time terms and the initial boundary term cancel.
`form_le_of_monotone` carries the integrability of the three integrals of `A_ε[μ,υ]` as
hypotheses (they are proved in `MintyLimit.lean` for continuous `μ` and `C¹` `υ`).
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

section Pointwise

variable {d : ℕ}

/-- Pointwise monotonicity of the `γ`-Laplacian integrand. -/
theorem regularizer_diff_nonneg {γ : ℝ} (hγ : 1 < γ) (P Q : E d) (s r : ℝ) :
    0 ≤ (inner ℝ (‖P‖ ^ (γ - 2) • P) (P - Q) + |s| ^ (γ - 2) * s * (s - r)) -
      (inner ℝ (‖Q‖ ^ (γ - 2) • Q) (P - Q) + |r| ^ (γ - 2) * r * (s - r)) := by
  have h1 := AnalysisBase.Monotone.inner_powerMap_sub_nonneg hγ P Q
  have h2 := AnalysisBase.Monotone.rpow_sub_two_mul_sub_nonneg hγ s r
  simp only [AnalysisBase.Monotone.powerMap, inner_sub_left] at h1
  nlinarith [h1, h2]

end Pointwise

section Monotone

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **Monotonicity of `A_ε`** in the comparison of `variational-ineq-epsi`. -/
theorem form_le_of_monotone {ε : ℝ} (hε : 0 ≤ ε) {m ρ : CylinderLp d T b}
    {u φ : SobolevGraph d T g} (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    (h1 : Integrable (fun z => hj D ρ φ z * (ρ - m) z) (cylinderMeasure d T))
    (h2 : Integrable (transport D ρ φ (φ - u)) (cylinderMeasure d T))
    (h3 : Integrable (regularizer (gamma α β) φ (φ - u)) (cylinderMeasure d T))
    (g1 : Integrable (fun z => hj D m u z * (ρ - m) z) (cylinderMeasure d T))
    (g2 : Integrable (transport D m u (φ - u)) (cylinderMeasure d T))
    (g3 : Integrable (regularizer (gamma α β) u (φ - u)) (cylinderMeasure d T)) :
    form D ε m u (ρ - m) (φ - u) ≤ form D ε ρ φ (ρ - m) (φ - u) := by
  set μ := cylinderMeasure d T with hμ
  have hγ : 1 < gamma α β := D.gamma_gt_one
  -- the pointwise inequality
  have hpt : ∀ᵐ z ∂μ, 0 ≤ ((hj D ρ φ z * (ρ - m) z - hj D m u z * (ρ - m) z) +
      (transport D ρ φ (φ - u) z - transport D m u (φ - u) z)) +
      ε * (regularizer (gamma α β) φ (φ - u) z - regularizer (gamma α β) u (φ - u) z) := by
    have hρ' := (Lp.coeFn_nonneg ρ).2 hρ
    have hm' := (Lp.coeFn_nonneg m).2 hm
    filter_upwards [hρ', hm', Lp.coeFn_sub ρ m, dt_sub φ u, dx_sub φ u, D.monotone_HG]
      with z hρz hmz hsub hdt hdx hmon
    have hρz' : 0 ≤ ρ z := hρz
    have hmz' : 0 ≤ m z := hmz
    have hmon' := hmon (dx φ z) (dx u z) (Real.toNNReal (ρ z)) (Real.toNNReal (m z))
    rw [Real.coe_toNNReal _ hρz', Real.coe_toNNReal _ hmz'] at hmon'
    have hreg := regularizer_diff_nonneg hγ (dx φ z) (dx u z) (dt φ z) (dt u z)
    simp only [hj, transport, regularizer, hsub, hdt, hdx, inner_sub_right, inner_sub_left,
      inner_smul_left, conj_trivial, Pi.sub_apply] at hmon' hreg ⊢
    nlinarith [mul_nonneg hε hreg, hmon']
  -- the integrals
  have i1 : Integrable (fun z => hj D ρ φ z * (ρ - m) z - hj D m u z * (ρ - m) z) μ := h1.sub g1
  have i2 : Integrable (fun z => transport D ρ φ (φ - u) z - transport D m u (φ - u) z) μ :=
    h2.sub g2
  have i3 : Integrable (fun z => regularizer (gamma α β) φ (φ - u) z -
      regularizer (gamma α β) u (φ - u) z) μ := h3.sub g3
  have hsum : (∫ z, ((hj D ρ φ z * (ρ - m) z - hj D m u z * (ρ - m) z) +
      (transport D ρ φ (φ - u) z - transport D m u (φ - u) z)) +
      ε * (regularizer (gamma α β) φ (φ - u) z - regularizer (gamma α β) u (φ - u) z) ∂μ) =
      (form D ε ρ φ (ρ - m) (φ - u)) - form D ε m u (ρ - m) (φ - u) := by
    have i12 : Integrable (fun z => (hj D ρ φ z * (ρ - m) z - hj D m u z * (ρ - m) z) +
        (transport D ρ φ (φ - u) z - transport D m u (φ - u) z)) μ := i1.add i2
    rw [integral_add i12 (i3.const_mul ε), integral_add i1 i2, integral_sub h1 g1,
      integral_sub h2 g2, integral_const_mul, integral_sub h3 g3]
    simp only [form]
    ring
  have := integral_nonneg_of_ae hpt
  rw [hsum] at this
  linarith

end Monotone

end

end Papers.GomesUcer2026
