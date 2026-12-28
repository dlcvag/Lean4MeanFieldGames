/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthMem

/-!
# The fifth bound (`main.tex` lines 2127-2141, `integrability.further.H`)

Under the `H`-deviation assumption (`DensityDeviation`, `eq:high-order-p.has-no-m`), the positive
part of the measure `-τ + H(z, Du, 0) dz` has a density in `L^{β′}`.

Following the paper: `h_ε = -(u_ε)_t + H(Du,0) + D_pH(Du,0)·(Du_ε - Du)` satisfies
`h_ε ≤ -(u_ε)_t + H(Du_ε,0) ≤ H(Du_ε,0) - H(Du_ε,m_ε) ≤ C(|Du_ε|^{α(β-1)/β} + m_ε^{β-1} + V)`
(`H_zero_tangent`, `hj_complementarity`, `DensityDeviation`), so `h_ε^+` is bounded in `L^{β′}` and
converges weakly (along a further subsequence) to some `g ≥ 0`; `h_ε dz → -τ + H(Du,0) dz` against
tests, hence `-τ + H(Du,0) dz ≤ g dz`, and the positive Jordan part has an `L^{β′}` density
(`positive_density_of_domination`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

/-- The `H`-deviation assumption (`eq:high-order-p.has-no-m`), with the structural constant of
`Data`. -/
def DensityDeviation {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g) : Prop :=
  ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0),
    |D.H z p m - D.H z p 0| ≤ D.C * (‖p‖ ^ (α * ((β - 1) / β)) + (m : ℝ) ^ (β - 1) + D.V z)

/-- The fifth bound uses the positive part of a signed measure, including singular time mass. -/
def FifthBound {d : ℕ} (T β : ℝ) (H : Q d → E d → ℝ≥0 → ℝ) (g : Q d → E d)
    (τ : SignedMeasure (Q d)) : Prop :=
  Integrable (fun z => H z (g z) 0) (cylinderMeasure d T) ∧
    ∃ h : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ h z) ∧
      MemLp h (ENNReal.ofReal (β / (β - 1))) (cylinderMeasure d T) ∧
      (-τ + (cylinderMeasure d T).withDensityᵥ (fun z => H z (g z) 0)).toJordanDecomposition.posPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (h z))

section Bound

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `∫ g_ε^{β′}` is bounded by `∫ |Du_ε|^α`, `∫ m_ε^β` and `∫ V^{β′}`. -/
theorem integral_gdom_le (u : SobolevGraph d T g) (m : CylinderLp d T b) {C₀ : ℝ}
    (h1 : (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C₀)
    (h2 : (∫ z, (m z) ^ β ∂cylinderMeasure d T) ≤ C₀) (hm0 : 0 ≤ m) :
    (∫ z, (gdom D u m z) ^ bp β ∂cylinderMeasure d T) ≤
      (3 * D.C) ^ bp β * (C₀ + C₀ + D.C) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hq1 : 1 ≤ bp β := (bp_gt_one hβ1).le
  have hm' := (Lp.coeFn_nonneg m).2 hm0
  have e1 : ∀ z, (‖dx u z‖ ^ (α * ((β - 1) / β))) ^ bp β = ‖dx u z‖ ^ α := fun z => by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [bp]; field_simp
  have e2 : ∀ z, (‖m z‖ ^ (β - 1)) ^ bp β = ‖m z‖ ^ β := fun z => by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [bp]; field_simp
  have hVi : Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d T) := by
    refine (integrable_V_pow D).congr ?_
    filter_upwards [D.potential_one] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
  have hbound : Integrable (fun z => (3 * D.C) ^ bp β *
      (‖dx u z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)) (cylinderMeasure d T) :=
    (((integrable_norm_dx_pow_alpha D u).add (integrable_m_pow D m)).add hVi).const_mul _
  have hle : (∫ z, (gdom D u m z) ^ bp β ∂cylinderMeasure d T) ≤
      ∫ z, (3 * D.C) ^ bp β * (‖dx u z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)
        ∂cylinderMeasure d T := by
    refine integral_mono_of_nonneg ?_ hbound ?_
    · filter_upwards [D.potential_one] with z hz
      exact Real.rpow_nonneg (gdom_nonneg D u m z (by linarith)) _
    · filter_upwards [D.potential_one] with z hz
      have hV0 : 0 ≤ D.V z := by linarith
      have hC := D.hC
      have ha : 0 ≤ ‖dx u z‖ ^ (α * ((β - 1) / β)) := Real.rpow_nonneg (norm_nonneg _) _
      have hb' : 0 ≤ ‖m z‖ ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
      have := rpow_sum_three_le ha hb' hV0 hq1
      rw [e1, e2] at this
      unfold gdom
      rw [Real.mul_rpow hC.le (by positivity), Real.mul_rpow (by norm_num) hC.le]
      have hCq : 0 ≤ D.C ^ bp β := Real.rpow_nonneg hC.le _
      calc D.C ^ bp β * (‖dx u z‖ ^ (α * ((β - 1) / β)) + ‖m z‖ ^ (β - 1) + D.V z) ^ bp β
          ≤ D.C ^ bp β * (3 ^ bp β * (‖dx u z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)) :=
            mul_le_mul_of_nonneg_left this hCq
        _ = 3 ^ bp β * D.C ^ bp β * (‖dx u z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β) := by ring
  refine hle.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by have := D.hC; positivity) _)
  have iab : Integrable (fun z => ‖dx u z‖ ^ α + ‖m z‖ ^ β) (cylinderMeasure d T) :=
    (integrable_norm_dx_pow_alpha D u).add (integrable_m_pow D m)
  rw [integral_add iab hVi, integral_add (integrable_norm_dx_pow_alpha D u) (integrable_m_pow D m)]
  have e3 : (∫ z, ‖m z‖ ^ β ∂cylinderMeasure d T) = ∫ z, (m z) ^ β ∂cylinderMeasure d T := by
    refine integral_congr_ae ?_
    filter_upwards [hm'] with z hz
    rw [Real.norm_of_nonneg hz]
  have e4 : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
  linarith

end Bound

end

end Papers.GomesUcer2026
