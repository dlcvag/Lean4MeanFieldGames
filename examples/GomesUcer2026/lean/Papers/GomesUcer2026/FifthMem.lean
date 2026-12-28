/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthPointwise

/-!
# Integrability for the fifth bound (`main.tex` 2127-2141)

* `H(z, Du, 0) ∈ L¹` and `D_pH(z, Du, 0) ∈ L^{α′}` for `Du ∈ L^α`
  (`eq:assH.lower.simple`, `res:H.upper.simple`, `eq:assH.DpH.upper.simple`);
* the dominating function `g_ε = C (|Du_ε|^{α(β-1)/β} + m_ε^{β-1} + V)` of the paper's chain of
  inequalities lies in `L^{β′}`, with `∫ g_ε^{β′}` bounded by `∫ |Du_ε|^α`, `∫ m_ε^β` and `∫ V^{β′}`
  (`Du.bound`, `m.bound`, `potential_bound`).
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

theorem rpow_sum_three_le {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 1 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  have hq0 : 0 ≤ q := by linarith
  set m := max a (max b c) with hm
  have hm0 : 0 ≤ m := le_max_of_le_left ha
  have h1 : a + b + c ≤ 3 * m := by
    have ham : a ≤ m := le_max_left _ _
    have hbm : b ≤ m := (le_max_left b c).trans (le_max_right a _)
    have hcm : c ≤ m := (le_max_right b c).trans (le_max_right a _)
    linarith
  have h2 : (a + b + c) ^ q ≤ (3 * m) ^ q := Real.rpow_le_rpow (by positivity) h1 hq0
  rw [Real.mul_rpow (by norm_num) hm0] at h2
  have ha' := Real.rpow_nonneg ha q
  have hb' := Real.rpow_nonneg hb q
  have hc' := Real.rpow_nonneg hc q
  have h3 : m ^ q ≤ a ^ q + b ^ q + c ^ q := by
    rcases max_cases a (max b c) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hm, h]; linarith
    · rcases max_cases b c with ⟨h', -⟩ | ⟨h', -⟩
      · rw [hm, h, h']; linarith
      · rw [hm, h, h']; linarith
  have h4 : 0 ≤ (3 : ℝ) ^ q := by positivity
  nlinarith

section Mem

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem memLp_V_theta :
    MemLp (fun z => D.V z ^ ((α - 1) / α)) (ENNReal.ofReal α.conjExponent)
      (cylinderMeasure d T) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  set θ : ℝ := (α - 1) / α with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) hα0
  have h := D.potential.norm_rpow_div (ENNReal.ofReal θ)
  rw [ENNReal.toReal_ofReal hθ0.le] at h
  have h2 : MemLp (fun z => D.V z ^ θ) (ENNReal.ofReal (bp β) / ENNReal.ofReal θ)
      (cylinderMeasure d T) := by
    refine h.ae_eq ?_
    filter_upwards [D.potential_one] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
  refine h2.mono_exponent ?_
  rw [← ENNReal.ofReal_div_of_pos hθ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : bp β / θ = bp β * (α / (α - 1)) := by
    rw [hθdef]; field_simp
  rw [e]
  have : α.conjExponent = α / (α - 1) := rfl
  rw [this]
  exact le_mul_of_one_le_left (div_nonneg hα0.le (by linarith)) (bp_gt_one D.hβ).le

/-- `D_pH(z, p, 0) ∈ L^{α′}` for `p ∈ L^α`. -/
theorem memLp_G_zero {p : Q d → E d} (hp : MemLp p (ENNReal.ofReal α) (cylinderMeasure d T)) :
    MemLp (fun z => D.G z (p z) 0) (ENNReal.ofReal α.conjExponent) (cylinderMeasure d T) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hb : MemLp (fun z => D.C * ‖p z‖ ^ (α - 1) + D.C * D.V z ^ ((α - 1) / α))
      (ENNReal.ofReal α.conjExponent) (cylinderMeasure d T) :=
    ((memLp_norm_rpow_conj hα1 hp).const_mul D.C).add ((memLp_V_theta D).const_mul D.C)
  have hmeas : AEStronglyMeasurable (fun z => D.G z (p z) 0) (cylinderMeasure d T) :=
    aesm_G_comp D hp.aestronglyMeasurable (aestronglyMeasurable_const (b := (0 : ℝ≥0)))
  refine MemLp.mono' hb hmeas ?_
  filter_upwards [D.growth] with z hz
  have h := (hz (p z) 0).2.1
  have hα0 : 0 < α := by linarith
  have h0 : ((0 : ℝ≥0) : ℝ) ^ ((α - 1) / α * (β - 1)) = 0 := by
    rw [NNReal.coe_zero]
    exact Real.zero_rpow (ne_of_gt (mul_pos (div_pos (by linarith) hα0) (by linarith)))
  rw [h0, add_zero] at h
  calc ‖D.G z (p z) 0‖ ≤ D.C * (‖p z‖ ^ (α - 1) + D.V z ^ ((α - 1) / α)) := h
    _ = _ := by ring

/-- `H(z, p, 0) ∈ L¹` for `p ∈ L^α`. -/
theorem integrable_H_zero {p : Q d → E d} (hp : MemLp p (ENNReal.ofReal α) (cylinderMeasure d T)) :
    Integrable (fun z => D.H z (p z) 0) (cylinderMeasure d T) := by
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hpα : Integrable (fun z => ‖p z‖ ^ α) (cylinderMeasure d T) := by
    have := hp.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal hα0.le] at this
  have hV : Integrable (D.V) (cylinderMeasure d T) :=
    D.potential.integrable (by rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le)
  refine Integrable.mono' ((hpα.add hV).const_mul C')
    (aesm_H_comp D hp.aestronglyMeasurable (aestronglyMeasurable_const (b := (0 : ℝ≥0)))) ?_
  filter_upwards [hH] with z hz
  have h := hz (p z) 0
  have hβ0 : (0 : ℝ) < β - 1 := by linarith [D.hβ]
  rw [NNReal.coe_zero, Real.zero_rpow (ne_of_gt hβ0), add_zero] at h
  rw [Real.norm_eq_abs]
  exact h

/-- The dominating function of the paper's chain of inequalities. -/
def gdom (u : SobolevGraph d T g) (m : CylinderLp d T b) (z : Q d) : ℝ :=
  D.C * (‖dx u z‖ ^ (α * ((β - 1) / β)) + ‖m z‖ ^ (β - 1) + D.V z)

theorem gdom_nonneg (u : SobolevGraph d T g) (m : CylinderLp d T b) (z : Q d)
    (hV : 0 ≤ D.V z) : 0 ≤ gdom D u m z := by
  unfold gdom
  have := D.hC
  positivity

theorem memLp_gdom (u : SobolevGraph d T g) (m : CylinderLp d T b) :
    MemLp (gdom D u m) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set s : ℝ := α * ((β - 1) / β) with hs
  have hs0 : 0 < s := mul_pos hα0 (div_pos (by linarith) hβ0)
  have h1 : MemLp (fun z => ‖dx u z‖ ^ s) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
    have h := (memLp_dx_alpha D u).norm.norm_rpow_div (ENNReal.ofReal s)
    rw [ENNReal.toReal_ofReal hs0.le, ← ENNReal.ofReal_div_of_pos hs0] at h
    have e : α / s = bp β := by
      rw [hs, bp]; field_simp
    rw [e] at h
    simpa only [norm_norm] using h
  have h2 : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_norm_rpow_conj hβ1 (memLp_m D m)
  exact ((h1.add h2).add D.potential).const_mul D.C

end Mem

end

end Papers.GomesUcer2026
