/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.TimeLines

/-!
# Steps 2 of `prop:uinitial.and.m.bound`: the bounds from the Hamilton–Jacobi inequality

`hjb-estimated-wo-Du`: `-u_t ≤ C (m^(β-1) + V)` a.e. (`main.tex` 1676), then

* `neg_dt_bound`: `∫ ((u_t)^-)^β′ ≤ C ∫ m^β + C` (`ut-minus-bound.in-terms-of-m`);
* `slice_pos_bound`: for every `s ∈ [0,T]`, `∫ (u(s,·)^+)^β′ ≤ C ∫ m^β + C`
  (`second-estimate`, via `sesqui-estimate`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen

namespace Papers.GomesUcer2026

noncomputable section

theorem add_rpow_le_two {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h2 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) _
  have hap := Real.rpow_nonneg ha p
  have hbp := Real.rpow_nonneg hb p
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left (by linarith) h2

section Majorant

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The majorant `C (m^(β-1) + V)` of `-u_t`. -/
def Fmaj (m : CylinderLp d T b) (z : Q d) : ℝ := D.C * ((m z) ^ (β - 1) + D.V z)

theorem Fmaj_memLp {m : CylinderLp d T b} (hm : 0 ≤ m) :
    MemLp (Fmaj D m) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ1 : 0 < β - 1 := by linarith [D.hβ]
  have h := (memLp_m D m).norm.norm_rpow_div (ENNReal.ofReal (β - 1))
  rw [ENNReal.toReal_ofReal hβ1.le, ← ENNReal.ofReal_div_of_pos hβ1] at h
  have h2 : MemLp (fun z => (m z) ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
    refine h.ae_eq ?_
    filter_upwards [(Lp.coeFn_nonneg m).2 hm] with z hz
    simp [Real.norm_of_nonneg hz]
  exact (h2.add D.potential).const_mul D.C

theorem Fmaj_nonneg {m : CylinderLp d T b} (hm : 0 ≤ m) :
    ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ Fmaj D m z := by
  filter_upwards [(Lp.coeFn_nonneg m).2 hm, D.potential_one] with z hz hV
  unfold Fmaj
  have := D.hC
  have := Real.rpow_nonneg hz (β - 1)
  positivity

theorem neg_dt_le_Fmaj {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) : ∀ᵐ z ∂cylinderMeasure d T, -dt u z ≤ Fmaj D m z := by
  filter_upwards [hj_complementarity D h, (Lp.coeFn_nonneg m).2 h.1, D.growth] with z hjz hmz hg
  have hMnn : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz
  have h1 := (hg (dx u z) (Real.toNNReal (m z))).2.2
  rw [hMnn] at h1
  have h0 := hjz.1
  unfold hj at h0
  unfold Fmaj
  have : 0 ≤ ‖dx u z‖ ^ α / D.C := by
    have := D.hC
    positivity
  linarith

theorem Fmaj_pow_le {m : CylinderLp d T b} (hm : 0 ≤ m) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Fmaj D m z ^ bp β ≤ (2 * D.C) ^ bp β * ((m z) ^ β + D.V z ^ bp β) := by
  filter_upwards [(Lp.coeFn_nonneg m).2 hm, D.potential_one] with z hz hV
  have hp : 0 ≤ bp β := (bp_pos D.hβ).le
  have hV0 : 0 ≤ D.V z := by linarith
  have ha : 0 ≤ (m z) ^ (β - 1) := Real.rpow_nonneg hz _
  have h1 := add_rpow_le_two ha hV0 hp
  have e : ((m z) ^ (β - 1)) ^ bp β = (m z) ^ β := by
    rw [← Real.rpow_mul hz]
    congr 1
    unfold bp
    have : β - 1 ≠ 0 := by linarith [D.hβ]
    field_simp
  rw [e] at h1
  unfold Fmaj
  rw [Real.mul_rpow D.hC.le (add_nonneg ha hV0), Real.mul_rpow (by norm_num) D.hC.le]
  calc D.C ^ bp β * (m z ^ (β - 1) + D.V z) ^ bp β ≤
        D.C ^ bp β * (2 ^ bp β * (m z ^ β + D.V z ^ bp β)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg D.hC.le _)
    _ = 2 ^ bp β * D.C ^ bp β * (m z ^ β + D.V z ^ bp β) := by ring

theorem integrable_Fmaj_pow {m : CylinderLp d T b} (hm : 0 ≤ m) :
    Integrable (fun z => Fmaj D m z ^ bp β) (cylinderMeasure d T) := by
  have h := (Fmaj_memLp D hm).integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (bp_pos D.hβ).le] at h
  refine h.congr ?_
  filter_upwards [Fmaj_nonneg D hm] with z hz
  rw [Real.norm_of_nonneg hz]

/-- `∫ F^β′ ≤ (2C)^β′ (∫ m^β + C)`. -/
theorem integral_Fmaj_pow_le {m : CylinderLp d T b} (hm : 0 ≤ m) :
    ∫ z, Fmaj D m z ^ bp β ∂cylinderMeasure d T ≤
      (2 * D.C) ^ bp β * ((∫ z, (m z) ^ β ∂cylinderMeasure d T) + D.C) := by
  have hX := integrable_m_ae_nonneg D hm
  have hV := integrable_V_rpow D
  have hsum : Integrable (fun z => (m z) ^ β + D.V z ^ bp β) (cylinderMeasure d T) := hX.add hV
  have h1 := integral_mono_ae (integrable_Fmaj_pow D hm)
    (hsum.const_mul ((2 * D.C) ^ bp β)) (Fmaj_pow_le D hm)
  rw [integral_const_mul, integral_add hX hV] at h1
  have h2 : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
  have h3 : (0 : ℝ) ≤ (2 * D.C) ^ bp β := Real.rpow_nonneg (by linarith [D.hC]) _
  nlinarith

/-- `ut-minus-bound.in-terms-of-m` (`main.tex` 1685). -/
theorem neg_dt_bound {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) :
    ∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T ≤
      (2 * D.C) ^ bp β * ((∫ z, (m z) ^ β ∂cylinderMeasure d T) + D.C) := by
  refine le_trans (integral_mono_of_nonneg ?_ (integrable_Fmaj_pow D h.1) ?_)
    (integral_Fmaj_pow_le D h.1)
  · exact Eventually.of_forall fun z => Real.rpow_nonneg (le_max_right _ _) _
  · filter_upwards [neg_dt_le_Fmaj D h, Fmaj_nonneg D h.1] with z h1 h2
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le h1 h2) (bp_pos D.hβ).le

/-- `second-estimate` (`main.tex` 1696–1699): at every time `s ∈ [0,T]`,
`∫ (u(s,·)^+)^β′ ≤ 2^β′ (K^β′ + T^(β′-1) (2C)^β′ (∫ m^β + C))`, where `|u_T| ≤ K`. -/
theorem slice_pos_bound {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |terminalValue D x| ≤ K)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d ≤
      2 ^ bp β * (K ^ bp β + T ^ (bp β - 1) *
        ((2 * D.C) ^ bp β * ((∫ z, (m z) ^ β ∂cylinderMeasure d T) + D.C))) := by
  have hbp1 : 1 < bp β := bp_gt_one D.hβ
  have hbp0 : 0 ≤ bp β := by linarith
  have hm := h.1
  have hFi : Integrable (Fmaj D m) (cylinderMeasure d T) :=
    (Fmaj_memLp D hm).integrable (by rw [ENNReal.one_le_ofReal]; exact hbp1.le)
  have hFp := integrable_Fmaj_pow D hm
  have hFi' : Integrable (Fmaj D m)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hFi
  have hFp' : Integrable (fun z => Fmaj D m z ^ bp β)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hFp
  have hsl := slice_le_integral D h.2.1 hFi (Fmaj_nonneg D hm) (neg_dt_le_Fmaj D h) hs
  set R : UnitAddTorus (Fin d) → ℝ := fun x =>
    2 ^ bp β * (K ^ bp β + T ^ (bp β - 1) * ∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) ^ bp β)
    with hR
  have hRint : Integrable R (torusMeasure d) := by
    refine (integrable_const _ |>.add ?_).const_mul _
    exact (hFp'.integral_prod_right).const_mul _
  have hFQ : ∫ x, (∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) ^ bp β) ∂torusMeasure d =
      ∫ z, Fmaj D m z ^ bp β ∂cylinderMeasure d T :=
    (integral_prod_symm _ hFp').symm
  refine le_trans (integral_mono_of_nonneg ?_ hRint ?_) ?_
  · exact Eventually.of_forall fun x => Real.rpow_nonneg (le_max_right _ _) _
  · filter_upwards [hsl, hFi'.prod_left_ae, hFp'.prod_left_ae,
      ae_ae_time (Fmaj_nonneg D hm)] with x hx1 hx2 hx3 hx4
    have hΦ0 : 0 ≤ ∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) := integral_nonneg_of_ae hx4
    have hJ := time_jensen D.hT hbp1 hx4 hx2.aestronglyMeasurable hx3
    have hmax : max (sliceTrace D.hT g hs u x) 0 ≤ K + ∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) := by
      refine max_le ?_ (by linarith)
      have := (le_abs_self (terminalValue D x)).trans (hK x)
      linarith
    have h1 := Real.rpow_le_rpow (le_max_right _ _) hmax hbp0
    have h2 := add_rpow_le_two hK0 hΦ0 hbp0
    have h3 : (2 : ℝ) ^ bp β * (∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x)) ^ bp β ≤
        2 ^ bp β * (T ^ (bp β - 1) * ∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) ^ bp β) :=
      mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg (by norm_num) _)
    rw [hR]
    simp only []
    nlinarith [h1, h2, h3]
  · rw [hR]
    simp only []
    rw [integral_const_mul, integral_add (integrable_const _)
      ((hFp'.integral_prod_right).const_mul _), integral_const_mul, hFQ]
    have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
    simp only [integral_const, hν1, one_smul]
    have h4 := integral_Fmaj_pow_le D hm
    have h5 : (0 : ℝ) ≤ T ^ (bp β - 1) := Real.rpow_nonneg D.hT.le _
    have h6 : (0 : ℝ) ≤ 2 ^ bp β := Real.rpow_nonneg (by norm_num) _
    have h7 := mul_le_mul_of_nonneg_left h4 h5
    have h8 := mul_le_mul_of_nonneg_left (add_le_add_left h7 (K ^ bp β)) h6
    linarith

end Majorant

end

end Papers.GomesUcer2026
