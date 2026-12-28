/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicEstimates

/-!
# The derivative estimates (`prop:Du.bound`)

`main.tex` 1862–1886: `∫ (u_t)^+ ≤ C` and `∫ |Du|^α ≤ C`, from the basic estimates and the bound
`∫ u^-(0) ≤ C` of `prop:uinitial.lower`. The initial lower bound is a hypothesis `hlow` here: it
is provided by `lower_bound_B` (case `m_0 > 0`) and, in the case `H(·,0,0) ≤ c`, by
`prop:uepsi-lower-bound-A`, which needs the Sobolev negative-part chain rule (L3 of the plan) and
is not yet available.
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

section Derivative

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem integrable_neg_dt_pow (u : SobolevGraph d T g) :
    Integrable (fun z => (max (-dt u z) 0) ^ bp β) (cylinderMeasure d T) := by
  have hg : ENNReal.ofReal (bp β) ≤ g := by
    have := D.hg
    rw [this]
    exact ENNReal.ofReal_le_ofReal (gamma_gt D.hα D.hβ).le
  have hmem : MemLp (fun z => max (-dt u z) 0) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    ((Lp.memLp (u.1 (some none))).mono_exponent hg).neg.pos_part
  have h := hmem.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (bp_pos D.hβ).le] at h
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Real.norm_of_nonneg (le_max_right _ _)]

/-- `∫_Q u_t = ∫ u_T - ∫ u(0,·)`, by Fubini and the fundamental theorem of calculus on
time lines. -/
theorem integral_dt_eq {u : SobolevGraph d T g}
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x) :
    ∫ z, dt u z ∂cylinderMeasure d T =
      ∫ x, (terminalValue D x - initialTrace D.hT g u x) ∂torusMeasure d := by
  have hgi : Integrable (dt u) ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    integrable_dt D u
  have h1 : ∫ z, dt u z ∂cylinderMeasure d T =
      ∫ x, (∫ r in Ioo (0 : ℝ) T, dt u (r, x)) ∂torusMeasure d :=
    (integral_prod_symm _ hgi)
  rw [h1]
  refine integral_congr_ae ?_
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT.le
  filter_upwards [slice_formula D hu hs0] with x hx
  have e1 : ∫ r in (0 : ℝ)..T, dt u (r, x) = ∫ r in Ioo (0 : ℝ) T, dt u (r, x) := by
    rw [intervalIntegral.integral_of_le D.hT.le, integral_Ioc_eq_integral_Ioo]
  have : initialTrace D.hT g u x = sliceTrace D.hT g hs0 u x := rfl
  rw [this, hx, ← e1]
  ring

/-- `ut-plus-bound` (`main.tex` 1872–1878). -/
theorem pos_dt_bound (hlow : ∃ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hlow
  obtain ⟨CB, hCB, hbasic⟩ := basic_estimates D
  obtain ⟨K, hK0, hK⟩ := exists_bound_uT D
  set κ : ℝ := (cylinderMeasure d T).real univ with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  refine ⟨|C₀| + K + κ + CB + 1, by positivity, fun ε hε hε1 m u h => ?_⟩
  obtain ⟨-, -, -, -, h5, -⟩ := hbasic ε hε hε1 m u h
  have hdti := integrable_dt D u
  have hnegi : Integrable (fun z => max (-dt u z) 0) (cylinderMeasure d T) := hdti.neg_part
  have e : ∫ z, max (dt u z) 0 ∂cylinderMeasure d T =
      (∫ z, dt u z ∂cylinderMeasure d T) + ∫ z, max (-dt u z) 0 ∂cylinderMeasure d T := by
    rw [← integral_add hdti hnegi]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rcases le_total 0 (dt u z) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (by linarith : -dt u z ≤ 0)]
    · simp [max_eq_right h0, max_eq_left (by linarith : 0 ≤ -dt u z)]
  rw [e, integral_dt_eq D h.2.1]
  -- `∫ u_T - ∫ tr₀ ≤ K + ∫ u^-(0)`
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT.le
  have hai := integrable_sliceTrace D hs0 u
  have hTi : Integrable (fun x => terminalValue D x) (torusMeasure d) := by
    refine (integrable_const K).mono' ?_ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hK x)
    exact (D.uT.contDiff.continuous.measurable.comp
      (measurable_const.prodMk (torusSection_measurable d))).aestronglyMeasurable
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have h1 : (∫ x, (terminalValue D x - initialTrace D.hT g u x) ∂torusMeasure d) ≤
      K + ∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d := by
    have hneg := hai.neg_part
    have hsum : Integrable (fun x => K + max (-(initialTrace D.hT g u x)) 0) (torusMeasure d) :=
      (integrable_const K).add hneg
    have hdiff : Integrable (fun x => terminalValue D x - initialTrace D.hT g u x)
        (torusMeasure d) := hTi.sub hai
    have := integral_mono hdiff hsum (fun x => by
      have h2 := (le_abs_self (terminalValue D x)).trans (hK x)
      have h3 := le_max_left (-(initialTrace D.hT g u x)) 0
      show terminalValue D x - initialTrace D.hT g u x ≤ K + max (-(initialTrace D.hT g u x)) 0
      linarith)
    rw [integral_add (integrable_const K) hneg, integral_const] at this
    simp only [hν1, smul_eq_mul, one_mul] at this
    exact this
  have h2 : (∫ z, max (-dt u z) 0 ∂cylinderMeasure d T) ≤
      κ + ∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T := by
    have hsum : Integrable (fun z => 1 + (max (-dt u z) 0) ^ bp β) (cylinderMeasure d T) :=
      (integrable_const 1).add (integrable_neg_dt_pow D u)
    have := integral_mono hnegi hsum
      (fun z => by
        show max (-dt u z) 0 ≤ 1 + (max (-dt u z) 0) ^ bp β
        have h0 := le_max_right (-dt u z) 0
        rcases le_total (max (-dt u z) 0) 1 with hle | hle
        · linarith [Real.rpow_nonneg h0 (bp β)]
        · have := Real.rpow_le_rpow_of_exponent_le hle (bp_gt_one D.hβ).le
          rw [Real.rpow_one] at this
          linarith [Real.rpow_nonneg h0 (bp β)])
    rw [integral_add (integrable_const 1) (integrable_neg_dt_pow D u), integral_const] at this
    simpa [hκ] using this
  have := hC₀ ε hε hε1 m u h
  have := le_abs_self C₀
  linarith

/-- `∫ C (m^(β-1) + V) ≤ C (|Q| + ∫ m^β + C)`. -/
theorem integral_Fmaj_le {m : CylinderLp d T b} (hm : 0 ≤ m) :
    ∫ z, Fmaj D m z ∂cylinderMeasure d T ≤
      D.C * ((cylinderMeasure d T).real univ + (∫ z, (m z) ^ β ∂cylinderMeasure d T) + D.C) := by
  have hDC := D.hC
  have hFi : Integrable (Fmaj D m) (cylinderMeasure d T) :=
    (Fmaj_memLp D hm).integrable (by rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le)
  have hX := integrable_m_ae_nonneg D hm
  have hV := integrable_V_rpow D
  have hpt2 : ∀ᵐ z ∂cylinderMeasure d T, Fmaj D m z ≤ D.C * (1 + (m z) ^ β + D.V z ^ bp β) := by
    filter_upwards [(Lp.coeFn_nonneg m).2 hm, D.potential_one] with z hz hV1
    unfold Fmaj
    refine mul_le_mul_of_nonneg_left ?_ hDC.le
    have hm1 : (m z) ^ (β - 1) ≤ 1 + (m z) ^ β := by
      rcases le_total (m z) 1 with hle | hle
      · have : (m z) ^ (β - 1) ≤ 1 := Real.rpow_le_one hz hle (by linarith [D.hβ])
        linarith [Real.rpow_nonneg hz β]
      · have : (m z) ^ (β - 1) ≤ (m z) ^ β :=
          Real.rpow_le_rpow_of_exponent_le hle (by linarith)
        linarith
    have hV2 : D.V z ≤ D.V z ^ bp β := by
      have := Real.rpow_le_rpow_of_exponent_le hV1 (bp_gt_one D.hβ).le
      simpa using this
    linarith
  have hA1 : Integrable (fun z => 1 + (m z) ^ β) (cylinderMeasure d T) :=
    (integrable_const 1).add hX
  have hint : Integrable (fun z => D.C * (1 + (m z) ^ β + D.V z ^ bp β))
      (cylinderMeasure d T) := (hA1.add hV).const_mul D.C
  have := integral_mono_ae hFi hint hpt2
  have e1 : ∫ z, (1 + (m z) ^ β + D.V z ^ bp β) ∂cylinderMeasure d T =
      (∫ z, (1 + (m z) ^ β) ∂cylinderMeasure d T) + ∫ z, D.V z ^ bp β ∂cylinderMeasure d T :=
    integral_add hA1 hV
  have e2 : ∫ z, (1 + (m z) ^ β) ∂cylinderMeasure d T =
      (∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d T) + ∫ z, (m z) ^ β ∂cylinderMeasure d T :=
    integral_add (integrable_const 1) hX
  rw [integral_const_mul, e1, e2, integral_const] at this
  have hV' : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
  simp only [smul_eq_mul, mul_one] at this
  have h4 := mul_le_mul_of_nonneg_left (by linarith : (cylinderMeasure d T).real univ +
    (∫ z, (m z) ^ β ∂cylinderMeasure d T) + ∫ z, D.V z ^ bp β ∂cylinderMeasure d T ≤
    (cylinderMeasure d T).real univ + (∫ z, (m z) ^ β ∂cylinderMeasure d T) + D.C) hDC.le
  linarith

/-- `Du-alpha-upper-bound:hjb+Hlower` (`main.tex` 1880–1886). -/
theorem du_pointwise {ε : ℝ} {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (h : Regularized D ε m u) :
    ∀ᵐ z ∂cylinderMeasure d T,
      ‖dx u z‖ ^ α ≤ D.C * max (dt u z) 0 + D.C * Fmaj D m z := by
  filter_upwards [hj_complementarity D h, (Lp.coeFn_nonneg m).2 h.1, D.growth] with z hjz hmz hg
  have hMnn : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz
  have h1 := (hg (dx u z) (Real.toNNReal (m z))).2.2
  rw [hMnn] at h1
  have h0 := hjz.1
  unfold hj at h0
  unfold Fmaj
  have hC := D.hC
  have h2 : ‖dx u z‖ ^ α / D.C ≤ dt u z + D.C * ((m z) ^ (β - 1) + D.V z) := by linarith
  have h3 : ‖dx u z‖ ^ α ≤ D.C * (dt u z + D.C * ((m z) ^ (β - 1) + D.V z)) := by
    rw [div_le_iff₀ hC] at h2
    linarith
  have h4 := mul_le_mul_of_nonneg_left (le_max_left (dt u z) 0) hC.le
  nlinarith [h3, h4]

theorem du_bound (hlow : ∃ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C := by
  obtain ⟨C₁, hC₁, hpos⟩ := pos_dt_bound D hlow
  obtain ⟨CB, hCB, hbasic⟩ := basic_estimates D
  have hDC := D.hC
  set κ : ℝ := (cylinderMeasure d T).real univ with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  refine ⟨D.C * C₁ + D.C * (D.C * (κ + CB + D.C)) + 1, by positivity, fun ε hε hε1 m u h => ?_⟩
  obtain ⟨-, -, h3, -⟩ := hbasic ε hε hε1 m u h
  have hm := h.1
  have hFi : Integrable (Fmaj D m) (cylinderMeasure d T) :=
    (Fmaj_memLp D hm).integrable (by rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le)
  have hposi : Integrable (fun z => max (dt u z) 0) (cylinderMeasure d T) :=
    (integrable_dt D u).pos_part
  have hsum : Integrable (fun z => D.C * max (dt u z) 0 + D.C * Fmaj D m z)
      (cylinderMeasure d T) := (hposi.const_mul D.C).add (hFi.const_mul D.C)
  have h1 := integral_mono_ae (integrable_norm_dx_pow_alpha D u) hsum (du_pointwise D h)
  have e : ∫ z, (D.C * max (dt u z) 0 + D.C * Fmaj D m z) ∂cylinderMeasure d T =
      D.C * (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) +
        D.C * ∫ z, Fmaj D m z ∂cylinderMeasure d T := by
    rw [integral_add (hposi.const_mul D.C) (hFi.const_mul D.C), integral_const_mul,
      integral_const_mul]
  rw [e] at h1
  have h2 := hpos ε hε hε1 m u h
  have h4 := integral_Fmaj_le D hm
  have h5 : D.C * ∫ z, Fmaj D m z ∂cylinderMeasure d T ≤ D.C * (D.C * (κ + CB + D.C)) :=
    mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left (by linarith) hDC.le)) hDC.le
  have h6 := mul_le_mul_of_nonneg_left h2 hDC.le
  linarith

/-- `prop:Du.bound` in the case `m_0 > 0`, without the bulk `L¹` bound of `|u|`: the first two
conclusions of the plan's `derivative_estimates`. -/
theorem derivative_estimates_B (hB : ∀ x, 0 < D.m₀ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C := by
  obtain ⟨C₀, hC₀, hlowB⟩ := lower_bound_B D hB
  have hlow : ∃ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C₀ :=
    ⟨C₀, fun ε hε hε1 m u h => hlowB ε hε hε1 m u h 0 (left_mem_Icc.2 D.hT.le)⟩
  obtain ⟨C₁, hC₁, h₁⟩ := pos_dt_bound D hlow
  obtain ⟨C₂, hC₂, h₂⟩ := du_bound D hlow
  exact ⟨C₁ + C₂, by positivity, fun ε hε hε1 m u h =>
    ⟨(h₁ ε hε hε1 m u h).trans (by linarith), (h₂ ε hε hε1 m u h).trans (by linarith)⟩⟩

end Derivative

end

end Papers.GomesUcer2026
