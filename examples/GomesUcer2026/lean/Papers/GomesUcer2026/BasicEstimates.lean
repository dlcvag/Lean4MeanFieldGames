/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicSlices

/-!
# The basic estimates (`prop:uinitial.and.m.bound`)

Step 3 of the proof (`main.tex` 1700–1703): the first estimate (`first-estimate`) bounds
`∫ m_0 u^-(0) + (1/C)(∫ m|Du|^α + ∫ m^β + ε ∫ |Du|^γ + |u_t|^γ)` by `C ∫ u^+(0) + C`, and the
second (`second-estimate`, at `s = 0`) bounds `∫ (u^+(0))^β′` by `C ∫ m^β + C`. Young's inequality
`x ≤ θ x^β′ + c_θ` closes the argument.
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

section Basic

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem integrable_slice_pos_pow {s : ℝ} (hs : s ∈ Icc 0 T) (u : SobolevGraph d T g) :
    Integrable (fun x => (max (sliceTrace D.hT g hs u x) 0) ^ bp β) (torusMeasure d) := by
  have hg : ENNReal.ofReal (bp β) ≤ g := by
    have := D.hg
    rw [this]
    exact ENNReal.ofReal_le_ofReal (gamma_gt D.hα D.hβ).le
  have hmem : MemLp (fun x => max (sliceTrace D.hT g hs u x) 0) (ENNReal.ofReal (bp β))
      (torusMeasure d) :=
    ((Lp.memLp (sliceTrace D.hT g hs u)).mono_exponent hg).pos_part
  have h := hmem.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (bp_pos D.hβ).le] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (le_max_right _ _)]

/-- The basic estimates, in the form of the paper's proposition `prop:uinitial.and.m.bound`,
with one constant for every `ε ∈ (0,1]` and every solution. -/
theorem basic_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C ∧
        (∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, (m z) ^ β ∂cylinderMeasure d T) ≤ C ∧
        ε * (∫ z, (‖dx u z‖ ^ gamma α β + |dt u z| ^ gamma α β) ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T) ≤ C ∧
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          (∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d) ≤ C := by
  obtain ⟨CE, hCE, hE⟩ := energy_estimate D
  obtain ⟨K, hK0, hK⟩ := exists_bound_uT D
  have hbp1 : 1 < bp β := bp_gt_one D.hβ
  have hbp0 : 0 ≤ bp β := by linarith
  have hDC := D.hC
  -- the constants of the slice bound: `Y0 ≤ c₁ + c₂ Xq`
  set c₂ : ℝ := 2 ^ bp β * (T ^ (bp β - 1) * (2 * D.C) ^ bp β) with hc₂
  set c₁ : ℝ := 2 ^ bp β * (K ^ bp β + T ^ (bp β - 1) * ((2 * D.C) ^ bp β * D.C)) with hc₁
  have hc₂0 : 0 ≤ c₂ := by
    have := D.hT
    positivity
  have hc₁0 : 0 ≤ c₁ := by
    have := D.hT
    positivity
  have hslice : ∀ (ε : ℝ) (m : CylinderLp d T b) (u : SobolevGraph d T g),
      Regularized D ε m u → ∀ s (hs : s ∈ Icc 0 T),
      (∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d) ≤
        c₁ + c₂ * ∫ z, (m z) ^ β ∂cylinderMeasure d T := by
    intro ε m u h s hs
    have := slice_pos_bound D h hK0 hK hs
    rw [hc₁, hc₂]
    nlinarith [this]
  -- Young: `x ≤ θ x^β′ + c_θ`
  obtain ⟨θ, hθ, hθ'⟩ := exists_small (r := CE ^ 2 * (c₂ + 1)) (s := 1 / 2)
    (by positivity) (by norm_num)
  obtain ⟨cθ, hcθ, hY⟩ := rpow_le_eps (e := 1) (r := bp β) one_pos hbp1 hθ
  set YB : ℝ := 2 * (c₁ + c₂ * CE ^ 2 * (cθ + 1)) with hYB
  set UB : ℝ := θ * YB + cθ with hUB
  set XB : ℝ := CE ^ 2 * (UB + 1) with hXB
  set CC : ℝ := (2 * D.C) ^ bp β * (XB + D.C) with hCC
  refine ⟨1 + (CE * UB + CE) + CE * (CE * UB + CE) + XB + CC + (c₁ + c₂ * XB), by positivity,
    fun ε hε hε1 m u h => ?_⟩
  have hm0 := h.1
  have hEh := hE ε hε hε1 m u h
  have hGT : (∫ z, (‖dx u z‖ ^ gamma α β + |dt u z| ^ gamma α β) ∂cylinderMeasure d T) =
      (∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T) +
        ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T :=
    integral_add (integrable_norm_dx_pow_gamma D u) (integrable_abs_dt_pow_gamma D u)
  have hneg := neg_dt_bound D h
  set Pq := ∫ z, m z * ‖dx u z‖ ^ α ∂cylinderMeasure d T with hPq
  set Xq := ∫ z, (m z) ^ β ∂cylinderMeasure d T with hXq
  set Gq := ∫ z, ‖dx u z‖ ^ gamma α β ∂cylinderMeasure d T with hGq
  set Tq := ∫ z, |dt u z| ^ gamma α β ∂cylinderMeasure d T with hTq
  set Nq := ∫ x, D.m₀ x * max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d with hNq
  set Uq := ∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d with hUq
  have hPq0 : 0 ≤ Pq := integral_nonneg_of_ae (by
    filter_upwards [(Lp.coeFn_nonneg m).2 hm0] with z hz
    exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))
  have hXq0 : 0 ≤ Xq := integral_nonneg_of_ae (by
    filter_upwards [(Lp.coeFn_nonneg m).2 hm0] with z hz
    exact Real.rpow_nonneg hz _)
  have hGq0 : 0 ≤ Gq := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hTq0 : 0 ≤ Tq := integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hNq0 : 0 ≤ Nq := integral_nonneg fun x =>
    mul_nonneg (D.m₀_nonnegative x) (le_max_right _ _)
  have hUq0 : 0 ≤ Uq := integral_nonneg fun x => le_max_right _ _
  have hεGT : 0 ≤ ε * (Gq + Tq) := mul_nonneg hε.le (add_nonneg hGq0 hTq0)
  -- consequences of the energy estimate
  have hdiv : (Pq + Xq + ε * (Gq + Tq)) / CE ≤ CE * Uq + CE := by linarith
  have hS : Pq + Xq + ε * (Gq + Tq) ≤ CE * (CE * Uq + CE) := by
    rw [div_le_iff₀ hCE] at hdiv
    linarith
  have hNle : Nq ≤ CE * Uq + CE := by
    have : 0 ≤ (Pq + Xq + ε * (Gq + Tq)) / CE := div_nonneg (by linarith) hCE.le
    linarith
  -- Young at the initial time
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT.le
  have hY0 := hslice ε m u h 0 hs0
  have hUle : Uq ≤ θ * (∫ x, (max (sliceTrace D.hT g hs0 u x) 0) ^ bp β ∂torusMeasure d) + cθ := by
    have h1 : Uq ≤ ∫ x, (θ * (max (sliceTrace D.hT g hs0 u x) 0) ^ bp β + cθ) ∂torusMeasure d := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => le_max_right _ _)
        (((integrable_slice_pos_pow D hs0 u).const_mul θ).add (integrable_const cθ)) ?_
      refine Eventually.of_forall fun x => ?_
      have := hY _ (le_max_right (sliceTrace D.hT g hs0 u x) 0)
      rw [Real.rpow_one] at this
      exact this
    rw [integral_add ((integrable_slice_pos_pow D hs0 u).const_mul θ) (integrable_const cθ),
      integral_const_mul, integral_const] at h1
    have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
    simp only [hν1, smul_eq_mul, one_mul] at h1
    exact h1
  -- the paper's order: first `∫ (u⁺(0))^β′ ≤ C ∫ u⁺(0) + C`, then Young
  have hS2 : Xq ≤ CE ^ 2 * (Uq + 1) := by
    have : CE * (CE * Uq + CE) = CE ^ 2 * (Uq + 1) := by ring
    linarith
  have hY0nn : 0 ≤ ∫ x, (max (sliceTrace D.hT g hs0 u x) 0) ^ bp β ∂torusMeasure d :=
    integral_nonneg fun x => Real.rpow_nonneg (le_max_right _ _) _
  set Y0 := ∫ x, (max (sliceTrace D.hT g hs0 u x) 0) ^ bp β ∂torusMeasure d with hY0def
  have hYle : Y0 ≤ YB := by
    have h1 : Y0 ≤ c₁ + c₂ * (CE ^ 2 * (Uq + 1)) := by
      have := mul_le_mul_of_nonneg_left hS2 hc₂0
      linarith
    have h3a : c₂ * CE ^ 2 * θ ≤ CE ^ 2 * (c₂ + 1) * θ := by
      nlinarith [mul_nonneg (sq_nonneg CE) hθ.le]
    have h3 : c₂ * CE ^ 2 * θ * Y0 ≤ 1 / 2 * Y0 :=
      mul_le_mul_of_nonneg_right (h3a.trans hθ') hY0nn
    have h4 := mul_le_mul_of_nonneg_left hUle (mul_nonneg hc₂0 (sq_nonneg CE))
    rw [hYB]
    linarith [h1, h3, h4]
  have hUB' : Uq ≤ UB := by
    have := mul_le_mul_of_nonneg_left hYle hθ.le
    rw [hUB]
    linarith [hUle]
  have hXle : Xq ≤ XB := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hUB' 1) (sq_nonneg CE)
    rw [hXB]
    linarith
  have hCEU : CE * Uq + CE ≤ CE * UB + CE := by
    have := mul_le_mul_of_nonneg_left hUB' hCE.le
    linarith
  have hUB0 : 0 ≤ UB := hUq0.trans hUB'
  have hXB0 : 0 ≤ XB := hXq0.trans hXle
  have hA0 : 0 ≤ CE * UB + CE := by have := mul_nonneg hCE.le hUB0; linarith
  have hB0 : 0 ≤ CE * (CE * UB + CE) := mul_nonneg hCE.le hA0
  have hCC0 : 0 ≤ CC := by
    rw [hCC]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hD0 : 0 ≤ c₁ + c₂ * XB := by have := mul_nonneg hc₂0 hXB0; linarith
  have hB1 : CE * (CE * Uq + CE) ≤ CE * (CE * UB + CE) :=
    mul_le_mul_of_nonneg_left hCEU hCE.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hNle, hCEU]
  · linarith
  · linarith
  · rw [hGT]
    linarith
  · have h1 : (2 * D.C) ^ bp β * (Xq + D.C) ≤ CC := by
      rw [hCC]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by linarith) _)
    linarith
  · intro s hs
    have h1 := hslice ε m u h s hs
    have h8 : c₂ * Xq ≤ c₂ * XB := mul_le_mul_of_nonneg_left hXle hc₂0
    linarith

/-- `prop:uepsi-lower-bound-B` (`main.tex` 1832–1852): the lower bound in `L¹`, uniformly in
time, under the positivity of `m_0`. -/
theorem lower_bound_B (hB : ∀ x, 0 < D.m₀ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          (∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d) ≤ C := by
  obtain ⟨CB, hCB, hbasic⟩ := basic_estimates D
  -- the positive minimum of `m₀`
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_univ (X := UnitAddTorus (Fin d))).exists_isMinOn
    ⟨(0 : UnitAddTorus (Fin d)), mem_univ _⟩ D.m₀_continuous.continuousOn
  have hmin : ∀ x, D.m₀ x₀ ≤ D.m₀ x := fun x => hx₀ (mem_univ x)
  have hmpos : 0 < D.m₀ x₀ := hB x₀
  have hDC := D.hC
  set κ : ℝ := (cylinderMeasure d T).real univ with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  refine ⟨CB / D.m₀ x₀ + D.C * (κ + CB + D.C) + 1, by positivity, ?_⟩
  intro ε hε hε1 m u h s hs
  obtain ⟨h1, h2, h3, -⟩ := hbasic ε hε hε1 m u h
  have hm := h.1
  have hFi : Integrable (Fmaj D m) (cylinderMeasure d T) :=
    (Fmaj_memLp D hm).integrable (by rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le)
  have hFi' : Integrable (Fmaj D m)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hFi
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 D.hT.le
  have hsl := slice_le_slice D hFi (Fmaj_nonneg D hm) (neg_dt_le_Fmaj D h) hs0 hs hs.1
  set Φ : UnitAddTorus (Fin d) → ℝ := fun x => ∫ r in Ioo (0 : ℝ) T, Fmaj D m (r, x) with hΦ
  have hΦi : Integrable Φ (torusMeasure d) := hFi'.integral_prod_right
  have hai : Integrable (fun x => sliceTrace D.hT g hs0 u x) (torusMeasure d) :=
    integrable_sliceTrace D hs0 u
  have hneg0 : Integrable (fun x => max (-(sliceTrace D.hT g hs0 u x)) 0) (torusMeasure d) :=
    hai.neg_part
  have hΦ0 : ∀ᵐ x ∂torusMeasure d, 0 ≤ Φ x := by
    filter_upwards [ae_ae_time (Fmaj_nonneg D hm)] with x hx
    exact integral_nonneg_of_ae hx
  have hpt : ∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d ≤
      ∫ x, (max (-(sliceTrace D.hT g hs0 u x)) 0 + Φ x) ∂torusMeasure d := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => le_max_right _ _)
      (hneg0.add hΦi) ?_
    filter_upwards [hsl, hΦ0] with x hx hΦx
    refine max_le ?_ (add_nonneg (le_max_right _ _) hΦx)
    have := le_max_left (-(sliceTrace D.hT g hs0 u x)) 0
    linarith
  rw [integral_add hneg0 hΦi] at hpt
  -- `∫ Φ = ∫ F ≤ C (κ + ∫ m^β + C)`
  have hFp : (∫ x, Φ x ∂torusMeasure d) = ∫ z, Fmaj D m z ∂cylinderMeasure d T :=
    (integral_prod_symm _ hFi').symm
  have hFle : ∫ z, Fmaj D m z ∂cylinderMeasure d T ≤ D.C * (κ + CB + D.C) := by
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
    have hint : Integrable (fun z => D.C * (1 + (m z) ^ β + D.V z ^ bp β))
        (cylinderMeasure d T) :=
      (((integrable_const 1).add hX).add hV).const_mul D.C
    have := integral_mono_ae hFi hint hpt2
    have hA1 : Integrable (fun z => 1 + (m z) ^ β) (cylinderMeasure d T) :=
      (integrable_const 1).add hX
    have e1 : ∫ z, (1 + (m z) ^ β + D.V z ^ bp β) ∂cylinderMeasure d T =
        (∫ z, (1 + (m z) ^ β) ∂cylinderMeasure d T) + ∫ z, D.V z ^ bp β ∂cylinderMeasure d T :=
      integral_add hA1 hV
    have e2 : ∫ z, (1 + (m z) ^ β) ∂cylinderMeasure d T =
        (∫ z : Q d, (1 : ℝ) ∂cylinderMeasure d T) + ∫ z, (m z) ^ β ∂cylinderMeasure d T :=
      integral_add (integrable_const 1) hX
    rw [integral_const_mul, e1, e2, integral_const] at this
    have hV' : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
    simp only [smul_eq_mul, mul_one] at this
    have h4 := mul_le_mul_of_nonneg_left (by linarith : κ + (∫ z, (m z) ^ β ∂cylinderMeasure d T) +
      ∫ z, D.V z ^ bp β ∂cylinderMeasure d T ≤ κ + CB + D.C) hDC.le
    linarith
  -- the initial time: `∫ u^-(0) ≤ (1/min m₀) ∫ m₀ u^-(0)`
  have hinit : ∫ x, max (-(sliceTrace D.hT g hs0 u x)) 0 ∂torusMeasure d ≤ CB / D.m₀ x₀ := by
    have hmeas : Integrable (fun x => D.m₀ x * max (-(sliceTrace D.hT g hs0 u x)) 0)
        (torusMeasure d) := by
      obtain ⟨M₀, -, hM₀⟩ := exists_bound_m₀ D
      exact hneg0.bdd_mul D.m₀_continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa using hM₀ x)
    have := integral_mono_of_nonneg
      (f := fun x => max (-(sliceTrace D.hT g hs0 u x)) 0)
      (Eventually.of_forall fun x => le_max_right _ _)
      (hmeas.div_const (D.m₀ x₀)) (Eventually.of_forall fun x => by
        rw [le_div_iff₀ hmpos, mul_comm]
        exact mul_le_mul_of_nonneg_right (hmin x) (le_max_right _ _))
    rw [integral_div] at this
    have h5 : (∫ x, D.m₀ x * max (-(sliceTrace D.hT g hs0 u x)) 0 ∂torusMeasure d) / D.m₀ x₀ ≤
        CB / D.m₀ x₀ := div_le_div_of_nonneg_right h1 hmpos.le
    linarith
  linarith

end Basic

end

end Papers.GomesUcer2026
