/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJGlobalSecond

/-!
# The smoothing form of the second-derivative bound

Third file of the packet `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` (plan in `ViscousHJGlobalSecond.lean`).

`hj_second_derivative_smoothing`: for a classical solution of `u_t + λ u + H(x, Du) = ε Δu` on
`ℝⁿ × [0, T]` with `‖Du‖ ≤ R`, and `C₁ ≥ ‖DH‖` on `ℝⁿ × B(0, R)`, for every `t ∈ [r_*, T]`,
`r_* = smoothTime n ε C₁ = ε / (64 c₁² (1 + C₁)²)` (`c₁ = 2^{n/2}`):
`‖D²u(x, t)‖ ≤ smoothConst n ε λ R C₁ = r_*^{-1/2} (2 c R + 4 A r_*)`, where `c = c₁ ε^{-1/2}` and
`A = c (λ R + C₁)`.  The bound does not involve `D²u₀`, `T` or `‖u‖`.  It is the form that the
static equation needs for `t → ∞`.

**The route.**  The Duhamel formula from time `t - r_*` (a time translate, `shift0`) gives, as in
`closed_dx2_norm_le`,
`‖D²w(s)‖ ≤ c₁ (ε s)^{-1/2} R + c₁ ∫₀ˢ (ε (s - σ))^{-1/2} (e₀ + C₁ ‖D²w(σ)‖) dσ`
on `(0, r_*]`: the free term is now `D S(s) ∂_e w(0)`, bounded by the gradient bound `R` at the cost
of a factor `s^{-1/2}` (`closed_free_le_R`).  With `Y = sup_s √s ‖D²w(s)‖` (finite, since `D²w` is
bounded) one has `‖D²w(σ)‖ ≤ Y σ^{-1/2}`, and `∫₀ˢ (s - σ)^{-1/2} σ^{-1/2} dσ ≤ 4` (from
`√s ≤ √σ + √(s - σ)`), so `√s ‖D²w(s)‖ ≤ c R + 2 A s + 4 c C₁ √s Y`.  The choice of `r_*` makes
`4 c C₁ √r_* ≤ 1/2`; taking the supremum in `s` gives `Y ≤ 2 c R + 4 A r_*`, and `‖D²w(r_*)‖ ≤
r_*^{-1/2} Y`.  No Grönwall inequality is needed: the singular free term would not fit the form of
`weaklySingular_gronwall`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators Interval

noncomputable section

namespace PDEBase.Parabolic

section Elementary

theorem rpow_neg_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

/-- `u^{-1/2} σ^{-1/2} ≤ (σ + u)^{-1/2} (σ^{-1/2} + u^{-1/2})` (from `√(σ + u) ≤ √σ + √u`). -/
theorem rpow_mul_le {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) (hs : 0 < σ + u) :
    u ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) ≤
      (σ + u) ^ (-(1 / 2 : ℝ)) * (σ ^ (-(1 / 2 : ℝ)) + u ^ (-(1 / 2 : ℝ))) := by
  rw [rpow_neg_half_eq hσ, rpow_neg_half_eq hu, rpow_neg_half_eq hs.le]
  have ha : 0 ≤ √u := Real.sqrt_nonneg _
  have hb : 0 ≤ √σ := Real.sqrt_nonneg _
  have hc : 0 < √(σ + u) := Real.sqrt_pos.2 hs
  have hcab : √(σ + u) ≤ √u + √σ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hσ, mul_nonneg ha hb]
  rcases ha.eq_or_lt with h0 | hapos
  · rw [← h0]
    simp only [inv_zero, zero_mul, add_zero]
    positivity
  rcases hb.eq_or_lt with h0 | hbpos
  · rw [← h0]
    simp only [inv_zero, mul_zero, zero_add]
    positivity
  have h1 : (√u + √σ)⁻¹ ≤ (√(σ + u))⁻¹ := inv_anti₀ hc hcab
  calc (√u)⁻¹ * (√σ)⁻¹ = (√u + √σ)⁻¹ * ((√σ)⁻¹ + (√u)⁻¹) := by
        field_simp
    _ ≤ (√(σ + u))⁻¹ * ((√σ)⁻¹ + (√u)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

theorem integral_inv_sqrt_zero {s : ℝ} (hs : 0 ≤ s) :
    ∫ σ in (0 : ℝ)..s, σ ^ (-(1 / 2 : ℝ)) = 2 * √s := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  have h : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

theorem integral_inv_sqrt_sub {s : ℝ} (hs : 0 ≤ s) :
    ∫ σ in (0 : ℝ)..s, (s - σ) ^ (-(1 / 2 : ℝ)) = 2 * √s := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
    (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) s
  simp only [sub_self, sub_zero] at this
  rw [this]
  exact integral_inv_sqrt_zero hs

/-- The bound of the Duhamel integral for a forcing with the profile `ζ(σ) ≤ Y σ^{-1/2}`:
`∫₀ˢ (ε (s - σ))^{-1/2} (e₀ + C₁ ζ(σ)) dσ ≤ ε^{-1/2} (2 e₀ √s + 4 C₁ Y)`. -/
theorem integral_forcing_le {ε e0 C1 Y s : ℝ} (hε : 0 < ε) (he0 : 0 ≤ e0) (hC1 : 0 ≤ C1)
    (hY : 0 ≤ Y) (hs : 0 < s) {ζ : ℝ → ℝ} (hζm : Measurable ζ)
    (hζ : ∀ σ ∈ Icc (0 : ℝ) s, 0 ≤ ζ σ ∧ ζ σ ≤ Y * σ ^ (-(1 / 2 : ℝ))) :
    ∫ σ in (0 : ℝ)..s, (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ) ≤
      ε ^ (-(1 / 2 : ℝ)) * (2 * e0 * √s + 4 * C1 * Y) := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hs0 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.le _
  have hε0 : 0 ≤ ε ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C1 * Y * s ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKs : K * √s = C1 * Y := by
    rw [hK, rpow_neg_half_eq hs.le]
    field_simp
  have hg1 : IntervalIntegrable (fun σ : ℝ => (s - σ) ^ (-(1 / 2 : ℝ))) volume 0 s := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := -(1 / 2 : ℝ))
      (by norm_num)).comp_sub_left s
    simpa using this.symm
  have hg2 : IntervalIntegrable (fun σ : ℝ => σ ^ (-(1 / 2 : ℝ))) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hGint : IntervalIntegrable (fun σ : ℝ => ε ^ (-(1 / 2 : ℝ)) *
      ((e0 + K) * (s - σ) ^ (-(1 / 2 : ℝ)) + K * σ ^ (-(1 / 2 : ℝ)))) volume 0 s :=
    (((hg1.const_mul (e0 + K)).add (hg2.const_mul K)).const_mul _)
  have hfm : Measurable (fun σ : ℝ => (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ)) :=
    ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _).mul
      (measurable_const.add (measurable_const.mul hζm))
  have hle : ∀ σ ∈ Icc (0 : ℝ) s, (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ) ≤
      ε ^ (-(1 / 2 : ℝ)) * ((e0 + K) * (s - σ) ^ (-(1 / 2 : ℝ)) + K * σ ^ (-(1 / 2 : ℝ))) := by
    intro σ hσ
    obtain ⟨hζ0, hζY⟩ := hζ σ hσ
    have hsσ : 0 ≤ s - σ := by linarith [hσ.2]
    have h1 : (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) * (s - σ) ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow hε.le hsσ
    have hA : 0 ≤ (s - σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hsσ _
    have hB : 0 ≤ σ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hσ.1 _
    have hL1 := rpow_mul_le hσ.1 hsσ (by linarith : 0 < σ + (s - σ))
    rw [add_sub_cancel] at hL1
    have h3 : e0 * (s - σ) ^ (-(1 / 2 : ℝ)) +
        C1 * Y * ((s - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) ≤
        (e0 + K) * (s - σ) ^ (-(1 / 2 : ℝ)) + K * σ ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hC1 hY)
      rw [hK]
      nlinarith [this]
    have h4 : (s - σ) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ) ≤
        (s - σ) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * (Y * σ ^ (-(1 / 2 : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hA
      have := mul_le_mul_of_nonneg_left hζY hC1
      linarith
    rw [h1]
    calc ε ^ (-(1 / 2 : ℝ)) * (s - σ) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ)
        = ε ^ (-(1 / 2 : ℝ)) * ((s - σ) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ)) := by ring
      _ ≤ ε ^ (-(1 / 2 : ℝ)) * ((s - σ) ^ (-(1 / 2 : ℝ)) *
            (e0 + C1 * (Y * σ ^ (-(1 / 2 : ℝ))))) := mul_le_mul_of_nonneg_left h4 hε0
      _ = ε ^ (-(1 / 2 : ℝ)) * (e0 * (s - σ) ^ (-(1 / 2 : ℝ)) +
            C1 * Y * ((s - σ) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hε0
  have hfint : IntervalIntegrable (fun σ : ℝ => (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) *
      (e0 + C1 * ζ σ)) volume 0 s := by
    refine hGint.mono_fun' hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun σ hσ => ?_)
    rw [Set.uIoc_of_le hs.le] at hσ
    have hσ' : σ ∈ Icc (0 : ℝ) s := ⟨hσ.1.le, hσ.2⟩
    obtain ⟨hζ0, -⟩ := hζ σ hσ'
    have hsσ : 0 ≤ s - σ := by linarith [hσ.2]
    have : 0 ≤ (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) * (e0 + C1 * ζ σ) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hε.le hsσ) _)
        (add_nonneg he0 (mul_nonneg hC1 hζ0))
    beta_reduce
    rw [Real.norm_of_nonneg this]
    exact hle σ hσ'
  have hmono := intervalIntegral.integral_mono_on hs.le hfint hGint hle
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hg1.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_sqrt_sub hs.le, integral_inv_sqrt_zero hs.le]
  congr 1
  nlinarith [hKs]

end Elementary

section Smoothing

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The smoothing time `r_* = ε / (64 c₁² (1 + C₁)²)`, `c₁ = 2^{n/2}`. -/
def smoothTime (n : ℕ) (ε C1 : ℝ) : ℝ :=
  ε / (64 * (2 ^ ((n : ℝ) / 2)) ^ 2 * (1 + C1) ^ 2)

/-- The constant of the smoothing bound: `r_*^{-1/2} (2 c R + 4 c (λ R + C₁) r_*)`,
`c = c₁ ε^{-1/2}`. -/
def smoothConst (n : ℕ) (ε lam R C1 : ℝ) : ℝ :=
  smoothTime n ε C1 ^ (-(1 / 2 : ℝ)) *
    (2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * R) +
      4 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * smoothTime n ε C1)

/-- The free term of `D²u(x, t)(e', e)` from the gradient bound: at most
`c₁ (ε t)^{-1/2} R ‖e‖ ‖e'‖`. -/
theorem closed_free_le_R (hε : 0 < ε) {T' A0 A1 A2 R : ℝ} (hT' : 0 < T')
    {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ R) (x : Eucl n) {t : ℝ} (ht : 0 < t)
    (e e' : Eucl n) :
    |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'| ≤
      (2 ^ ((n : ℝ) / 2) / √(ε * t) * R) * ‖e‖ * ‖e'‖ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T' := ⟨le_rfl, hT'.le⟩
  have hg1 : ContDiff ℝ 1 (fun y => dx1 u y 0 e) :=
    ((hu.smooth 0 h0).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hM1 : ∀ y, ‖dx1 u y 0 e‖ ≤ R * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hR y 0 h0) (norm_nonneg _))
  have hfd := (heatCauchy_fderiv_norm_le hg1.continuous hM1 x (mul_pos hε ht)).2
  calc |fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'|
      ≤ ‖fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x e'‖ :=
        (Real.norm_eq_abs _).symm.le
    _ ≤ ‖fderiv ℝ (fun z' => heatCauchy (fun y => dx1 u y 0 e) z' (ε * t)) x‖ * ‖e'‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 ^ ((n : ℝ) / 2) / √(ε * t) * (R * ‖e‖)) * ‖e'‖ :=
        mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
    _ = (2 ^ ((n : ℝ) / 2) / √(ε * t) * R) * ‖e‖ * ‖e'‖ := by ring

theorem smoothTime_pos {C1 : ℝ} (hε : 0 < ε) (hC1 : 0 ≤ C1) : 0 < smoothTime n ε C1 := by
  unfold smoothTime
  positivity

/-- The smallness that makes the absorption work: `4 c C₁ √r_* ≤ 1/2`. -/
theorem smoothTime_small {C1 : ℝ} (hε : 0 < ε) (hC1 : 0 ≤ C1) :
    4 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * C1) * √(smoothTime n ε C1) ≤ 1 / 2 := by
  have hc1 : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have hpos : 0 < 8 * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + C1) := by positivity
  have hr : smoothTime n ε C1 = (√ε / (8 * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + C1))) ^ 2 := by
    unfold smoothTime
    rw [div_pow, Real.sq_sqrt hε.le]
    field_simp
    ring
  rw [hr, Real.sqrt_sq (by positivity), rpow_neg_half_eq hε.le]
  have : 4 * (2 ^ ((n : ℝ) / 2) * (√ε)⁻¹ * C1) *
      (√ε / (8 * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 + C1))) = C1 / (2 * (1 + C1)) := by
    field_simp
    ring
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The core of the smoothing estimate**: on a window of length `r = r_*`, a classical solution
with `‖Dw‖ ≤ R` has `‖D²w(·, r)‖ ≤ smoothConst`. -/
theorem smoothing_window (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ContDiff ℝ 2 (hamF H)) {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2) (hR0 : 0 ≤ R)
    (hC1 : 0 ≤ C1) {r A0 A1 A2 : ℝ} (hr : r = smoothTime n ε C1) {w : Eucl n × ℝ → ℝ}
    (hw : IsClosedHJSolution ε lam H r w A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) r, ‖dx1 w x t‖ ≤ R) (x : Eucl n) :
    ‖dx2 w x r‖ ≤ smoothConst n ε lam R C1 := by
  have hr0 : 0 < r := hr ▸ smoothTime_pos hε hC1
  have hsmall := smoothTime_small (n := n) hε hC1
  rw [← hr] at hsmall
  have hconst : smoothConst n ε lam R C1 = r ^ (-(1 / 2 : ℝ)) *
      (2 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * R) +
        4 * (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * (lam * R + C1)) * r) := by
    unfold smoothConst; rw [← hr]
  rw [hconst]
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = 2 ^ ((n : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = c1 * ε ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hc1def, ← hcdef] at hsmall ⊢
  have hc10 : 0 ≤ c1 := by rw [hc1def]; positivity
  have hc0 : 0 ≤ c := by rw [hcdef]; exact mul_nonneg hc10 (Real.rpow_nonneg hε.le _)
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans (hw.bound2 0 0 ⟨le_rfl, hr0.le⟩)
  have hzm : Measurable (secondSup r w) := hw.measurable_secondSup hr0.le
  have hz0 : ∀ s, 0 ≤ secondSup r w s := hw.secondSup_nonneg hr0.le
  have hzA : ∀ s, secondSup r w s ≤ A2 := hw.secondSup_le_A2 hr0.le
  -- the weighted supremum
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ⨆ s : Ioc (0 : ℝ) r, √(s : ℝ) * secondSup r w s := ⟨_, rfl⟩
  have hbdd : BddAbove (range fun s : Ioc (0 : ℝ) r => √(s : ℝ) * secondSup r w s) := by
    refine ⟨√r * A2, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact mul_le_mul (Real.sqrt_le_sqrt s.2.2) (hzA _) (hz0 _) (Real.sqrt_nonneg _)
  have hYle : ∀ s ∈ Ioc (0 : ℝ) r, √s * secondSup r w s ≤ Y := fun s hs => by
    rw [hY]; exact le_ciSup hbdd ⟨s, hs⟩
  have hY0 : 0 ≤ Y := (mul_nonneg (Real.sqrt_nonneg _) (hz0 r)).trans (hYle r ⟨hr0, le_rfl⟩)
  -- the profile
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ → ℝ, ζ = fun σ => min A2 (Y * σ ^ (-(1 / 2 : ℝ))) := ⟨_, rfl⟩
  have hζm : Measurable ζ := by
    rw [hζdef]
    exact measurable_const.min (measurable_const.mul (measurable_id.pow_const _))
  have hζ0 : ∀ σ, 0 ≤ σ → 0 ≤ ζ σ := fun σ hσ => by
    rw [hζdef]; exact le_min hA2 (mul_nonneg hY0 (Real.rpow_nonneg hσ _))
  have hζY : ∀ σ, ζ σ ≤ Y * σ ^ (-(1 / 2 : ℝ)) := fun σ => by rw [hζdef]; exact min_le_right _ _
  have hζA : ∀ σ, ζ σ ≤ A2 := fun σ => by rw [hζdef]; exact min_le_left _ _
  have hzζ : ∀ y : Eucl n, ∀ σ : ℝ, 0 < σ → σ ≤ r → ‖dx2 w y σ‖ ≤ ζ σ := by
    intro y σ hσ hσr
    have h1 := hw.le_secondSup hr0.le y ⟨hσ.le, hσr⟩
    have h2 : secondSup r w σ ≤ Y * σ ^ (-(1 / 2 : ℝ)) := by
      have hsq : 0 < √σ := Real.sqrt_pos.2 hσ
      rw [rpow_neg_half_eq hσ.le]
      calc secondSup r w σ = (√σ * secondSup r w σ) * (√σ)⁻¹ := by field_simp
        _ ≤ Y * (√σ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hYle σ ⟨hσ, hσr⟩) (by positivity)
    rw [hζdef]
    exact le_min (h1.trans (hzA σ)) (h1.trans h2)
  have hzb : ∃ Zb : ℝ, ∀ s ∈ Icc (0 : ℝ) r, |ζ s| ≤ Zb :=
    ⟨A2, fun s hs => by rw [abs_of_nonneg (hζ0 s hs.1)]; exact hζA s⟩
  have hz0' : ∀ s ∈ Icc (0 : ℝ) r, 0 ≤ ζ s := fun s hs => hζ0 s hs.1
  have he0 : 0 ≤ lam * R + C1 := add_nonneg (mul_nonneg hlam hR0) hC1
  -- the main inequality for fixed `s`
  have hkey : ∀ s ∈ Ioc (0 : ℝ) r, √s * secondSup r w s ≤
      c * R + 2 * (c * (lam * R + C1)) * s + 4 * (c * C1) * √s * Y := by
    intro s hs
    have hsq : 0 < √s := Real.sqrt_pos.2 hs.1
    have hεs : 0 < ε * s := mul_pos hε hs.1
    have hF : 0 ≤ c1 / √(ε * s) * R := by positivity
    have hint := integral_forcing_le hε he0 hC1 hY0 hs.1 hζm
      (fun σ hσ => ⟨hζ0 σ hσ.1, hζY σ⟩)
    have hmainx : ∀ x' : Eucl n, ‖dx2 w x' s‖ ≤ c1 / √(ε * s) * R + c1 *
        ∫ σ in (0 : ℝ)..s, (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) * (lam * R + C1 + C1 * ζ σ) := by
      intro x'
      have := closed_dx2_norm_le hn hε hlam hH hb hr0 hw hR hζm hz0' hzb
        (fun y σ hσ hσr => hzζ y σ hσ hσr) x' hs hF
        (fun e e' => by rw [hc1def]; exact closed_free_le_R hε hr0 hw hR x' hs.1 e e')
      rw [← hc1def] at this
      exact this
    have hzs : secondSup r w s ≤ c1 / √(ε * s) * R +
        c * (2 * (lam * R + C1) * √s + 4 * C1 * Y) := by
      have hz_s : secondSup r w s = ⨆ x' : Eucl n, ‖dx2 w x' s‖ := by
        simp only [secondSup, clampTime_of_mem (⟨hs.1.le, hs.2⟩ : s ∈ Icc (0 : ℝ) r)]
      rw [hz_s]
      refine ciSup_le fun x' => (hmainx x').trans ?_
      have h1 : c1 * ∫ σ in (0 : ℝ)..s, (ε * (s - σ)) ^ (-(1 / 2 : ℝ)) *
          (lam * R + C1 + C1 * ζ σ) ≤
          c1 * (ε ^ (-(1 / 2 : ℝ)) * (2 * (lam * R + C1) * √s + 4 * C1 * Y)) :=
        mul_le_mul_of_nonneg_left hint hc10
      rw [hcdef]
      nlinarith [h1]
    have hsF : √s * (c1 / √(ε * s) * R) = c * R := by
      rw [Real.sqrt_mul hε.le, hcdef, rpow_neg_half_eq hε.le]
      field_simp
    have hss : √s * √s = s := Real.mul_self_sqrt hs.1.le
    calc √s * secondSup r w s ≤ √s * (c1 / √(ε * s) * R +
          c * (2 * (lam * R + C1) * √s + 4 * C1 * Y)) :=
          mul_le_mul_of_nonneg_left hzs hsq.le
      _ = √s * (c1 / √(ε * s) * R) +
          c * (2 * (lam * R + C1) * (√s * √s) + 4 * C1 * √s * Y) := by ring
      _ = c * R + 2 * (c * (lam * R + C1)) * s + 4 * (c * C1) * √s * Y := by
          rw [hsF, hss]; ring
  -- absorption
  have hYineq : Y ≤ c * R + 2 * (c * (lam * R + C1)) * r + Y / 2 := by
    haveI : Nonempty (Ioc (0 : ℝ) r) := ⟨⟨r, hr0, le_rfl⟩⟩
    rw [hY]
    refine ciSup_le fun s => ?_
    have h1 := hkey s s.2
    have hs1 : (s : ℝ) ≤ r := s.2.2
    have hsq' : √(s : ℝ) ≤ √r := Real.sqrt_le_sqrt hs1
    have t1 : 2 * (c * (lam * R + C1)) * (s : ℝ) ≤ 2 * (c * (lam * R + C1)) * r :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    have t2 : 4 * (c * C1) * √(s : ℝ) * Y ≤ 4 * (c * C1) * √r * Y := by
      have : 0 ≤ 4 * (c * C1) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq' this) hY0
    have t3 : 4 * (c * C1) * √r * Y ≤ Y / 2 := by
      have := mul_le_mul_of_nonneg_right hsmall hY0
      linarith
    linarith
  have hYfin : Y ≤ 2 * (c * R) + 4 * (c * (lam * R + C1)) * r := by linarith
  -- the value at `s = r`
  have hsqr : 0 < √r := Real.sqrt_pos.2 hr0
  have hz_r : secondSup r w r ≤ r ^ (-(1 / 2 : ℝ)) * Y := by
    rw [rpow_neg_half_eq hr0.le]
    calc secondSup r w r = (√r * secondSup r w r) * (√r)⁻¹ := by field_simp
      _ ≤ Y * (√r)⁻¹ :=
        mul_le_mul_of_nonneg_right (hYle r ⟨hr0, le_rfl⟩) (by positivity)
      _ = (√r)⁻¹ * Y := by ring
  calc ‖dx2 w x r‖ ≤ secondSup r w r := hw.le_secondSup hr0.le x ⟨hr0.le, le_rfl⟩
    _ ≤ r ^ (-(1 / 2 : ℝ)) * Y := hz_r
    _ ≤ r ^ (-(1 / 2 : ℝ)) * (2 * (c * R) + 4 * (c * (lam * R + C1)) * r) :=
        mul_le_mul_of_nonneg_left hYfin (Real.rpow_nonneg hr0.le _)

/-- **The smoothing form of the second-derivative bound.**  Let `u` be a classical solution of
`u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, T]` (`u`, `Du`, `D²u` continuous and bounded up to
`t = 0`), `H ∈ C²`, `‖Du‖ ≤ R`, `C₁ ≥ ‖DH‖` on `ℝⁿ × B(0, R)`.  Then for every
`t ∈ [r_*, T]`, `r_* = smoothTime n ε C₁`, `‖D²u(x, t)‖ ≤ smoothConst n ε λ R C₁`: the constant
depends on neither `D²u₀`, nor `T`, nor `‖u‖`.  Role in the chain: the bounds for `D²u` and `D³u`
that are uniform in time for the static equation (stage 5), obtained as `t → ∞`. -/
theorem hj_second_derivative_smoothing (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ContDiff ℝ 2 (hamF H)) {R C0 C1 C2 : ℝ} (hb : HamBounds H R C0 C1 C2)
    {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (hR : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx1 u x t‖ ≤ R) :
    ∀ x : Eucl n, ∀ t ∈ Icc (smoothTime n ε C1) T, ‖dx2 u x t‖ ≤ smoothConst n ε lam R C1 := by
  intro x t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 0 h0)
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (hb 0 0 (by simpa using hR0)).2.1
  have hr0 : 0 < smoothTime n ε C1 := smoothTime_pos hε hC1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = smoothTime n ε C1 := ⟨_, rfl⟩
  rw [← hr] at ht hr0
  have hτ₀ : 0 ≤ t - r := by linarith [ht.1]
  have hτ₀T : t - r < T := by linarith [ht.2]
  have hw := (hu.shift0 hτ₀ hτ₀T).mono (show r ≤ T - (t - r) by linarith [ht.2])
  have hRw : ∀ y : Eucl n, ∀ s ∈ Icc (0 : ℝ) r,
      ‖dx1 (fun p : Eucl n × ℝ => u (p.1, (t - r) + p.2)) y s‖ ≤ R := fun y s hs =>
    hR y ((t - r) + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  have := smoothing_window hn hε hlam hH hb hR0 hC1 hr hw hRw x
  have e : (t - r) + r = t := sub_add_cancel t r
  calc ‖dx2 u x t‖ = ‖dx2 u x ((t - r) + r)‖ := by rw [e]
    _ ≤ smoothConst n ε lam R C1 := this

end Smoothing

end PDEBase.Parabolic

end
