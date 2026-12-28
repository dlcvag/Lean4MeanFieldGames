/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.WeaklySingularGronwall
import PDEBase.Parabolic.ViscousHJRegularityLinear

/-!
# Uniqueness of bounded mild solutions of the linearized equation

Fourth file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

Two mild solutions `w₁`, `w₂` of `w_t - εΔw = -(λ w + b · Dw + c)` on `ℝⁿ × (0, T]`, bounded, with
bounded continuous first `x`-derivative, coincide.  The difference `z = w₁ - w₂` is the Duhamel
integral of `-(λ z + b · Dz)`, and so is `D z`, with the weakly singular kernel
`(ε (t - s))^{-1/2}`.  With `Y` such that `|z| + ‖Dz‖ ≤ Y e^{γ s}` for all `s`, the Duhamel bounds
give `|z| + ‖Dz‖ ≤ (Y/2) e^{γ t}` for `γ` large, because
`∫₀ᵗ (t - s)^{-1/2} e^{γ s} ds ≤ 2 γ^{-1/2} e^{γ t}` (`integral_sub_rpow_mul_exp_le`).  Iterating
from the a priori bound gives `z = 0`.  (This is the proof of the weakly singular Grönwall
inequality `AnalysisBase.TimeSpaces.weaklySingular_gronwall`, run on `exp (-γ t) (|z| + ‖Dz‖)`
directly, so no measurability of a supremum in `x` is needed.)

## Main declarations

* `IsLinSolution`: the class of solutions (bounded, `C¹` in `x` with bounded continuous gradient,
  mild).
* `lin_unique`: two solutions of the class with the same free solution coincide.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

section Unique

variable {n : ℕ} {ε : ℝ} (lam : ℝ) {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ}
  {σ : Eucl n × ℝ → ℝ} {A0 A1 A2 B0 B1 C0 C1 : ℝ}

/-- The class of solutions of the linearized equation in which uniqueness holds: bounded by `Bw`,
differentiable in `x` with `Dw` continuous and bounded by `G` on `ℝⁿ × (0, T]`, and mild. -/
structure IsLinSolution (ε lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ)
    (σ : Eucl n × ℝ → ℝ) (T Bw G : ℝ) (w : Eucl n × ℝ → ℝ) : Prop where
  cont : ContinuousOn w (univ ×ˢ Ioc 0 T)
  dcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 w p.1 p.2) (univ ×ˢ Ioc 0 T)
  bound : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖w (x, t)‖ ≤ Bw
  dbound : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 w x t‖ ≤ G
  diff : ∀ t ∈ Ioc (0 : ℝ) T, Differentiable ℝ (fun y => w (y, t))
  mild : IsMildLinear ε lam b c σ w T

/-- Time-clamped version of a function on `ℝⁿ × ℝ`. -/
def clampF (T : ℝ) (F : Eucl n × ℝ → ℝ) : Eucl n × ℝ → ℝ := fun p => F (p.1, min p.2 T)

theorem clampF_of_le {T : ℝ} (F : Eucl n × ℝ → ℝ) (y : Eucl n) {s : ℝ} (hs : s ≤ T) :
    clampF T F (y, s) = F (y, s) := by
  simp [clampF, min_eq_left hs]

theorem IsLinSolution.singular (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) {T Bw G : ℝ}
    (hT : 0 < T) {w : Eucl n × ℝ → ℝ} (hw : IsLinSolution ε lam b c σ T Bw G w) :
    IsSingularForcing (clampF T (linForce lam b c w (fun p => dx1 w p.1 p.2)))
      (|lam| * Bw + B0 * G + C0) 0 where
  a_nonneg := by
    have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hw.bound 0 T ⟨hT, le_rfl⟩)
    have hG : 0 ≤ G := (norm_nonneg _).trans (hw.dbound 0 T ⟨hT, le_rfl⟩)
    have := hH.B0_nonneg; have := hH.C0_nonneg
    positivity
  b_nonneg := le_rfl
  cont := by
    have hφ : ContinuousOn (fun p : Eucl n × ℝ => (p.1, min p.2 T)) (univ ×ˢ Ioi 0) :=
      (continuous_fst.prodMk (continuous_snd.min continuous_const)).continuousOn
    have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, min p.2 T)) (univ ×ˢ Ioi 0)
        (univ ×ˢ Ioc 0 T) := fun p hp => ⟨trivial, lt_min hp.2 hT, min_le_right _ _⟩
    have hF : ContinuousOn (linForce lam b c w (fun p => dx1 w p.1 p.2)) (univ ×ˢ Ioc 0 T) := by
      have hsub : (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T ⊆ univ ×ˢ Ioi 0 :=
        prod_mono subset_rfl Ioc_subset_Ioi_self
      have hb := hH.b_cont.mono hsub
      have hc := hH.c_cont.mono hsub
      exact (((continuousOn_const.mul hw.cont).add (hw.dcont.clm_apply hb)).add hc).neg
    exact hF.comp hφ hmaps
  bound y s hs := by
    have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hw.bound 0 T ⟨hT, le_rfl⟩)
    have hmem : (min s T) ∈ Ioc (0 : ℝ) T := ⟨lt_min hs hT, min_le_right _ _⟩
    show ‖-(lam * w (y, min s T) + dx1 w y (min s T) (b (y, min s T)) + c (y, min s T))‖ ≤
      singBound _ 0 s
    rw [norm_neg, singBound, zero_mul, add_zero]
    have e1 : ‖lam * w (y, min s T)‖ ≤ |lam| * Bw := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw.bound y _ hmem) (abs_nonneg _)
    have e2 : ‖dx1 w y (min s T) (b (y, min s T))‖ ≤ B0 * G := by
      calc _ ≤ ‖dx1 w y (min s T)‖ * ‖b (y, min s T)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ G * B0 := mul_le_mul (hw.dbound y _ hmem) (hH.b_bound y _ hmem.1) (norm_nonneg _)
            ((norm_nonneg _).trans (hw.dbound y _ hmem))
        _ = _ := by ring
    have e3 := hH.c_bound y _ hmem.1
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)

/-- The integral of `e^{γ s}`. -/
theorem integral_exp_mul_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, rexp (γ * s) ≤ rexp (γ * t) / γ := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun x : ℝ => rexp x)
    hγ.ne'
  simp only [mul_zero, smul_eq_mul, integral_exp, Real.exp_zero] at h
  rw [h]
  have : 0 < rexp (γ * t) := Real.exp_pos _
  rw [div_eq_inv_mul]
  nlinarith [inv_pos.mpr hγ]

theorem integral_kernel_exp_le {γ t : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) ≤
      ε ^ (-(1 / 2 : ℝ)) * (2 * γ ^ (-(1 / 2 : ℝ)) * rexp (γ * t)) := by
  have h1 : ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) =
      ε ^ (-(1 / 2 : ℝ)) * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht] at hs
    show (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) =
      ε ^ (-(1 / 2 : ℝ)) * ((t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s))
    rw [Real.mul_rpow hε.le (by linarith [hs.2])]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (AnalysisBase.TimeSpaces.integral_sub_rpow_mul_exp_le hγ ht)
    (Real.rpow_nonneg hε.le _)

/-- **Uniqueness of bounded mild solutions with bounded gradient.** -/
theorem lin_unique (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) {T Bw₁ G₁ Bw₂ G₂ : ℝ} (hT : 0 < T)
    {w₁ w₂ : Eucl n × ℝ → ℝ} (h₁ : IsLinSolution ε lam b c σ T Bw₁ G₁ w₁)
    (h₂ : IsLinSolution ε lam b c σ T Bw₂ G₂ w₂) :
    ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, w₁ (x, t) = w₂ (x, t) := by
  have hε := hH.eps_pos
  have hB0 := hH.B0_nonneg
  set F₁ := linForce lam b c w₁ (fun p => dx1 w₁ p.1 p.2) with hF₁
  set F₂ := linForce lam b c w₂ (fun p => dx1 w₂ p.1 p.2) with hF₂
  have hs₁ : IsSingularForcing (clampF T F₁) (|lam| * Bw₁ + B0 * G₁ + C0) 0 :=
    h₁.singular lam hH hT
  have hs₂ : IsSingularForcing (clampF T F₂) (|lam| * Bw₂ + B0 * G₂ + C0) 0 :=
    h₂.singular lam hH hT
  have hks := hs₁.sub hs₂
  -- the difference is the Duhamel integral of the difference of the forcings
  have hzk : ∀ y : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, w₁ (y, t) - w₂ (y, t) =
      heatDuhamelBounded ε (fun p => clampF T F₁ p - clampF T F₂ p) y t := by
    intro y t ht
    have e1 : w₁ (y, t) = σ (y, t) + heatDuhamelBounded ε F₁ y t := h₁.mild y t ht
    have e2 : w₂ (y, t) = σ (y, t) + heatDuhamelBounded ε F₂ y t := h₂.mild y t ht
    have c1 : heatDuhamelBounded ε F₁ y t = heatDuhamelBounded ε (clampF T F₁) y t :=
      heatDuhamelBounded_congr' ht.1.le
        (fun y' s hs hst => (clampF_of_le F₁ y' (hst.trans ht.2)).symm) y
    have c2 : heatDuhamelBounded ε F₂ y t = heatDuhamelBounded ε (clampF T F₂) y t :=
      heatDuhamelBounded_congr' ht.1.le
        (fun y' s hs hst => (clampF_of_le F₂ y' (hst.trans ht.2)).symm) y
    rw [e1, e2, c1, c2, heatDuhamel_sub_sing hε hs₁ hs₂ y ht.1]
    ring
  have hDz : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, dx1 w₁ x t - dx1 w₂ x t =
      heatDuhamelBoundedGrad ε (fun p => clampF T F₁ p - clampF T F₂ p) x t := by
    intro x t ht
    have hfun : (fun y => w₁ (y, t) - w₂ (y, t)) =
        fun y => heatDuhamelBounded ε (fun p => clampF T F₁ p - clampF T F₂ p) y t :=
      funext fun y => hzk y t ht
    have h1 : HasFDerivAt (fun y => w₁ (y, t) - w₂ (y, t)) (dx1 w₁ x t - dx1 w₂ x t) x :=
      ((h₁.diff t ht x).hasFDerivAt).sub ((h₂.diff t ht x).hasFDerivAt)
    rw [hfun] at h1
    exact h1.unique (hasFDerivAt_heatDuhamel_sing hε hks x ht.1)
  -- the pointwise bound of the forcing difference
  have hk3 : ∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) T,
      ‖clampF T F₁ (y, s) - clampF T F₂ (y, s)‖ ≤
        (|lam| + B0) * (‖w₁ (y, s) - w₂ (y, s)‖ + ‖dx1 w₁ y s - dx1 w₂ y s‖) := by
    intro y s hs
    rw [clampF_of_le F₁ y hs.2, clampF_of_le F₂ y hs.2]
    have e : F₁ (y, s) - F₂ (y, s) =
        -(lam * (w₁ (y, s) - w₂ (y, s)) + (dx1 w₁ y s - dx1 w₂ y s) (b (y, s))) := by
      simp only [hF₁, hF₂, linForce, ContinuousLinearMap.sub_apply]
      ring
    rw [e, norm_neg]
    have e1 : ‖lam * (w₁ (y, s) - w₂ (y, s))‖ ≤ |lam| * ‖w₁ (y, s) - w₂ (y, s)‖ := by
      rw [norm_mul, Real.norm_eq_abs]
    have e2 : ‖(dx1 w₁ y s - dx1 w₂ y s) (b (y, s))‖ ≤ B0 * ‖dx1 w₁ y s - dx1 w₂ y s‖ := by
      calc _ ≤ ‖dx1 w₁ y s - dx1 w₂ y s‖ * ‖b (y, s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖dx1 w₁ y s - dx1 w₂ y s‖ * B0 :=
            mul_le_mul_of_nonneg_left (hH.b_bound y s hs.1) (norm_nonneg _)
        _ = _ := by ring
    have := (norm_add_le _ _).trans (add_le_add e1 e2)
    nlinarith [mul_nonneg (abs_nonneg lam) (norm_nonneg (dx1 w₁ y s - dx1 w₂ y s)),
      mul_nonneg hB0 (norm_nonneg (w₁ (y, s) - w₂ (y, s)))]
  -- constants
  set c₁ : ℝ := 2 ^ ((n : ℝ) / 2) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hεp : 0 ≤ ε ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
  set L : ℝ := (|lam| + B0) * (1 + 2 * c₁ * ε ^ (-(1 / 2 : ℝ))) with hL
  have hL0 : 0 ≤ L := by positivity
  set γ : ℝ := 1 + 4 * L ^ 2 with hγdef
  have hγ1 : 1 ≤ γ := by nlinarith [sq_nonneg L]
  have hγ0 : 0 < γ := by linarith
  have hsq : 2 * L ≤ √γ := by
    rw [show 2 * L = √((2 * L) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [hγdef]; nlinarith)
  have hγhalf : L * γ ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hγ0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    have hs0 : 0 < √γ := Real.sqrt_pos.mpr hγ0
    rw [div_le_iff₀ hs0]
    linarith
  have hγinv : 1 / γ ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hγ1 (by norm_num)
  -- the contraction step
  have key : ∀ Y : ℝ, 0 ≤ Y →
      (∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) T,
        ‖w₁ (y, s) - w₂ (y, s)‖ + ‖dx1 w₁ y s - dx1 w₂ y s‖ ≤ Y * rexp (γ * s)) →
      (∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) T,
        ‖w₁ (y, s) - w₂ (y, s)‖ + ‖dx1 w₁ y s - dx1 w₂ y s‖ ≤ Y / 2 * rexp (γ * s)) := by
    intro Y hY hP y t ht
    have hm : Continuous (fun s : ℝ => (|lam| + B0) * Y * rexp (γ * s)) := by fun_prop
    have hmh : ∀ y' s, 0 < s → s ≤ t →
        ‖(fun p => clampF T F₁ p - clampF T F₂ p) (y', s)‖ ≤ (|lam| + B0) * Y * rexp (γ * s) := by
      intro y' s hs hst
      have hs' : s ∈ Ioc (0 : ℝ) T := ⟨hs, hst.trans ht.2⟩
      refine (hk3 y' s hs').trans ?_
      have := mul_le_mul_of_nonneg_left (hP y' s hs') (by positivity : 0 ≤ |lam| + B0)
      linarith
    have hV : ‖w₁ (y, t) - w₂ (y, t)‖ ≤ (|lam| + B0) * Y * (rexp (γ * t) / γ) := by
      rw [hzk y t ht]
      refine (norm_heatDuhamel_le_integral hε hks hm ht.1 hmh y).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_mul_le hγ0 ht.1.le) (by positivity)
    have hD : ‖dx1 w₁ y t - dx1 w₂ y t‖ ≤
        c₁ * ((|lam| + B0) * Y *
          (ε ^ (-(1 / 2 : ℝ)) * (2 * γ ^ (-(1 / 2 : ℝ)) * rexp (γ * t)))) := by
      rw [hDz y t ht]
      refine (norm_heatDuhamelBoundedGrad_le_integral hε hks hm ht.1 hmh y).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hc₁0
      have : ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * ((|lam| + B0) * Y * rexp (γ * s)) =
          (|lam| + B0) * Y * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (integral_kernel_exp_le hε hγ0 ht.1.le) (by positivity)
    have hexp : 0 < rexp (γ * t) := Real.exp_pos _
    have hgp : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ0.le _
    have hsum : ‖w₁ (y, t) - w₂ (y, t)‖ + ‖dx1 w₁ y t - dx1 w₂ y t‖ ≤
        Y * rexp (γ * t) * ((|lam| + B0) * (1 / γ + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) *
          γ ^ (-(1 / 2 : ℝ)))) := by
      have e1 : (|lam| + B0) * Y * (rexp (γ * t) / γ) =
          Y * rexp (γ * t) * ((|lam| + B0) * (1 / γ)) := by
        ring
      have e2 : c₁ * ((|lam| + B0) * Y * (ε ^ (-(1 / 2 : ℝ)) * (2 * γ ^ (-(1 / 2 : ℝ)) *
          rexp (γ * t)))) = Y * rexp (γ * t) * ((|lam| + B0) * (2 * c₁ * ε ^ (-(1 / 2 : ℝ)) *
            γ ^ (-(1 / 2 : ℝ)))) := by ring
      nlinarith [hV, hD, e1, e2]
    refine hsum.trans ?_
    have hbr : (|lam| + B0) * (1 / γ + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ))) ≤
        1 / 2 := by
      have h1 : (|lam| + B0) * (1 / γ + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ))) ≤
          (|lam| + B0) * (γ ^ (-(1 / 2 : ℝ)) + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) *
            γ ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (|lam| + B0) * (γ ^ (-(1 / 2 : ℝ)) + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) *
          γ ^ (-(1 / 2 : ℝ))) = L * γ ^ (-(1 / 2 : ℝ)) := by rw [hL]; ring
      linarith
    have hYe : 0 ≤ Y * rexp (γ * t) := by positivity
    calc Y * rexp (γ * t) * ((|lam| + B0) * (1 / γ + 2 * c₁ * ε ^ (-(1 / 2 : ℝ)) *
          γ ^ (-(1 / 2 : ℝ)))) ≤ Y * rexp (γ * t) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hbr hYe
      _ = Y / 2 * rexp (γ * t) := by ring
  -- the a priori bound and the iteration
  set Y₀ : ℝ := Bw₁ + Bw₂ + G₁ + G₂ with hY₀
  have hBw₁ : 0 ≤ Bw₁ := (norm_nonneg _).trans (h₁.bound 0 T ⟨hT, le_rfl⟩)
  have hBw₂ : 0 ≤ Bw₂ := (norm_nonneg _).trans (h₂.bound 0 T ⟨hT, le_rfl⟩)
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (h₁.dbound 0 T ⟨hT, le_rfl⟩)
  have hG₂ : 0 ≤ G₂ := (norm_nonneg _).trans (h₂.dbound 0 T ⟨hT, le_rfl⟩)
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have h0 : ∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) T,
      ‖w₁ (y, s) - w₂ (y, s)‖ + ‖dx1 w₁ y s - dx1 w₂ y s‖ ≤ Y₀ * rexp (γ * s) := by
    intro y s hs
    have a1 := (norm_sub_le _ _).trans (add_le_add (h₁.bound y s hs) (h₂.bound y s hs))
    have a2 := (norm_sub_le _ _).trans (add_le_add (h₁.dbound y s hs) (h₂.dbound y s hs))
    have : 1 ≤ rexp (γ * s) := Real.one_le_exp (by have := hs.1; positivity)
    nlinarith
  have hiter : ∀ k : ℕ, ∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) T,
      ‖w₁ (y, s) - w₂ (y, s)‖ + ‖dx1 w₁ y s - dx1 w₂ y s‖ ≤ Y₀ / 2 ^ k * rexp (γ * s) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := key (Y₀ / 2 ^ k) (by positivity) ih
      intro y s hs
      have e : Y₀ / 2 ^ (k + 1) = Y₀ / 2 ^ k / 2 := by rw [pow_succ]; ring
      rw [e]
      exact this y s hs
  intro x t ht
  have hlim : Tendsto (fun k : ℕ => Y₀ / 2 ^ k * rexp (γ * t)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul Y₀
    have h2 := h.mul_const (rexp (γ * t))
    simpa [div_eq_mul_inv, inv_pow] using h2
  have hle : ‖w₁ (x, t) - w₂ (x, t)‖ ≤ 0 := by
    refine ge_of_tendsto' hlim fun k => ?_
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hiter k x t ht)
  have := norm_le_zero_iff.mp hle
  linarith

/-- **Weighted regularity of the linearized equation (local form).**  Let `σ` be a free solution
(`C²` in `x` for `t > 0` with `D²σ = O(t^{-1/2})`), `b, c` coefficients bounded with bounded
`x`-derivatives, and `τ` so small that `τ (|λ| + B₀ + B₁) ≤ 1/2` and
`4 c₁ √(τ/ε) (|λ| + B₀ + B₁) ≤ 1/2`.  Every mild solution `w` on `ℝⁿ × (0, τ]` that is bounded,
with `Dw` continuous and bounded, is `C²` in `x`, with `D²w` continuous and
`‖D²w(t) - D²σ(t)‖ ≤ linBound`, hence `‖D²w(t)‖ ≤ A₂ t^{-1/2} + linBound`; also `w - σ` and
`D(w - σ)` are bounded by `linBound`. -/
theorem lin_regularity (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) {τ : ℝ} (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2) {Bw G : ℝ}
    {w : Eucl n × ℝ → ℝ} (hw : IsLinSolution ε lam b c σ τ Bw G w) :
    (∀ t ∈ Ioc (0 : ℝ) τ, ContDiff ℝ 2 (fun y => w (y, t))) ∧
      ContinuousOn (fun p : Eucl n × ℝ => dx2 w p.1 p.2) (univ ×ˢ Ioc 0 τ) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) τ,
        ‖w (x, t) - σ (x, t)‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ ∧
        ‖dx1 w x t - dx1 σ x t‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ ∧
        ‖dx2 w x t - dx2 σ x t‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ := by
  obtain ⟨W, hW2, hWm, hWc, hWc1, hWc2, hWb⟩ := lin_local_exists lam hH hτ hs1 hs2
  set K := linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ with hK
  have hWsol : IsLinSolution ε lam b c σ τ (A0 + K) (A1 + K) W :=
    { cont := hWc
      dcont := hWc1
      bound := fun x t ht => by
        have e : W (x, t) = σ (x, t) + (W (x, t) - σ (x, t)) := by ring
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add (hH.σ_bound0 x t ht.1) (hWb x t ht).1)
      dbound := fun x t ht => by
        have e : dx1 W x t = dx1 σ x t + (dx1 W x t - dx1 σ x t) := by abel
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add (hH.σ_bound1 x t ht.1) (hWb x t ht).2.1)
      diff := fun t ht => (hW2 t ht).differentiable (by norm_num)
      mild := hWm }
  have heq := lin_unique lam hH hτ hw hWsol
  have hslice : ∀ t ∈ Ioc (0 : ℝ) τ, (fun y => w (y, t)) = fun y => W (y, t) :=
    fun t ht => funext fun y => heq y t ht
  refine ⟨fun t ht => ?_, ?_, fun x t ht => ?_⟩
  · rw [hslice t ht]; exact hW2 t ht
  · refine hWc2.congr (fun p hp => ?_)
    show fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 =
      fderiv ℝ (fderiv ℝ (fun y => W (y, p.2))) p.1
    rw [hslice p.2 hp.2]
  · have e0 : w (x, t) = W (x, t) := heq x t ht
    have e1 : dx1 w x t = dx1 W x t := by
      show fderiv ℝ (fun y => w (y, t)) x = fderiv ℝ (fun y => W (y, t)) x
      rw [hslice t ht]
    have e2 : dx2 w x t = dx2 W x t := by
      show fderiv ℝ (fderiv ℝ (fun y => w (y, t))) x = fderiv ℝ (fderiv ℝ (fun y => W (y, t))) x
      rw [hslice t ht]
    rw [e0, e1, e2]
    exact hWb x t ht

end Unique

end PDEBase.Parabolic

end
