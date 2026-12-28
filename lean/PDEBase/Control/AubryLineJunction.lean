/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLineHalves
import PDEBase.Control.MinimizerRegularity

/-!
# Calibrated lines: the junction of the two halves

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

The forward and backward halves of the calibrated line (`PDEBase.Control.exists_forward_half` and
`PDEBase.Control.exists_backward_half`) are Euler–Lagrange curves through `y`. They have the same
velocity at `y`, because the curve that follows the backward half up to `y` and then the forward
half is calibrated by `S(·, y)`, hence a minimizer of the action between its endpoints, hence
`C²` (`PDEBase.Control.minimizer_regularity`) and in particular differentiable at `y`.
This replaces the appeal to Theorem 7.6 of the book.

## Main declarations

* `PDEBase.Control.deriv_eq_of_glued_halves`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The action of a path anchored at time `0` is its Lagrangian action plus `c T`. -/
lemma actionOf_path_eq {c T : ℝ} {x : Euc n} {ω : ℝ → Euc n}
    (h : IntervalIntegrable (fun s => L (path x 0 ω s) (ω s)) volume 0 T) :
    actionOf L c (path x 0 ω) ω 0 T = lagAction L T x ω + c * T := by
  unfold actionOf lagAction
  rw [intervalIntegral.integral_add h (continuous_const.intervalIntegrable _ _)]
  simp [mul_comm]

/-- **The two halves have the same velocity at `y`** (the junction of Tran's line,
`chapter-weakkam.tex`, lines 2056–2068): let `γp` and `γm` be `C¹` curves through `y` with
`S(γp t, y) = ∫₀ᵗ (L + c)` for `t ≥ 0` and `S(γm t, y) = -∫ₜ⁰ (L + c)` for `t ≤ 0`. Then
`γp'(0) = γm'(0)`. -/
theorem deriv_eq_of_glued_halves (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n} {γp γm : ℝ → Euc n}
    (hp : ContDiff ℝ 1 γp) (hm : ContDiff ℝ 1 γm) (hp0 : γp 0 = y) (hm0 : γm 0 = y)
    (hfp : ∀ t : ℝ, 0 ≤ t → periodicMetricSubsolution (hamOfTonelli L) c (γp t) y =
      ∫ s in (0 : ℝ)..t, (L (γp s) (deriv γp s) + c))
    (hfm : ∀ t : ℝ, t ≤ 0 → periodicMetricSubsolution (hamOfTonelli L) c (γm t) y =
      -∫ s in t..(0 : ℝ), (L (γm s) (deriv γm s) + c)) :
    deriv γp 0 = deriv γm 0 := by
  obtain ⟨K, -, hu⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  set u : Euc n → ℝ := fun x => periodicMetricSubsolution (hamOfTonelli L) c x y with hudef
  have hCm := isActionCurve_of_contDiff hL hm (a := -1) (b := 0) (by norm_num)
  have hCp := isActionCurve_of_contDiff hL hp (a := 0) (b := 1) (by norm_num)
  have hmp : γm 0 = γp 0 := hm0.trans hp0.symm
  have hglue := hCm.glue hCp hmp
  have hshift := hglue.shift 1
  have h0 : (-1 : ℝ) + 1 = 0 := by norm_num
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h0, h2] at hshift
  have e1 := IsActionCurve.actionOf_glue hCm hCp hmp c
  have e2 := IsActionCurve.actionOf_shift (L := L)
    (γ := fun s => if s ≤ 0 then γm s else γp s)
    (ω := fun s => if s ≤ 0 then deriv γm s else deriv γp s) (a := -1) (b := 1) c 1
  rw [h0, h2] at e2
  set γ₁ : ℝ → Euc n := fun s => if s - 1 ≤ 0 then γm (s - 1) else γp (s - 1) with hγ₁
  set ω₁ : ℝ → Euc n := fun s => if s - 1 ≤ 0 then deriv γm (s - 1) else deriv γp (s - 1)
    with hω₁
  have hG : IsActionCurve L γ₁ ω₁ 0 2 := hshift
  have hact : actionOf L c γ₁ ω₁ 0 2 =
      actionOf L c γm (deriv γm) (-1) 0 + actionOf L c γp (deriv γp) 0 1 := e2.trans e1
  set x₀ : Euc n := γm (-1) with hx₀
  have hγ₁0 : γ₁ 0 = x₀ := by simp [hγ₁, hx₀]
  have hγ₁2 : γ₁ 2 = γp 1 := by
    have : ¬ ((2 : ℝ) - 1 ≤ 0) := by norm_num
    simp only [hγ₁, this, ↓reduceIte]; norm_num
  have hpath : ∀ s ∈ Icc (0 : ℝ) 2, path x₀ 0 ω₁ s = γ₁ s := fun s hs => by
    rw [hG.eq_int s hs, hγ₁0]; rfl
  -- the values of `u` at the end points
  have hu0 : u (γ₁ 0) = -actionOf L c γm (deriv γm) (-1) 0 := by
    rw [hγ₁0]; exact hfm (-1) (by norm_num)
  have hu2 : u (γ₁ 2) = actionOf L c γp (deriv γp) 0 1 := by
    rw [hγ₁2]; exact hfp 1 (by norm_num)
  -- the glued curve is a minimizer
  have hint : IntervalIntegrable (fun s => L (path x₀ 0 ω₁ s) (ω₁ s)) volume 0 2 :=
    hG.int_lag.congr (fun s hs => by
      rw [uIoc_of_le (by norm_num)] at hs
      rw [hpath s ⟨hs.1.le, hs.2⟩])
  have hlag : actionOf L c (path x₀ 0 ω₁) ω₁ 0 2 = actionOf L c γ₁ ω₁ 0 2 := by
    unfold actionOf
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num)] at hs
    simp only [hpath s hs]
  have hmin : IsActionMinimizer L 2 x₀ ω₁ := by
    refine ⟨by norm_num, memLp_two_of_isActionCurve hL hG, hint, ?_⟩
    intro ω' hadm' hint' ⟨k, hk⟩
    have hC' : IsActionCurve L (path x₀ 0 ω') ω' 0 2 :=
      { lt := by norm_num
        int_vel := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
          (hadm'.integrable (by simp))
        int_lag := hint'
        eq_int := fun s _ => by
          show x₀ + ∫ σ in (0 : ℝ)..s, ω' σ =
            (x₀ + ∫ σ in (0 : ℝ)..0, ω' σ) + ∫ σ in (0 : ℝ)..s, ω' σ
          simp }
    have hsub := hC'.sub_le hL hu
    have hk' : path x₀ 0 ω' 2 = γ₁ 2 + latticeVec k := by
      rw [hk, hpath 2 ⟨by norm_num, le_rfl⟩]
    have hper : u (γ₁ 2 + latticeVec k) = u (γ₁ 2) :=
      periodicMetricSubsolution_isPeriodic (H := hamOfTonelli L) c y k (γ₁ 2)
    have hC0 : path x₀ 0 ω' 0 = x₀ := by simp [path]
    rw [hk', hC0, hper] at hsub
    have h1 := actionOf_path_eq (c := c) hint'
    have h2' := actionOf_path_eq (c := c) hint
    rw [hlag] at h2'
    have hx0 : u x₀ = u (γ₁ 0) := by rw [hγ₁0]
    have : actionOf L c γ₁ ω₁ 0 2 = u (γ₁ 2) - u (γ₁ 0) := by
      rw [hact, hu0, hu2]; ring
    rw [hx0] at hsub
    linarith
  -- regularity
  have hreg := minimizer_regularity hL (by norm_num : (0 : ℝ) < 2) hmin
  obtain ⟨P, hC2, -⟩ := hreg
  have hd : DifferentiableAt ℝ (path x₀ 0 ω₁) 1 :=
    (hC2.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by norm_num)
  have hev : path x₀ 0 ω₁ =ᶠ[𝓝 1] γ₁ :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hpath
  have hd1 : DifferentiableAt ℝ γ₁ 1 := (hev.differentiableAt_iff).1 hd
  have hH := hd1.hasDerivAt
  -- one-sided derivatives
  have hl : HasDerivWithinAt γ₁ (deriv γm 0) (Iic 1) 1 := by
    have h := (((hm.differentiable one_ne_zero) (1 - 1)).hasDerivAt).comp_sub_const 1 1
    simp only [sub_self] at h
    refine h.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have : s - 1 ≤ 0 := by have := mem_Iic.1 hs; linarith
      show (if s - 1 ≤ 0 then γm (s - 1) else γp (s - 1)) = γm (s - 1)
      rw [if_pos this]
    · simp [hγ₁, hm0]
  have hr : HasDerivWithinAt γ₁ (deriv γp 0) (Ici 1) 1 := by
    have h := (((hp.differentiable one_ne_zero) (1 - 1)).hasDerivAt).comp_sub_const 1 1
    simp only [sub_self] at h
    refine h.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · by_cases hs1 : s - 1 ≤ 0
      · have : s = 1 := le_antisymm (by linarith) (mem_Ici.1 hs)
        subst this
        simp [hγ₁, hm0, hp0]
      · show (if s - 1 ≤ 0 then γm (s - 1) else γp (s - 1)) = γp (s - 1)
        rw [if_neg hs1]
    · simp [hγ₁, hm0, hp0]
  have e_l := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hH.hasDerivWithinAt hl
  have e_r := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hH.hasDerivWithinAt hr
  rw [← e_r, e_l]

end PDEBase.Control

end
