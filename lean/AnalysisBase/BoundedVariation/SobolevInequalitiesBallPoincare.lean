/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.SobolevInequalitiesSmooth

/-!
# Smooth Sobolev–Poincaré inequalities on balls

This file was split from `AnalysisBase.BoundedVariation.SobolevInequalities`. It holds the smooth
`L^{1*}` Sobolev–Poincaré estimate on balls used for Theorem 5.10(ii) and (iii) of Evans and
Gariepy (`evansgariepy2015`, Section 5.6.1): the radial reflection extending a `C¹` function from
the
unit ball to a slightly larger ball (`unitBall_sobolev_le`), the double-integral estimate on the
unit
ball (`unitBall_double_sobolev_le`) and its rescaling to arbitrary balls (`ball_double_sobolev_le`).
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

/-! ### 3. Smooth `L^{1*}` Sobolev–Poincaré inequality on balls -/

private theorem contDiff_if_norm_le_one {d : ℕ} {g F : E d → ℝ}
    (hg : ContDiff ℝ 1 g) (hF : ContDiff ℝ 1 F)
    (hval : ∀ x : E d, ‖x‖ = 1 → F x = g x)
    (hderiv : ∀ x : E d, ‖x‖ = 1 → fderiv ℝ F x = fderiv ℝ g x) :
    ContDiff ℝ 1 (fun x : E d => if ‖x‖ ≤ 1 then g x else F x) ∧
      ∀ x : E d, fderiv ℝ (fun y => if ‖y‖ ≤ 1 then g y else F y) x =
        if ‖x‖ ≤ 1 then fderiv ℝ g x else fderiv ℝ F x := by
  let G : E d → ℝ := fun x => if ‖x‖ ≤ 1 then g x else F x
  let G' : E d → (E d →L[ℝ] ℝ) := fun x => if ‖x‖ ≤ 1 then fderiv ℝ g x else fderiv ℝ F x
  have hhas : ∀ x : E d, HasFDerivAt G (G' x) x := by
    intro x
    rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
    · have hev : G =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E d) 1 by simpa using hlt)]
          with y hy
        have hy_le : ‖y‖ ≤ 1 := ( by simpa using hy : ‖y‖ < 1 ).le
        simp [G, hy_le]
      have hG' : G' x = fderiv ℝ g x := by simp [G', hlt.le]
      rw [hG']
      exact ((hg.differentiable one_ne_zero x).hasFDerivAt).congr_of_eventuallyEq hev
    · have hG' : G' x = fderiv ℝ g x := by simp [G', heq.le]
      have hGx : G x = g x := by simp [G, heq.le]
      have hg_o := ((hg.differentiable one_ne_zero x).hasFDerivAt).isLittleO
      have hF_o := ((hF.differentiable one_ne_zero x).hasFDerivAt).isLittleO
      rw [hderiv x heq] at hF_o
      rw [hasFDerivAt_iff_isLittleO, hG', hGx]
      have h_le : ∀ y : E d,
          ‖G y - g x - fderiv ℝ g x (y - x)‖ ≤
            ‖(g y - g x - fderiv ℝ g x (y - x))‖ +
              ‖(F y - F x - fderiv ℝ g x (y - x))‖ := by
        intro y
        dsimp [G]
        split_ifs with hy
        · exact le_add_of_nonneg_right (abs_nonneg _)
        · rw [← hval x heq]
          exact le_add_of_nonneg_left (abs_nonneg _)
      have hbig : (fun y => G y - g x - fderiv ℝ g x (y - x)) =O[𝓝 x]
          (fun y => ‖g y - g x - fderiv ℝ g x (y - x)‖ +
            ‖F y - F x - fderiv ℝ g x (y - x)‖) :=
        Asymptotics.isBigO_of_le (𝓝 x) fun y => by
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact h_le y
      exact hbig.trans_isLittleO (hg_o.norm_left.add hF_o.norm_left)
    · have hev : G =ᶠ[𝓝 x] F := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (closedBall (0 : E d) 1)ᶜ by simpa using hgt)] with y hy
        have hy_not : ¬ ‖y‖ ≤ 1 := by simpa using hy
        simp [G, hy_not]
      have hG' : G' x = fderiv ℝ F x := by simp [G', not_le.mpr hgt]
      rw [hG']
      exact ((hF.differentiable one_ne_zero x).hasFDerivAt).congr_of_eventuallyEq hev
  have hfderiv : ∀ x, fderiv ℝ G x = G' x := fun x => (hhas x).fderiv
  have hcont_G' : Continuous G' :=
    continuous_if_le continuous_norm continuous_const
      (hg.continuous_fderiv one_ne_zero).continuousOn
      (hF.continuous_fderiv one_ne_zero).continuousOn
      (fun x hx => (hderiv x hx).symm)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhas x).differentiableAt, ?_⟩, hfderiv⟩
  change Continuous (fderiv ℝ G)
  rwa [funext hfderiv]

private def radReflect {d : ℕ} (a : ℝ) (x : E d) : E d :=
  ((a + 1) - a * ‖x‖ ^ 2) • x

private def radReflectDeriv {d : ℕ} (a : ℝ) (x : E d) : E d →L[ℝ] E d :=
  ((a + 1) - a * ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (E d) -
    ((2 * a) • innerSL ℝ x).smulRight x

private theorem hasFDerivAt_radReflect {d : ℕ} (a : ℝ) (x : E d) :
    HasFDerivAt (radReflect a) (radReflectDeriv a x) x := by
  have h1 : HasFDerivAt (fun y : E d => (a + 1) - a * ‖y‖ ^ 2)
      (0 - a • (2 • innerSL ℝ x)) x :=
    (hasFDerivAt_const (a + 1) x).sub (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul a)
  refine (h1.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v i
  simp [radReflectDeriv]
  ring

private theorem contDiff_radReflect {d : ℕ} (a : ℝ) : ContDiff ℝ 1 (radReflect (d := d) a) := by
  have h1 : ContDiff ℝ 1 (fun x : E d => (a + 1) - a * ‖x‖ ^ 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).const_smul a)
  exact h1.smul contDiff_id

private def openShell (d : ℕ) : Set (E d) :=
  ball (0 : E d) (11 / 10) \ closedBall (0 : E d) 1

private def closedShell (d : ℕ) : Set (E d) :=
  closedBall (0 : E d) (11 / 10) \ ball (0 : E d) 1

private theorem measurableSet_openShell (d : ℕ) : MeasurableSet (openShell d) :=
  measurableSet_ball.diff measurableSet_closedBall

private theorem isCompact_closedShell (d : ℕ) : IsCompact (closedShell d) :=
  (isCompact_closedBall 0 (11 / 10)).diff isOpen_ball

private theorem openShell_subset_closedShell (d : ℕ) : openShell d ⊆ closedShell d :=
  sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall

private theorem norm_bounds_of_mem_closedShell {d : ℕ} {x : E d} (hx : x ∈ closedShell d) :
    1 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 / 10 := by
  rcases hx with ⟨h1, h2⟩
  rw [mem_closedBall, dist_zero_right] at h1
  rw [mem_ball, dist_zero_right, not_lt] at h2
  exact ⟨h2, h1⟩

private theorem norm_bounds_of_mem_openShell {d : ℕ} {x : E d} (hx : x ∈ openShell d) :
    1 < ‖x‖ ∧ ‖x‖ < 11 / 10 := by
  rcases hx with ⟨h1, h2⟩
  rw [mem_ball, dist_zero_right] at h1
  rw [mem_closedBall, dist_zero_right, not_le] at h2
  exact ⟨h2, h1⟩

private theorem radReflect_coeff_bounds {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {x : E d} (hx : x ∈ closedShell d) :
    0 < (a + 1) - a * ‖x‖ ^ 2 ∧ (a + 1) - a * ‖x‖ ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := norm_bounds_of_mem_closedShell hx
  have hsq1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have hsq2 : ‖x‖ ^ 2 ≤ 121 / 100 := by nlinarith
  constructor <;> nlinarith

private theorem radReflect_mem_ball {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {x : E d} (hx : x ∈ openShell d) :
    radReflect a x ∈ ball (0 : E d) 1 := by
  obtain ⟨h1, h2⟩ := norm_bounds_of_mem_openShell hx
  have hpos := (radReflect_coeff_bounds ha1 ha2 (openShell_subset_closedShell d hx)).1
  rw [mem_ball, dist_zero_right, radReflect, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  have h_id : 1 - ((a + 1) - a * ‖x‖ ^ 2) * ‖x‖ =
      (‖x‖ - 1) * (a * ‖x‖ ^ 2 + a * ‖x‖ - 1) := by ring
  have h_f2 : 0 < a * ‖x‖ ^ 2 + a * ‖x‖ - 1 := by nlinarith
  have h_prod : 0 < (‖x‖ - 1) * (a * ‖x‖ ^ 2 + a * ‖x‖ - 1) :=
    mul_pos (sub_pos.mpr h1) h_f2
  linarith

private theorem injOn_radReflect_openShell {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    InjOn (radReflect (d := d) a) (openShell d) := by
  intro x hx y hy hxy
  have hposx := (radReflect_coeff_bounds ha1 ha2 (openShell_subset_closedShell d hx)).1
  have hposy := (radReflect_coeff_bounds ha1 ha2 (openShell_subset_closedShell d hy)).1
  have hnorm_eq : ((a + 1) - a * ‖x‖ ^ 2) * ‖x‖ = ((a + 1) - a * ‖y‖ ^ 2) * ‖y‖ := by
    have h := congrArg norm hxy
    simpa [radReflect, norm_smul, Real.norm_eq_abs, abs_of_pos hposx, abs_of_pos hposy] using h
  obtain ⟨hx1, _⟩ := norm_bounds_of_mem_openShell hx
  obtain ⟨hy1, _⟩ := norm_bounds_of_mem_openShell hy
  have h_diff : (‖x‖ - ‖y‖) * (a * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) - (a + 1)) = 0 := by
    calc (‖x‖ - ‖y‖) * (a * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) - (a + 1))
        = ((a + 1) - a * ‖y‖ ^ 2) * ‖y‖ - ((a + 1) - a * ‖x‖ ^ 2) * ‖x‖ := by ring
      _ = 0 := sub_eq_zero.mpr hnorm_eq.symm
  have h_pos_fac : 0 < a * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) - (a + 1) := by
    have : 3 < ‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by nlinarith
    nlinarith
  have hnorm_xy : ‖x‖ = ‖y‖ := sub_eq_zero.mp ((mul_eq_zero.mp h_diff).resolve_right h_pos_fac.ne')
  rw [radReflect, radReflect, hnorm_xy] at hxy
  exact smul_right_injective (E d) hposy.ne' hxy

private theorem injective_radReflectDeriv {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {x : E d} (hx : x ∈ closedShell d) :
    Function.Injective (radReflectDeriv a x) := by
  change Function.Injective (radReflectDeriv a x : E d →ₗ[ℝ] E d)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  change radReflectDeriv a x v = 0 at hv
  have hv_eq : ((a + 1) - a * ‖x‖ ^ 2) • v = (2 * a * inner ℝ x v) • x := by
    have h := sub_eq_zero.mp hv
    simpa [radReflectDeriv, mul_smul] using h
  have h_inner : ((a + 1) - 3 * a * ‖x‖ ^ 2) * inner ℝ x v = 0 := by
    have h := congrArg (inner ℝ x) hv_eq
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    linarith
  obtain ⟨hx1, _⟩ := norm_bounds_of_mem_closedShell hx
  have h_neg : (a + 1) - 3 * a * ‖x‖ ^ 2 < 0 := by
    have : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    nlinarith
  have h_ixv : inner ℝ x v = 0 := (mul_eq_zero.mp h_inner).resolve_left h_neg.ne
  rw [h_ixv, mul_zero, zero_smul] at hv_eq
  have hpos := (radReflect_coeff_bounds ha1 ha2 hx).1
  exact (smul_eq_zero.mp hv_eq).resolve_left hpos.ne'

private theorem opNorm_radReflectDeriv_le {d : ℕ} {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    {x : E d} (hx : x ∈ closedShell d) :
    ‖radReflectDeriv a x‖ ≤ 6 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hcoeff := radReflect_coeff_bounds ha1 ha2 hx
  obtain ⟨_, hx2⟩ := norm_bounds_of_mem_closedShell hx
  have h_inner : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  calc ‖radReflectDeriv a x v‖
      = ‖((a + 1) - a * ‖x‖ ^ 2) • v - ((2 * a * inner ℝ x v) • x)‖ := by
          simp [radReflectDeriv, mul_smul]
    _ ≤ ‖((a + 1) - a * ‖x‖ ^ 2) • v‖ + ‖(2 * a * inner ℝ x v) • x‖ := norm_sub_le _ _
    _ = ((a + 1) - a * ‖x‖ ^ 2) * ‖v‖ + (2 * a * |inner ℝ x v|) * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff.1,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos (by linarith : (0 : ℝ) < a)]
    _ ≤ 1 * ‖v‖ + (2 * a * (‖x‖ * ‖v‖)) * ‖x‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_right hcoeff.2 (norm_nonneg v)) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_inner (by positivity)) (norm_nonneg x)
    _ = (1 + 2 * a * ‖x‖ ^ 2) * ‖v‖ := by ring
    _ ≤ 6 * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          have : ‖x‖ ^ 2 ≤ 121 / 100 := by nlinarith [norm_nonneg x]
          nlinarith

private theorem lintegral_comp_radReflect_openShell_le {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ C_jac : ℝ, 0 < C_jac ∧
      ∀ h : E d → ℝ≥0∞,
        (∫⁻ x in openShell d, h (radReflect a x)) ≤
          ENNReal.ofReal C_jac * ∫⁻ y in ball (0 : E d) 1, h y := by
  have hne : (closedShell d).Nonempty := by
    let e0 : E d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    refine ⟨e0, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, he0]; norm_num
    · rw [mem_ball, dist_zero_right, he0]; norm_num
  have hdet_cont : Continuous (fun x : E d => |(radReflectDeriv a x).det|) := by
    have h_eq : radReflectDeriv a = fderiv ℝ (radReflect (d := d) a) :=
      funext fun x => (hasFDerivAt_radReflect a x).fderiv.symm
    rw [h_eq]
    exact continuous_abs.comp
      (ContinuousLinearMap.continuous_det.comp
        ((contDiff_radReflect a).continuous_fderiv one_ne_zero))
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_closedShell d).exists_isMinOn hne hdet_cont.continuousOn
  let c : ℝ := |(radReflectDeriv a x₀).det|
  have hc_pos : 0 < c := by
    refine abs_pos.mpr ?_
    intro hzero
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero (f := (radReflectDeriv a x₀ : E d →ₗ[ℝ] E d))
      hzero
    have hbot : LinearMap.ker (radReflectDeriv a x₀ : E d →ₗ[ℝ] E d) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (injective_radReflectDeriv ha1 ha2 hx₀_mem)
    exact hker.ne hbot.symm
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun h => ?_⟩
  have h_jac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (E d)))
    (measurableSet_openShell d)
    (fun x _ => (hasFDerivAt_radReflect a x).hasFDerivWithinAt)
    (injOn_radReflect_openShell ha1 ha2) h
  have h_sub : radReflect a '' openShell d ⊆ ball (0 : E d) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact radReflect_mem_ball ha1 ha2 hx
  have h_pt : ∀ x ∈ openShell d,
      h (radReflect a x) ≤
        ENNReal.ofReal c⁻¹ * (ENNReal.ofReal |(radReflectDeriv a x).det| * h (radReflect a x)) := by
    intro x hx
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
    have hle : c ≤ |(radReflectDeriv a x).det| := hx₀_min (openShell_subset_closedShell d hx)
    have h1 : 1 ≤ c⁻¹ * |(radReflectDeriv a x).det| :=
      (le_inv_mul_iff₀ hc_pos).mpr (by linarith)
    conv_lhs => rw [← one_mul (h (radReflect a x)), ← ENNReal.ofReal_one]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl
  calc ∫⁻ x in openShell d, h (radReflect a x)
      ≤ ∫⁻ x in openShell d,
          ENNReal.ofReal c⁻¹ *
            (ENNReal.ofReal |(radReflectDeriv a x).det| * h (radReflect a x)) :=
        setLIntegral_mono' (measurableSet_openShell d) h_pt
    _ = ENNReal.ofReal c⁻¹ *
          ∫⁻ x in openShell d,
            ENNReal.ofReal |(radReflectDeriv a x).det| * h (radReflect a x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ y in radReflect a '' openShell d, h y := by rw [← h_jac]
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ y in ball (0 : E d) 1, h y :=
        mul_le_mul' le_rfl (lintegral_mono_set h_sub)

private theorem extOuter_fderiv_eq {d : ℕ} {g : E d → ℝ} (hg : ContDiff ℝ 1 g) (x : E d) :
    fderiv ℝ (fun y => 2 * g (radReflect 1 y) - g (radReflect 2 y)) x =
      (2 : ℝ) • ((fderiv ℝ g (radReflect 1 x)).comp (radReflectDeriv 1 x)) -
        (fderiv ℝ g (radReflect 2 x)).comp (radReflectDeriv 2 x) := by
  have h1 : HasFDerivAt (fun y => g (radReflect 1 y))
      ((fderiv ℝ g (radReflect 1 x)).comp (radReflectDeriv 1 x)) x :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt).comp x (hasFDerivAt_radReflect 1 x)
  have h2 : HasFDerivAt (fun y => g (radReflect 2 y))
      ((fderiv ℝ g (radReflect 2 x)).comp (radReflectDeriv 2 x)) x :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt).comp x (hasFDerivAt_radReflect 2 x)
  exact ((h1.const_mul (2 : ℝ)).sub h2).fderiv

private theorem extOuter_boundary {d : ℕ} {g : E d → ℝ} (hg : ContDiff ℝ 1 g)
    {x : E d} (hx : ‖x‖ = 1) :
    (2 * g (radReflect 1 x) - g (radReflect 2 x) = g x) ∧
      fderiv ℝ (fun y => 2 * g (radReflect 1 y) - g (radReflect 2 y)) x = fderiv ℝ g x := by
  have hr1 : radReflect 1 x = x := by simp [radReflect, hx]
  have hr2 : radReflect 2 x = x := by simp [radReflect, hx]
  refine ⟨by rw [hr1, hr2]; ring, ?_⟩
  rw [extOuter_fderiv_eq hg x, hr1, hr2]
  ext v
  have h_id : (2 : ℝ) • radReflectDeriv 1 x v - radReflectDeriv 2 x v = v := by
    ext i
    simp [radReflectDeriv, hx]
    ring
  calc ((2 : ℝ) • ((fderiv ℝ g x).comp (radReflectDeriv 1 x)) -
        (fderiv ℝ g x).comp (radReflectDeriv 2 x)) v
      = (2 : ℝ) * fderiv ℝ g x (radReflectDeriv 1 x v) -
          fderiv ℝ g x (radReflectDeriv 2 x v) := by simp
    _ = fderiv ℝ g x ((2 : ℝ) • radReflectDeriv 1 x v - radReflectDeriv 2 x v) := by
          rw [map_sub, map_smul, smul_eq_mul]
    _ = fderiv ℝ g x v := by rw [h_id]

private theorem lintegral_ball_split_openShell {d : ℕ} (h : E d → ℝ≥0∞) :
    (∫⁻ x in ball (0 : E d) (11 / 10), h x) ≤
      (∫⁻ x in ball (0 : E d) 1, h x) + ∫⁻ x in openShell d, h x := by
  have h_sub : ball (0 : E d) (11 / 10) ⊆
      (ball (0 : E d) 1 ∪ sphere (0 : E d) 1) ∪ openShell d := by
    intro x hx
    by_cases hx1 : ‖x‖ ≤ 1
    · rcases lt_or_eq_of_le hx1 with hlt | heq
      · exact Or.inl (Or.inl (by simpa using hlt))
      · exact Or.inl (Or.inr (by simpa using heq))
    · exact Or.inr ⟨hx, by simpa using hx1⟩
  have h_sph : volume (sphere (0 : E d) 1) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume (0 : E d) one_ne_zero
  calc ∫⁻ x in ball (0 : E d) (11 / 10), h x
      ≤ ∫⁻ x in (ball (0 : E d) 1 ∪ sphere (0 : E d) 1) ∪ openShell d, h x :=
        lintegral_mono_set h_sub
    _ ≤ (∫⁻ x in ball (0 : E d) 1 ∪ sphere (0 : E d) 1, h x) +
          ∫⁻ x in openShell d, h x := lintegral_union_le _ _ _
    _ ≤ ((∫⁻ x in ball (0 : E d) 1, h x) + ∫⁻ x in sphere (0 : E d) 1, h x) +
          ∫⁻ x in openShell d, h x :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
    _ = (∫⁻ x in ball (0 : E d) 1, h x) + ∫⁻ x in openShell d, h x := by
        simp [Measure.restrict_eq_zero.mpr h_sph]

private theorem unitBall_sobolev_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_ext : ℝ, 0 < C_ext ∧
      ∀ g : E d → ℝ, ContDiff ℝ 1 g →
        eLpNorm g (NNReal.conjExponent d) (volume.restrict (ball (0 : E d) 1)) ≤
          ENNReal.ofReal C_ext *
            ((∫⁻ y in ball (0 : E d) 1, ‖g y‖ₑ) +
              ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) := by
  obtain ⟨C1, hC1_pos, hC1⟩ :=
    lintegral_comp_radReflect_openShell_le hd (a := 1) le_rfl one_le_two
  obtain ⟨C2, hC2_pos, hC2⟩ :=
    lintegral_comp_radReflect_openShell_le hd (a := 2) one_le_two le_rfl
  obtain ⟨χ₁, hχ₁_rIn, hχ₁_rOut⟩ :
      ∃ χ₁ : ContDiffBump (0 : E d), χ₁.rIn = 1 ∧ χ₁.rOut = 21 / 20 :=
    ⟨⟨1, 21 / 20, one_pos, by norm_num⟩, rfl, rfl⟩
  have hχ₁_diff : ContDiff ℝ 1 χ₁ := χ₁.contDiff
  obtain ⟨M₀, hM₀⟩ := (χ₁.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ₁_diff.continuous_fderiv one_ne_zero)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hM : ∀ x, ‖fderiv ℝ χ₁ x‖ ≤ M := fun x => (hM₀ x).trans (le_max_left M₀ 1)
  have hp : NNReal.HolderConjugate (Module.finrank ℝ (E d)) (NNReal.conjExponent d) :=
    holderConjugate_conjExponent_dim hd
  obtain ⟨C0, hC0_def⟩ : ∃ C0 : ℝ≥0,
      C0 = eLpNormLESNormFDerivOneConst (volume : Measure (E d)) (NNReal.conjExponent d) :=
    ⟨_, rfl⟩
  let K : ℝ := 1 + M + (12 + 2 * M) * C1 + (6 + M) * C2
  have hK_pos : 0 < K := by positivity
  refine ⟨((C0 : ℝ) + 1) * K, by positivity, fun g hg => ?_⟩
  let F : E d → ℝ := fun x => 2 * g (radReflect 1 x) - g (radReflect 2 x)
  have hF : ContDiff ℝ 1 F :=
    ((hg.comp (contDiff_radReflect 1)).const_smul (2 : ℝ)).sub (hg.comp (contDiff_radReflect 2))
  obtain ⟨hG_diff, hG_fderiv⟩ := contDiff_if_norm_le_one hg hF
    (fun x hx => (extOuter_boundary hg hx).1)
    (fun x hx => (extOuter_boundary hg hx).2)
  let G : E d → ℝ := fun x => if ‖x‖ ≤ 1 then g x else F x
  let H : E d → ℝ := fun x => χ₁ x * G x
  have hH_diff : ContDiff ℝ 1 H := hχ₁_diff.mul hG_diff
  have hH_tsupp : tsupport H ⊆ ball (0 : E d) (11 / 10) := by
    refine (tsupport_mul_subset_left (f := χ₁) (g := G)).trans ?_
    rw [χ₁.tsupport_eq, hχ₁_rOut]
    exact closedBall_subset_ball (by norm_num)
  have hH_cpt : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) (11 / 10))
      ((subset_tsupport H).trans (hH_tsupp.trans ball_subset_closedBall))
  have hH_fderiv_le : ∀ x : E d,
      ‖fderiv ℝ H x‖ₑ ≤ ‖fderiv ℝ G x‖ₑ + ENNReal.ofReal M * ‖G x‖ₑ := by
    intro x
    have h_fderiv : fderiv ℝ H x = χ₁ x • fderiv ℝ G x + G x • fderiv ℝ χ₁ x :=
      (((hχ₁_diff.differentiable one_ne_zero x).hasFDerivAt).fun_mul
        ((hG_diff.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    have hχ₁_abs : |χ₁ x| ≤ 1 := abs_le.mpr
      ⟨by linarith [@ContDiffBump.nonneg _ _ _ _ (0 : E d) χ₁ x],
        @ContDiffBump.le_one _ _ _ _ (0 : E d) χ₁ x⟩
    have hreal : ‖fderiv ℝ H x‖ ≤ ‖fderiv ℝ G x‖ + M * ‖G x‖ := by
      rw [h_fderiv]
      calc ‖χ₁ x • fderiv ℝ G x + G x • fderiv ℝ χ₁ x‖
          ≤ ‖χ₁ x • fderiv ℝ G x‖ + ‖G x • fderiv ℝ χ₁ x‖ := norm_add_le _ _
        _ = |χ₁ x| * ‖fderiv ℝ G x‖ + ‖G x‖ * ‖fderiv ℝ χ₁ x‖ := by simp [norm_smul]
        _ ≤ 1 * ‖fderiv ℝ G x‖ + ‖G x‖ * M :=
            add_le_add (mul_le_mul_of_nonneg_right hχ₁_abs (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
        _ = ‖fderiv ℝ G x‖ + M * ‖G x‖ := by ring
    calc ‖fderiv ℝ H x‖ₑ
        = ENNReal.ofReal ‖fderiv ℝ H x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (‖fderiv ℝ G x‖ + M * ‖G x‖) := ENNReal.ofReal_le_ofReal hreal
      _ = ‖fderiv ℝ G x‖ₑ + ENNReal.ofReal M * ‖G x‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _)),
            ENNReal.ofReal_mul hM_pos.le, ofReal_norm, ofReal_norm]
  have h_shell_pt : ∀ x ∈ openShell d,
      ‖fderiv ℝ H x‖ₑ ≤
        ENNReal.ofReal (12 + 2 * M) *
          (‖fderiv ℝ g (radReflect 1 x)‖ₑ + ‖g (radReflect 1 x)‖ₑ) +
        ENNReal.ofReal (6 + M) *
          (‖fderiv ℝ g (radReflect 2 x)‖ₑ + ‖g (radReflect 2 x)‖ₑ) := by
    intro x hx
    obtain ⟨hx1, _⟩ := norm_bounds_of_mem_openShell hx
    have hx_not : ¬ ‖x‖ ≤ 1 := not_le.mpr hx1
    have hGx : G x = F x := by simp [G, hx_not]
    have hG'x : fderiv ℝ G x = fderiv ℝ F x := by rw [hG_fderiv x]; simp [hx_not]
    have h_op1 := opNorm_radReflectDeriv_le (a := 1) le_rfl one_le_two
      (openShell_subset_closedShell d hx)
    have h_op2 := opNorm_radReflectDeriv_le (a := 2) one_le_two le_rfl
      (openShell_subset_closedShell d hx)
    have hF'_le : ‖fderiv ℝ F x‖ ≤
        12 * ‖fderiv ℝ g (radReflect 1 x)‖ + 6 * ‖fderiv ℝ g (radReflect 2 x)‖ := by
      rw [extOuter_fderiv_eq hg x]
      calc ‖(2 : ℝ) • ((fderiv ℝ g (radReflect 1 x)).comp (radReflectDeriv 1 x)) -
            (fderiv ℝ g (radReflect 2 x)).comp (radReflectDeriv 2 x)‖
          ≤ ‖(2 : ℝ) • ((fderiv ℝ g (radReflect 1 x)).comp (radReflectDeriv 1 x))‖ +
              ‖(fderiv ℝ g (radReflect 2 x)).comp (radReflectDeriv 2 x)‖ := norm_sub_le _ _
        _ ≤ 2 * (‖fderiv ℝ g (radReflect 1 x)‖ * ‖radReflectDeriv 1 x‖) +
              ‖fderiv ℝ g (radReflect 2 x)‖ * ‖radReflectDeriv 2 x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 2 * (‖fderiv ℝ g (radReflect 1 x)‖ * 6) +
              ‖fderiv ℝ g (radReflect 2 x)‖ * 6 := by
            gcongr
        _ = 12 * ‖fderiv ℝ g (radReflect 1 x)‖ + 6 * ‖fderiv ℝ g (radReflect 2 x)‖ := by ring
    have hF_le : ‖F x‖ ≤ 2 * ‖g (radReflect 1 x)‖ + ‖g (radReflect 2 x)‖ := by
      calc ‖2 * g (radReflect 1 x) - g (radReflect 2 x)‖
          ≤ ‖2 * g (radReflect 1 x)‖ + ‖g (radReflect 2 x)‖ := norm_sub_le _ _
        _ = 2 * ‖g (radReflect 1 x)‖ + ‖g (radReflect 2 x)‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos two_pos]
    have htot_real : ‖fderiv ℝ G x‖ + M * ‖G x‖ ≤
        (12 + 2 * M) * (‖fderiv ℝ g (radReflect 1 x)‖ + ‖g (radReflect 1 x)‖) +
          (6 + M) * (‖fderiv ℝ g (radReflect 2 x)‖ + ‖g (radReflect 2 x)‖) := by
      rw [hGx, hG'x]
      nlinarith [norm_nonneg (fderiv ℝ g (radReflect 1 x)),
        norm_nonneg (fderiv ℝ g (radReflect 2 x)),
        norm_nonneg (g (radReflect 1 x)), norm_nonneg (g (radReflect 2 x))]
    refine (hH_fderiv_le x).trans ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM_pos.le,
      ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _))]
    refine (ENNReal.ofReal_le_ofReal htot_real).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    simp only [ofReal_norm]
  let J : E d → ℝ≥0∞ := fun y => ‖fderiv ℝ g y‖ₑ + ‖g y‖ₑ
  have hJ_meas : Measurable J :=
    ((hg.continuous_fderiv one_ne_zero).measurable.enorm).add hg.continuous.measurable.enorm
  have hJ_int : (∫⁻ y in ball (0 : E d) 1, J y) =
      (∫⁻ y in ball (0 : E d) 1, ‖g y‖ₑ) + ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ := by
    rw [lintegral_add_left ((hg.continuous_fderiv one_ne_zero).measurable.enorm), add_comm]
  have h_ball_int : (∫⁻ x in ball (0 : E d) 1, ‖fderiv ℝ H x‖ₑ) ≤
      ENNReal.ofReal (1 + M) * ∫⁻ y in ball (0 : E d) 1, J y := by
    have h_pt : ∀ x ∈ ball (0 : E d) 1,
        ‖fderiv ℝ H x‖ₑ ≤ ENNReal.ofReal (1 + M) * J x := by
      intro x hx
      have hx1 : ‖x‖ ≤ 1 := (by simpa using hx : ‖x‖ < 1).le
      have hGx : G x = g x := by simp [G, hx1]
      have hG'x : fderiv ℝ G x = fderiv ℝ g x := by rw [hG_fderiv x]; simp [hx1]
      refine (hH_fderiv_le x).trans ?_
      rw [hGx, hG'x]
      have h1 : ‖fderiv ℝ g x‖ₑ ≤ ENNReal.ofReal (1 + M) * ‖fderiv ℝ g x‖ₑ := by
        conv_lhs => rw [← one_mul ‖fderiv ℝ g x‖ₑ, ← ENNReal.ofReal_one]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      have h2 : ENNReal.ofReal M * ‖g x‖ₑ ≤ ENNReal.ofReal (1 + M) * ‖g x‖ₑ :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      simpa [J, mul_add] using add_le_add h1 h2
    refine (setLIntegral_mono' measurableSet_ball h_pt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h_shell_int : (∫⁻ x in openShell d, ‖fderiv ℝ H x‖ₑ) ≤
      (ENNReal.ofReal ((12 + 2 * M) * C1) + ENNReal.ofReal ((6 + M) * C2)) *
        ∫⁻ y in ball (0 : E d) 1, J y := by
    calc ∫⁻ x in openShell d, ‖fderiv ℝ H x‖ₑ
        ≤ ∫⁻ x in openShell d,
            (ENNReal.ofReal (12 + 2 * M) * J (radReflect 1 x) +
              ENNReal.ofReal (6 + M) * J (radReflect 2 x)) :=
          setLIntegral_mono' (measurableSet_openShell d) h_shell_pt
      _ = ENNReal.ofReal (12 + 2 * M) * (∫⁻ x in openShell d, J (radReflect 1 x)) +
            ENNReal.ofReal (6 + M) * (∫⁻ x in openShell d, J (radReflect 2 x)) := by
          have hm1 : Measurable (fun x : E d => ENNReal.ofReal (12 + 2 * M) * J (radReflect 1 x)) :=
            (hJ_meas.comp (contDiff_radReflect 1).continuous.measurable).const_mul _
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (12 + 2 * M) *
            (ENNReal.ofReal C1 * ∫⁻ y in ball (0 : E d) 1, J y) +
          ENNReal.ofReal (6 + M) *
            (ENNReal.ofReal C2 * ∫⁻ y in ball (0 : E d) 1, J y) :=
          add_le_add (mul_le_mul' le_rfl (hC1 J)) (mul_le_mul' le_rfl (hC2 J))
      _ = (ENNReal.ofReal ((12 + 2 * M) * C1) + ENNReal.ofReal ((6 + M) * C2)) *
            ∫⁻ y in ball (0 : E d) 1, J y := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← add_mul]
  have h_tot_fderiv : (∫⁻ x, ‖fderiv ℝ H x‖ₑ) ≤
      ENNReal.ofReal K * ∫⁻ y in ball (0 : E d) 1, J y := by
    have h_supp_sub : Function.support (fun x => ‖fderiv ℝ H x‖ₑ) ⊆ ball (0 : E d) (11 / 10) := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hx_not
      have h0 : fderiv ℝ H x = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hx_not (hH_tsupp h))
      exact hx (by rw [h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero])
    rw [← setLIntegral_eq_of_support_subset h_supp_sub]
    calc ∫⁻ x in ball (0 : E d) (11 / 10), ‖fderiv ℝ H x‖ₑ
        ≤ (∫⁻ x in ball (0 : E d) 1, ‖fderiv ℝ H x‖ₑ) +
            ∫⁻ x in openShell d, ‖fderiv ℝ H x‖ₑ :=
          lintegral_ball_split_openShell _
      _ ≤ ENNReal.ofReal (1 + M) * (∫⁻ y in ball (0 : E d) 1, J y) +
            (ENNReal.ofReal ((12 + 2 * M) * C1) + ENNReal.ofReal ((6 + M) * C2)) *
              ∫⁻ y in ball (0 : E d) 1, J y := add_le_add h_ball_int h_shell_int
      _ = ENNReal.ofReal K * ∫⁻ y in ball (0 : E d) 1, J y := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          dsimp [K]
          ring_nf
  have h_eq_on : EqOn g H (ball (0 : E d) 1) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := (by simpa using hx : ‖x‖ < 1).le
    have hmem : x ∈ closedBall (0 : E d) χ₁.rIn := by
      rw [hχ₁_rIn, mem_closedBall, dist_zero_right]
      exact hx1
    simp [H, G, hx1, χ₁.one_of_mem_closedBall hmem]
  have hsob := eLpNorm_le_eLpNorm_fderiv_one (μ := (volume : Measure (E d))) hH_diff hH_cpt hp
  rw [← hC0_def,
    eLpNorm_one_eq_lintegral_enorm (hH_diff.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    at hsob
  have hC0_le : (C0 : ℝ≥0∞) ≤ ENNReal.ofReal ((C0 : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm g (NNReal.conjExponent d) (volume.restrict (ball (0 : E d) 1))
      = eLpNorm H (NNReal.conjExponent d) (volume.restrict (ball (0 : E d) 1)) :=
        eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball h_eq_on)
    _ ≤ eLpNorm H (NNReal.conjExponent d) volume :=
        eLpNorm_mono_measure H Measure.restrict_le_self
    _ ≤ (C0 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ H x‖ₑ := hsob
    _ ≤ ENNReal.ofReal ((C0 : ℝ) + 1) *
          (ENNReal.ofReal K * ∫⁻ y in ball (0 : E d) 1, J y) :=
        mul_le_mul' hC0_le h_tot_fderiv
    _ = ENNReal.ofReal (((C0 : ℝ) + 1) * K) *
          ((∫⁻ y in ball (0 : E d) 1, ‖g y‖ₑ) +
            ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hJ_int]

private theorem map_shift_smul {d : ℕ} (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (fun y : E d => x₀ + ρ • y) volume =
      ENNReal.ofReal ((ρ ^ d)⁻¹) • (volume : Measure (E d)) := by
  have hA : Measurable (fun u : E d => x₀ + u) := measurable_id.const_add x₀
  have hB : Measurable (fun y : E d => ρ • y) := measurable_id.const_smul ρ
  have hcomp : (fun y : E d => x₀ + ρ • y) = (fun u => x₀ + u) ∘ (fun y => ρ • y) := rfl
  rw [hcomp, ← Measure.map_map hA hB, Measure.map_addHaar_smul volume hρ.ne',
    Measure.map_smul, map_add_left_eq_self]
  · congr 1
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hρ d))]
  · exact hA.aemeasurable

private theorem setLIntegral_ball_shift_smul {d : ℕ} (x₀ : E d) {ρ : ℝ} (hρ : 0 < ρ)
    {h : E d → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ w in ball x₀ ρ, h w) =
      ENNReal.ofReal (ρ ^ d) * ∫⁻ y in ball (0 : E d) 1, h (x₀ + ρ • y) := by
  let h₀ : E d → ℝ≥0∞ := (ball x₀ ρ).indicator h
  have hh₀ : Measurable h₀ := hh.indicator measurableSet_ball
  have hT : Measurable (fun y : E d => x₀ + ρ • y) := by fun_prop
  have h_ind : ∀ y : E d,
      h₀ (x₀ + ρ • y) = (ball (0 : E d) 1).indicator (fun y => h (x₀ + ρ • y)) y := by
    intro y
    have hmem : x₀ + ρ • y ∈ ball x₀ ρ ↔ y ∈ ball (0 : E d) 1 := by
      rw [mem_ball, mem_ball, dist_self_add_left, dist_zero_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact ⟨fun hlt => (mul_lt_iff_lt_one_right hρ).mp hlt,
        fun hlt => (mul_lt_iff_lt_one_right hρ).mpr hlt⟩
    dsimp [h₀]
    by_cases hy : y ∈ ball (0 : E d) 1
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
  have h_map := lintegral_map hh₀ hT (μ := (volume : Measure (E d)))
  rw [map_shift_smul x₀ hρ, lintegral_smul_measure, smul_eq_mul,
    lintegral_indicator measurableSet_ball] at h_map
  have h_lhs : (∫⁻ y, h₀ (x₀ + ρ • y)) = ∫⁻ y in ball (0 : E d) 1, h (x₀ + ρ • y) := by
    rw [lintegral_congr h_ind, lintegral_indicator measurableSet_ball]
  rw [h_lhs] at h_map
  rw [← h_map, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hρ d).le,
    mul_inv_cancel₀ (pow_pos hρ d).ne', ENNReal.ofReal_one, one_mul]

private theorem map_affine_dilation_ball {d : ℕ} (z : E d) {t : ℝ} (ht : 0 < t) :
    Measure.map (fun y : E d => z + t • (y - z)) volume =
      ENNReal.ofReal ((t ^ d)⁻¹) • (volume : Measure (E d)) := by
  have h1 : (fun y : E d => z + t • (y - z)) =
      (fun u : E d => (z - t • z) + t • u) := by
    ext y i; simp; ring
  rw [h1]
  exact map_shift_smul (z - t • z) ht

private theorem enorm_sub_le_two_mul_segment {d : ℕ} {g : E d → ℝ} (hg : ContDiff ℝ 1 g)
    {y z : E d} (hy : y ∈ ball (0 : E d) 1) (hz : z ∈ ball (0 : E d) 1) :
    ‖g y - g z‖ₑ ≤
      2 * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ := by
  have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => g (z + s • (y - z)))
        ((fderiv ℝ g (z + t • (y - z))) (y - z)) t := fun t _ => by
    have hline : HasDerivAt (fun s : ℝ => z + s • (y - z)) (y - z) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z
    exact ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
  have h_cont : Continuous (fun t : ℝ => (fderiv ℝ g (z + t • (y - z))) (y - z)) :=
    (((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have h_ftc : g y - g z = ∫ t in (0 : ℝ)..1, (fderiv ℝ g (z + t • (y - z))) (y - z) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 1)]
    simp
  have hyz : ‖y - z‖ₑ ≤ 2 := by
    have h1 : ‖y - z‖ ≤ 2 := by
      have hy1 : ‖y‖ < 1 := by simpa using hy
      have hz1 : ‖z‖ < 1 := by simpa using hz
      linarith [norm_sub_le y z]
    calc ‖y - z‖ₑ = ENNReal.ofReal ‖y - z‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h1
      _ = 2 := ENNReal.ofReal_ofNat 2
  rw [h_ftc, intervalIntegral.integral_of_le zero_le_one]
  calc ‖∫ t in Ioc (0 : ℝ) 1, (fderiv ℝ g (z + t • (y - z))) (y - z)‖ₑ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖(fderiv ℝ g (z + t • (y - z))) (y - z)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ * 2 := by
        refine lintegral_mono fun t => ?_
        exact (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' le_rfl hyz)
    _ = 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ := by
        rw [lintegral_mul_const' _ _ (by norm_num), mul_comm]

private theorem unitBall_double_l1_le {d : ℕ} {g : E d → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1, ‖g y - g z‖ₑ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
        volume (ball (0 : E d) 1) *
        ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
  let h : E d → ℝ≥0∞ := (ball (0 : E d) 1).indicator (fun w => ‖fderiv ℝ g w‖ₑ)
  have hh_meas : Measurable h :=
    ((hg.continuous_fderiv one_ne_zero).measurable.enorm).indicator measurableSet_ball
  have hh_int : (∫⁻ w, h w) = ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ :=
    lintegral_indicator measurableSet_ball (fun w => ‖fderiv ℝ g w‖ₑ)
  have h_slice_y : ∀ z : E d, ∀ t : ℝ, 1 / 2 ≤ t →
      (∫⁻ y in ball (0 : E d) 1, h (z + t • (y - z))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
    intro z t ht
    have ht_pos : 0 < t := by linarith
    have h_aff : Measurable (fun y : E d => z + t • (y - z)) := by fun_prop
    have h_map := lintegral_map hh_meas h_aff (μ := (volume : Measure (E d)))
    rw [map_affine_dilation_ball z ht_pos, lintegral_smul_measure, smul_eq_mul, hh_int] at h_map
    have h_pow : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) ?_ d
      exact (inv_le_iff_one_le_mul₀' ht_pos).mpr (by linarith)
    calc ∫⁻ y in ball (0 : E d) 1, h (z + t • (y - z))
        ≤ ∫⁻ y, h (z + t • (y - z)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := h_map.symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h_pow) le_rfl
  have h_double_t : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1,
        ‖fderiv ℝ g (z + t • (y - z))‖ₑ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : E d) 1) *
          ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
    intro t ht
    have h_eq : (∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1,
        ‖fderiv ℝ g (z + t • (y - z))‖ₑ) =
      ∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1, h (z + t • (y - z)) := by
      refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
      refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hseg : z + t • (y - z) ∈ ball (0 : E d) 1 := by
        simpa using (convex_ball (0 : E d) 1).add_smul_sub_mem hz hy ⟨ht.1.le, ht.2⟩
      simp [h, Set.indicator_of_mem hseg]
    rw [h_eq]
    by_cases ht_half : 1 / 2 ≤ t
    · calc ∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1, h (z + t • (y - z))
          ≤ ∫⁻ _ in ball (0 : E d) 1,
              (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ) :=
            setLIntegral_mono' measurableSet_ball fun z _ => h_slice_y z t ht_half
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : E d) 1) *
              ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
            rw [setLIntegral_const]
            ring
    · have ht_sub : 1 / 2 ≤ 1 - t := by linarith
      have h_meas_zy : Measurable (fun p : E d × E d => h (p.1 + t • (p.2 - p.1))) :=
        hh_meas.comp (by fun_prop)
      rw [lintegral_lintegral_swap h_meas_zy.aemeasurable]
      have h_symm : ∀ y z : E d, z + t • (y - z) = y + (1 - t) • (z - y) := by
        intro y z; ext i; simp; ring
      calc ∫⁻ y in ball (0 : E d) 1, ∫⁻ z in ball (0 : E d) 1, h (z + t • (y - z))
          = ∫⁻ y in ball (0 : E d) 1, ∫⁻ z in ball (0 : E d) 1, h (y + (1 - t) • (z - y)) := by
            simp_rw [h_symm]
        _ ≤ ∫⁻ _ in ball (0 : E d) 1,
              (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ) :=
            setLIntegral_mono' measurableSet_ball fun y _ => h_slice_y y (1 - t) ht_sub
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : E d) 1) *
              ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
            rw [setLIntegral_const]
            ring
  have h_meas_zt : Measurable
      (fun p : E d × ℝ => ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (p.1 + p.2 • (y - p.1))‖ₑ) := by
    have h_in : Measurable (fun q : (E d × ℝ) × E d =>
        ‖fderiv ℝ g (q.1.1 + q.1.2 • (q.2 - q.1.1))‖ₑ) :=
      ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).measurable.enorm
    exact h_in.lintegral_prod_right'
  have h_meas_yt : ∀ z : E d, Measurable
      (fun p : E d × ℝ => ‖fderiv ℝ g (z + p.2 • (p.1 - z))‖ₑ) := fun z =>
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).measurable.enorm
  calc ∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1, ‖g y - g z‖ₑ
      ≤ ∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1,
          (2 * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ) :=
        setLIntegral_mono' measurableSet_ball fun z hz =>
          setLIntegral_mono' measurableSet_ball fun y hy =>
            enorm_sub_le_two_mul_segment hg hy hz
    _ = 2 * ∫⁻ z in ball (0 : E d) 1, ∫⁻ t in Ioc (0 : ℝ) 1,
          ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ := by
        rw [← lintegral_const_mul' 2 _ (by norm_num)]
        refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
        rw [lintegral_const_mul' 2 _ (by norm_num),
          lintegral_lintegral_swap (h_meas_yt z).aemeasurable]
    _ = 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in ball (0 : E d) 1,
          ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (z + t • (y - z))‖ₑ := by
        rw [lintegral_lintegral_swap h_meas_zt.aemeasurable]
    _ ≤ 2 * ∫⁻ _ in Ioc (0 : ℝ) 1,
          (ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : E d) 1) *
            ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc h_double_t)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
          volume (ball (0 : E d) 1) *
          ∫⁻ w in ball (0 : E d) 1, ‖fderiv ℝ g w‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          pow_succ', ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
        ring

private theorem unitBall_double_sobolev_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_sp : ℝ, 0 < C_sp ∧
      ∀ g : E d → ℝ, ContDiff ℝ 1 g →
        (∫⁻ z in ball (0 : E d) 1,
          eLpNorm (fun y => g y - g z) (NNReal.conjExponent d)
            (volume.restrict (ball (0 : E d) 1))) ≤
          ENNReal.ofReal C_sp * volume (ball (0 : E d) 1) *
            ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ := by
  obtain ⟨C_ext, hC_ext_pos, hC_ext⟩ := unitBall_sobolev_le hd
  refine ⟨C_ext * ((2 : ℝ) ^ (d + 1) + 1), by positivity, fun g hg => ?_⟩
  have h_pt : ∀ z : E d,
      eLpNorm (fun y => g y - g z) (NNReal.conjExponent d)
        (volume.restrict (ball (0 : E d) 1)) ≤
        ENNReal.ofReal C_ext *
          ((∫⁻ y in ball (0 : E d) 1, ‖g y - g z‖ₑ) +
            ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) := by
    intro z
    have hgz : ContDiff ℝ 1 (fun y => g y - g z) := hg.sub contDiff_const
    have hfderiv : fderiv ℝ (fun y => g y - g z) = fderiv ℝ g := by
      ext y v
      rw [fderiv_sub_const (g z)]
    simpa [hfderiv] using hC_ext (fun y => g y - g z) hgz
  calc ∫⁻ z in ball (0 : E d) 1,
        eLpNorm (fun y => g y - g z) (NNReal.conjExponent d)
          (volume.restrict (ball (0 : E d) 1))
      ≤ ∫⁻ z in ball (0 : E d) 1,
          ENNReal.ofReal C_ext *
            ((∫⁻ y in ball (0 : E d) 1, ‖g y - g z‖ₑ) +
              ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) :=
        lintegral_mono h_pt
    _ = ENNReal.ofReal C_ext *
          ((∫⁻ z in ball (0 : E d) 1, ∫⁻ y in ball (0 : E d) 1, ‖g y - g z‖ₑ) +
            volume (ball (0 : E d) 1) * ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const,
          setLIntegral_const, mul_comm (∫⁻ y in _, _)]
    _ ≤ ENNReal.ofReal C_ext *
          (ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) * volume (ball (0 : E d) 1) *
              (∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) +
            volume (ball (0 : E d) 1) * ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) :=
        mul_le_mul' le_rfl (add_le_add (unitBall_double_l1_le hg) le_rfl)
    _ = ENNReal.ofReal (C_ext * ((2 : ℝ) ^ (d + 1) + 1)) *
          volume (ball (0 : E d) 1) *
          ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ := by
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) + 1 =
            ENNReal.ofReal ((2 : ℝ) ^ (d + 1) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
        calc ENNReal.ofReal C_ext *
              (ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) * volume (ball (0 : E d) 1) *
                  (∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ) +
                volume (ball (0 : E d) 1) * ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ)
            = ENNReal.ofReal C_ext *
                (ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) + 1) *
                volume (ball (0 : E d) 1) *
                ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ := by ring
          _ = ENNReal.ofReal (C_ext * ((2 : ℝ) ^ (d + 1) + 1)) *
                volume (ball (0 : E d) 1) *
                ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g y‖ₑ := by
              rw [h1, ← ENNReal.ofReal_mul hC_ext_pos.le]

/-- For `d ≥ 2`, the real value of the conjugate exponent of `d` is `d/(d-1)`. -/
theorem toReal_conjExponent_dim_eq {d : ℕ} (hd : 2 ≤ d) :
    ((NNReal.conjExponent d : ℝ≥0) : ℝ≥0∞).toReal = (d : ℝ) / ((d : ℝ) - 1) := by
  have hd1 : (1 : ℝ≥0) < (d : ℝ≥0) := by exact_mod_cast (show 1 < d by omega)
  rw [ENNReal.coe_toReal, NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hd1.le,
    NNReal.coe_natCast, NNReal.coe_one]

/-- Scale-invariant double Sobolev–Poincaré estimate on a ball `B(x₀, ρ)` for `C¹` functions. -/
theorem ball_double_sobolev_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_sp : ℝ, 0 < C_sp ∧
      ∀ (x₀ : E d) {ρ : ℝ}, 0 < ρ →
        ∀ g : E d → ℝ, ContDiff ℝ 1 g →
          (∫⁻ z in ball x₀ ρ,
            eLpNorm (fun y => g y - g z) (NNReal.conjExponent d)
              (volume.restrict (ball x₀ ρ))) ≤
            ENNReal.ofReal C_sp * volume (ball x₀ ρ) *
              ∫⁻ y in ball x₀ ρ, ‖fderiv ℝ g y‖ₑ := by
  obtain ⟨C_sp, hC_sp_pos, hC_sp⟩ := unitBall_double_sobolev_le hd
  refine ⟨C_sp, hC_sp_pos, fun x₀ {ρ} hρ g hg => ?_⟩
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  have hp_zero : p_star ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (holderConjugate_conjExponent_dim hd).symm.ne_zero
  have hp_top : p_star ≠ ⊤ := ENNReal.coe_ne_top
  have hp_toReal : p_star.toReal = (d : ℝ) / ((d : ℝ) - 1) := toReal_conjExponent_dim_eq hd
  let g_tilde : E d → ℝ := fun y => g (x₀ + ρ • y)
  have hg_tilde : ContDiff ℝ 1 g_tilde :=
    hg.comp (contDiff_const.add (contDiff_id.const_smul ρ))
  have h_fderiv : ∀ y : E d,
      ‖fderiv ℝ g_tilde y‖ₑ = ENNReal.ofReal ρ * ‖fderiv ℝ g (x₀ + ρ • y)‖ₑ := by
    intro y
    have h_aff : HasFDerivAt (fun y : E d => x₀ + ρ • y)
        (ρ • ContinuousLinearMap.id ℝ (E d)) y := by
      simpa using ((hasFDerivAt_id y).const_smul ρ).const_add x₀
    have h_gd : HasFDerivAt g_tilde
        ((fderiv ℝ g (x₀ + ρ • y)).comp (ρ • ContinuousLinearMap.id ℝ (E d))) y :=
      ((hg.differentiable one_ne_zero _).hasFDerivAt).comp y h_aff
    have h_clm : (fderiv ℝ g (x₀ + ρ • y)).comp (ρ • ContinuousLinearMap.id ℝ (E d)) =
        ρ • fderiv ℝ g (x₀ + ρ • y) := by ext v; simp
    rw [h_gd.fderiv, h_clm, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ, ENNReal.ofReal_mul hρ.le, ofReal_norm]
  have h_vol : volume (ball x₀ ρ) = ENNReal.ofReal (ρ ^ d) * volume (ball (0 : E d) 1) := by
    have h1 := setLIntegral_ball_shift_smul x₀ hρ (measurable_const (a := (1 : ℝ≥0∞)))
    simpa [setLIntegral_const] using h1
  have h_grad : (∫⁻ w in ball x₀ ρ, ‖fderiv ℝ g w‖ₑ) =
      ENNReal.ofReal (ρ ^ d) * ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (x₀ + ρ • y)‖ₑ :=
    setLIntegral_ball_shift_smul x₀ hρ ((hg.continuous_fderiv one_ne_zero).measurable.enorm)
  have h_rpow : (ρ ^ d) ^ (1 / p_star.toReal) = ρ ^ (d - 1) := by
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
      linarith
    have h1d : 1 ≤ d := by omega
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub h1d
    rw [hp_toReal, ← Real.rpow_natCast ρ d, ← Real.rpow_mul hρ.le,
      one_div_div, mul_div_cancel₀ _ (by positivity), ← hd_sub, Real.rpow_natCast]
  have h_eLp_scale : ∀ z : E d,
      eLpNorm (fun w => g w - g (x₀ + ρ • z)) p_star (volume.restrict (ball x₀ ρ)) =
        ENNReal.ofReal (ρ ^ (d - 1)) *
          eLpNorm (fun y => g_tilde y - g_tilde z) p_star
            (volume.restrict (ball (0 : E d) 1)) := by
    intro z
    have h_aesm1 : AEStronglyMeasurable (fun w => g w - g (x₀ + ρ • z))
        (volume.restrict (ball x₀ ρ)) :=
      (hg.continuous.sub continuous_const).aestronglyMeasurable
    have h_aesm2 : AEStronglyMeasurable (fun y => g_tilde y - g_tilde z)
        (volume.restrict (ball (0 : E d) 1)) :=
      (hg_tilde.continuous.sub continuous_const).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top h_aesm1,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top h_aesm2]
    have h_m : Measurable (fun w : E d => ‖g w - g (x₀ + ρ • z)‖ₑ ^ p_star.toReal) :=
      ((hg.continuous.sub continuous_const).measurable.enorm).pow_const _
    rw [setLIntegral_ball_shift_smul x₀ hρ h_m,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (pow_pos hρ d), h_rpow]
  have h_meas_z : Measurable (fun z' : E d =>
      eLpNorm (fun w => g w - g z') p_star (volume.restrict (ball x₀ ρ))) := by
    have h_eq : (fun z' : E d =>
        eLpNorm (fun w => g w - g z') p_star (volume.restrict (ball x₀ ρ))) =
        fun z' : E d =>
          (∫⁻ w in ball x₀ ρ, ‖g w - g z'‖ₑ ^ p_star.toReal) ^ (1 / p_star.toReal) := by
      ext z'
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
        ((hg.continuous.sub continuous_const).aestronglyMeasurable)
    rw [h_eq]
    have h_prod : Measurable (fun p : E d × E d => ‖g p.2 - g p.1‖ₑ ^ p_star.toReal) :=
      (((hg.continuous.comp continuous_snd).sub
        (hg.continuous.comp continuous_fst)).measurable.enorm).pow_const _
    exact h_prod.lintegral_prod_right'.pow_const _
  have h_pow_split : ENNReal.ofReal (ρ ^ (d - 1)) * ENNReal.ofReal ρ =
      ENNReal.ofReal (ρ ^ d) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le _), ← pow_succ,
      Nat.sub_add_cancel (by omega)]
  calc ∫⁻ z' in ball x₀ ρ,
        eLpNorm (fun w => g w - g z') p_star (volume.restrict (ball x₀ ρ))
      = ENNReal.ofReal (ρ ^ d) * ∫⁻ z in ball (0 : E d) 1,
          eLpNorm (fun w => g w - g (x₀ + ρ • z)) p_star (volume.restrict (ball x₀ ρ)) :=
        setLIntegral_ball_shift_smul x₀ hρ h_meas_z
    _ = ENNReal.ofReal (ρ ^ d) *
          (ENNReal.ofReal (ρ ^ (d - 1)) * ∫⁻ z in ball (0 : E d) 1,
            eLpNorm (fun y => g_tilde y - g_tilde z) p_star
              (volume.restrict (ball (0 : E d) 1))) := by
        simp_rw [h_eLp_scale]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ρ ^ d) *
          (ENNReal.ofReal (ρ ^ (d - 1)) *
            (ENNReal.ofReal C_sp * volume (ball (0 : E d) 1) *
              ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g_tilde y‖ₑ)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hC_sp g_tilde hg_tilde))
    _ = ENNReal.ofReal (ρ ^ d) *
          (ENNReal.ofReal (ρ ^ (d - 1)) *
            (ENNReal.ofReal C_sp * volume (ball (0 : E d) 1) *
              (ENNReal.ofReal ρ *
                ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (x₀ + ρ • y)‖ₑ))) := by
        simp_rw [h_fderiv]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C_sp *
          (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : E d) 1)) *
          ((ENNReal.ofReal (ρ ^ (d - 1)) * ENNReal.ofReal ρ) *
            ∫⁻ y in ball (0 : E d) 1, ‖fderiv ℝ g (x₀ + ρ • y)‖ₑ) := by ring
    _ = ENNReal.ofReal C_sp * volume (ball x₀ ρ) *
          ∫⁻ w in ball x₀ ρ, ‖fderiv ℝ g w‖ₑ := by
        rw [h_pow_split, ← h_vol, ← h_grad]


end

end AnalysisBase.BoundedVariation
