/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Comparison with `sinh` on an interval

For `μ > 0` and `T > 0`, a function `V` on `[0, T]` with `V'' ≥ μ² V` lies below the `sinh`
interpolant of its endpoint values (a turnpike bound):

* `AnalysisBase.TimeSpaces.max_principle_ode`: maximum principle for `h'' ≥ μ² h`;
* `AnalysisBase.TimeSpaces.sinh_turnpike_bound`: the interpolation bound;
* `AnalysisBase.TimeSpaces.sinh_ratio_le_exp_left` and `sinh_ratio_le_exp_right`: the exponential
  decay of the two interpolation kernels;
* `AnalysisBase.TimeSpaces.sqrt_sinh_turnpike_bound`: the same bound for `√u` when
  `(u')² ≤ 4 u w` and `u'' ≥ 2 (w + μ² u)`.
-/

open Filter Set Topology

namespace AnalysisBase.TimeSpaces

/-- **1D ODE Maximum Principle**: if `h` is continuous on `[0, T]`, `C²` on `(0, T)`,
`h 0 ≤ 0`, `h T ≤ 0`, and `h'' - μ² h ≥ 0` on `(0, T)` (`μ > 0`), then `h ≤ 0` on `[0, T]`. -/
theorem max_principle_ode {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {h : ℝ → ℝ}
    (h_cont : ContinuousOn h (Icc 0 T))
    (h_diff1 : DifferentiableOn ℝ h (Ioo 0 T))
    (h_diff2 : DifferentiableOn ℝ (deriv h) (Ioo 0 T))
    (h0 : h 0 ≤ 0) (hT_bd : h T ≤ 0)
    (hineq : ∀ t ∈ Ioo 0 T, μ ^ 2 * h t ≤ deriv (deriv h) t) :
    ∀ t ∈ Icc 0 T, h t ≤ 0 := by
  by_contra! hnot
  rcases hnot with ⟨t₀, ht₀, hpos⟩
  have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  obtain ⟨tmax, htmax_mem, htmax⟩ := hcomp.exists_isMaxOn hne h_cont
  have hmax_pos : 0 < h tmax := lt_of_lt_of_le hpos (htmax ht₀)
  have htmax_ne0 : tmax ≠ 0 := fun heq ↦ by rw [heq] at hmax_pos; linarith
  have htmax_neT : tmax ≠ T := fun heq ↦ by rw [heq] at hmax_pos; linarith
  have htmax_int : tmax ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne htmax_mem.1 htmax_ne0.symm, lt_of_le_of_ne htmax_mem.2 htmax_neT⟩
  have hIoo_nhds : Ioo 0 T ∈ 𝓝 tmax := isOpen_Ioo.mem_nhds htmax_int
  have hlocmax : IsLocalMax h tmax := by
    rw [IsLocalMax]
    filter_upwards [hIoo_nhds] with y hy
    exact htmax ⟨hy.1.le, hy.2.le⟩
  have hd1 : deriv h tmax = 0 := hlocmax.deriv_eq_zero
  have hd2_nonpos : deriv (deriv h) tmax ≤ 0 := by
    have hdiff2_at : DifferentiableAt ℝ (deriv h) tmax :=
      (h_diff2 tmax htmax_int).differentiableAt hIoo_nhds
    by_contra! hd2_pos
    have h_ev : ∀ᶠ y in 𝓝[>] tmax, 0 < deriv h y := by
      have hslope := hdiff2_at.hasDerivAt.tendsto_slope_zero_right
      rw [hd1] at hslope
      have h_pos_slope := hslope.eventually (Ioi_mem_nhds hd2_pos)
      have h_map : Tendsto (fun y ↦ y - tmax) (𝓝[>] tmax) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun y : ℝ ↦ y - tmax) := by fun_prop
          have ht0 : Tendsto (fun y : ℝ ↦ y - tmax) (𝓝 tmax) (𝓝 0) := by
            simpa using hc.continuousAt (x := tmax) |>.tendsto
          exact ht0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.mpr (mem_Ioi.mp hy)
      filter_upwards [h_map.eventually h_pos_slope, self_mem_nhdsWithin] with y hy1 hy2
      have hpos_z : 0 < y - tmax := sub_pos.mpr hy2
      have hmul : 0 < (y - tmax) * ((y - tmax)⁻¹ * deriv h y) := by
        have h1 : 0 < (y - tmax)⁻¹ * deriv h y := by simpa [smul_eq_mul] using hy1
        exact mul_pos hpos_z h1
      have hne_z : y - tmax ≠ 0 := hpos_z.ne'
      rwa [mul_inv_cancel_left₀ hne_z] at hmul
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp h_ev with ⟨c, hc_gt, hc_sub⟩
    let b := min c ((tmax + T) / 2)
    have hb_gt : tmax < b := lt_min hc_gt (by linarith [htmax_int.2])
    have hb_ltT : b < T := lt_of_le_of_lt (min_le_right _ _) (by linarith [htmax_int.2])
    have hb_sub : Icc tmax b ⊆ Ioo 0 T := fun y hy ↦
      ⟨lt_of_lt_of_le htmax_int.1 hy.1, lt_of_le_of_lt hy.2 hb_ltT⟩
    have hcont_tb : ContinuousOn h (Icc tmax b) :=
      h_cont.mono (fun y hy ↦ ⟨(hb_sub hy).1.le, (hb_sub hy).2.le⟩)
    have hderiv_tb : ∀ y ∈ Ioo tmax b, HasDerivAt h (deriv h y) y := fun y hy ↦
      ((h_diff1 y (hb_sub ⟨hy.1.le, hy.2.le⟩)).differentiableAt
        (isOpen_Ioo.mem_nhds (hb_sub ⟨hy.1.le, hy.2.le⟩))).hasDerivAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope h (deriv h) hb_gt hcont_tb hderiv_tb
    have hξ_pos : 0 < deriv h ξ := hc_sub ⟨hξ_mem.1, lt_of_lt_of_le hξ_mem.2 (min_le_left _ _)⟩
    have h_max_le : h b ≤ h tmax := htmax ⟨(hb_sub ⟨hb_gt.le, le_rfl⟩).1.le, hb_ltT.le⟩
    have h_slope_le : (h b - h tmax) / (b - tmax) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h_max_le) (sub_pos.mpr hb_gt).le
    rw [hξ_eq] at hξ_pos
    linarith
  have h_pos_lb : 0 < μ ^ 2 * h tmax := by positivity
  linarith [hineq tmax htmax_int]

/-- **Turnpike `sinh` comparison bound** for `C²` functions satisfying `V'' ≥ μ² V` (`μ > 0`). -/
theorem sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_diff1 : DifferentiableOn ℝ V (Ioo 0 T))
    (hV_diff2 : DifferentiableOn ℝ (deriv V) (Ioo 0 T))
    (hineq : ∀ t ∈ Ioo 0 T, μ ^ 2 * V t ≤ deriv (deriv V) t) :
    ∀ t ∈ Icc 0 T,
      V t ≤ (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * V 0 +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * V T := by
  have hμT_pos : 0 < μ * T := mul_pos hμ hT
  have hsinh_ne : Real.sinh (μ * T) ≠ 0 := (Real.sinh_pos_iff.mpr hμT_pos).ne'
  let S := Real.sinh (μ * T)
  let c0 := V 0 / S
  let cT := V T / S
  let B : ℝ → ℝ := fun t ↦ c0 * Real.sinh (μ * (T - t)) + cT * Real.sinh (μ * t)
  have hB_cd : ContDiff ℝ 2 B :=
    (contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
  have hB_d1 : ∀ t : ℝ,
      deriv B t = -c0 * μ * Real.cosh (μ * (T - t)) + cT * μ * Real.cosh (μ * t) := by
    intro t
    have h1 : HasDerivAt (fun τ ↦ c0 * Real.sinh (μ * (T - τ)))
        (c0 * (-μ * Real.cosh (μ * (T - t)))) t := by
      have ha : HasDerivAt (fun τ ↦ μ * (T - τ)) (-μ) t := by
        simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul μ
      have hb := (Real.hasDerivAt_sinh (μ * (T - t))).comp t ha
      simpa [mul_comm] using hb.const_mul c0
    have h2 : HasDerivAt (fun τ ↦ cT * Real.sinh (μ * τ)) (cT * (μ * Real.cosh (μ * t))) t := by
      have ha : HasDerivAt (fun τ ↦ μ * τ) μ t := by simpa using (hasDerivAt_id t).const_mul μ
      have hb := (Real.hasDerivAt_sinh (μ * t)).comp t ha
      simpa [mul_comm] using hb.const_mul cT
    have htot := h1.fun_add h2
    rw [htot.deriv]
    ring
  have hB_d1_cd : ContDiff ℝ 1 (deriv B) := by
    have heq : deriv B = fun t ↦
        -c0 * μ * Real.cosh (μ * (T - t)) + cT * μ * Real.cosh (μ * t) := funext hB_d1
    rw [heq]
    exact (contDiff_const.mul ((Real.contDiff_cosh (n := 1)).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
      (contDiff_const.mul ((Real.contDiff_cosh (n := 1)).comp (contDiff_const.mul contDiff_id)))
  have hB_d2 : ∀ t : ℝ, deriv (deriv B) t = μ ^ 2 * B t := by
    intro t
    have h1 : HasDerivAt (fun τ ↦ -c0 * μ * Real.cosh (μ * (T - τ)))
        (-c0 * μ * (-μ * Real.sinh (μ * (T - t)))) t := by
      have ha : HasDerivAt (fun τ ↦ μ * (T - τ)) (-μ) t := by
        simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul μ
      have hb := (Real.hasDerivAt_cosh (μ * (T - t))).comp t ha
      simpa [mul_comm] using hb.const_mul (-c0 * μ)
    have h2 : HasDerivAt (fun τ ↦ cT * μ * Real.cosh (μ * τ))
        (cT * μ * (μ * Real.sinh (μ * t))) t := by
      have ha : HasDerivAt (fun τ ↦ μ * τ) μ t := by simpa using (hasDerivAt_id t).const_mul μ
      have hb := (Real.hasDerivAt_cosh (μ * t)).comp t ha
      simpa [mul_comm] using hb.const_mul (cT * μ)
    have htot := h1.fun_add h2
    have heq : deriv B = fun τ ↦
        -c0 * μ * Real.cosh (μ * (T - τ)) + cT * μ * Real.cosh (μ * τ) := funext hB_d1
    rw [heq, htot.deriv]
    simp only [B]
    ring
  have hmp := max_principle_ode hT hμ (h := fun t ↦ V t - B t)
    (hV_cont.sub hB_cd.continuous.continuousOn)
    (hV_diff1.sub (hB_cd.differentiable (by decide)).differentiableOn)
    (by
      have heq : Set.EqOn (deriv (fun t ↦ V t - B t)) (fun t ↦ deriv V t - deriv B t)
          (Ioo 0 T) := fun t ht ↦
        deriv_fun_sub ((hV_diff1 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht))
          (hB_cd.differentiable (by decide) t)
      rw [differentiableOn_congr heq]
      exact hV_diff2.sub (hB_d1_cd.differentiable one_ne_zero).differentiableOn)
    (by simp [B, c0, cT, S, hsinh_ne])
    (by simp [B, c0, cT, S, hsinh_ne])
    (by
      intro t ht
      have ht_nhds : Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hd1_eq : (fun τ ↦ deriv (fun s ↦ V s - B s) τ) =ᶠ[𝓝 t]
          fun τ ↦ deriv V τ - deriv B τ := by
        filter_upwards [ht_nhds] with τ hτ
        exact deriv_fun_sub ((hV_diff1 τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ))
          (hB_cd.differentiable (by decide) τ)
      rw [hd1_eq.deriv_eq, deriv_fun_sub ((hV_diff2 t ht).differentiableAt ht_nhds)
        (hB_d1_cd.differentiable one_ne_zero t), hB_d2 t]
      linarith [hineq t ht])
  intro t ht
  have hle := sub_nonpos.mp (hmp t ht)
  dsimp [B, c0, cT, S] at hle
  convert hle using 1
  ring


/-- Elementary bound: `sinh (a - b) ≤ exp (-b) * sinh a` for `b ≥ 0`. -/
theorem sinh_sub_le_exp_neg_mul_sinh {a b : ℝ} (hb : 0 ≤ b) :
    Real.sinh (a - b) ≤ Real.exp (-b) * Real.sinh a := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1
  have h2 : Real.exp (-(a - b)) = Real.exp (-a) * Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  have h3 : Real.exp (-a) * Real.exp (-b) ≤ Real.exp (-a) * Real.exp b :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
  nlinarith

/-- The left `sinh` kernel decays: `sinh (μ (T - t)) / sinh (μ T) ≤ exp (-(μ t))`. -/
theorem sinh_ratio_le_exp_left {μ T t : ℝ} (hμ : 0 < μ) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Real.sinh (μ * (T - t)) / Real.sinh (μ * T) ≤ Real.exp (-(μ * t)) := by
  have hpos : 0 < Real.sinh (μ * T) := Real.sinh_pos_iff.mpr (mul_pos hμ hT)
  rw [div_le_iff₀ hpos]
  have h := sinh_sub_le_exp_neg_mul_sinh (a := μ * T) (b := μ * t)
    (mul_nonneg hμ.le ht.1)
  rwa [← mul_sub] at h

/-- The right `sinh` kernel decays: `sinh (μ t) / sinh (μ T) ≤ exp (-(μ (T - t)))`. -/
theorem sinh_ratio_le_exp_right {μ T t : ℝ} (hμ : 0 < μ) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Real.sinh (μ * t) / Real.sinh (μ * T) ≤ Real.exp (-(μ * (T - t))) := by
  have h := sinh_ratio_le_exp_left hμ hT (t := T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [sub_sub_cancel] using h


/-- **`sinh` turnpike bound for `√u`**, where `u ≥ 0`, `(u')² ≤ 4 u w`, `w ≥ 0` and
`u'' ≥ 2 (w + μ² u)` on `[0, T]`, with `u` of class `C²` on an open set containing `[0, T]`. -/
theorem sqrt_sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {u w : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 2 u I)
    (hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hcs : ∀ t ∈ Icc 0 T, (deriv u t) ^ 2 ≤ 4 * u t * w t)
    (hode : ∀ t ∈ Icc 0 T, 2 * (w t + μ ^ 2 * u t) ≤ deriv (deriv u) t) :
    ∀ t ∈ Icc 0 T,
      Real.sqrt (u t) ≤
        (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * Real.sqrt (u 0) +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * Real.sqrt (u T) := by
  have hF_reg : ∀ δ : ℝ, 0 < δ →
      (∃ U, IsOpen U ∧ Icc 0 T ⊆ U ∧ U ⊆ I ∧
        ContDiffOn ℝ 2 (fun τ ↦ Real.sqrt (u τ + δ ^ 2)) U) ∧
      (∀ t ∈ Icc 0 T,
        μ ^ 2 * (Real.sqrt (u t + δ ^ 2) - δ) ≤
          deriv (deriv (fun τ ↦ Real.sqrt (u τ + δ ^ 2))) t) := by
    intro δ hδ
    let fδ : ℝ → ℝ := fun τ ↦ Real.sqrt (u τ + δ ^ 2)
    let U : Set ℝ := I ∩ (fun τ ↦ u τ + δ ^ 2) ⁻¹' Ioi 0
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hcont_at : ContinuousAt (fun τ ↦ u τ + δ ^ 2) x :=
        ((hu_cd.continuousOn.add continuousOn_const).continuousWithinAt hx.1).continuousAt
          (hI.mem_nhds hx.1)
      exact inter_mem (hI.mem_nhds hx.1) (hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
    have hIT_U : Icc 0 T ⊆ U := fun t ht ↦
      ⟨hIT ht, show (0 : ℝ) < u t + δ ^ 2 by linarith [hu_nonneg t ht, sq_pos_of_pos hδ]⟩
    have hfδ_cd : ContDiffOn ℝ 2 fδ U := by
      intro t ht
      exact (Real.contDiffAt_sqrt ht.2.ne').comp_contDiffWithinAt t
        ((hu_cd.mono inter_subset_left t ht).add contDiffWithinAt_const)
    refine ⟨⟨U, hU_open, hIT_U, inter_subset_left, hfδ_cd⟩, ?_⟩
    intro t ht
    have htU : U ∈ 𝓝 t := hU_open.mem_nhds (hIT_U ht)
    have hu_d1 : ∀ τ ∈ U, HasDerivAt u (deriv u τ) τ := fun τ hτ ↦
      ((hu_cd.differentiableOn (by decide) τ hτ.1).differentiableAt
        (hI.mem_nhds hτ.1)).hasDerivAt
    have hu_d2 : HasDerivAt (deriv u) (deriv (deriv u) t) t := by
      have hcd1 : ContDiffOn ℝ 1 (deriv u) I := by
        refine (hu_cd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
        intro τ hτ
        exact (derivWithin_of_isOpen hI hτ).symm
      exact ((hcd1.differentiableOn one_ne_zero t (hIT ht)).differentiableAt
        (hI.mem_nhds (hIT ht))).hasDerivAt
    have hd1_eq : ∀ τ ∈ U, deriv fδ τ = deriv u τ / (2 * fδ τ) := by
      intro τ hτ
      have hg : HasDerivAt (fun x ↦ u x + δ ^ 2) (deriv u τ) τ := by
        simpa using (hu_d1 τ hτ).add_const (δ ^ 2)
      have hs : HasDerivAt fδ (1 / (2 * Real.sqrt (u τ + δ ^ 2)) * deriv u τ) τ :=
        (Real.hasDerivAt_sqrt hτ.2.ne').comp τ hg
      rw [hs.deriv]
      change 1 / (2 * fδ τ) * deriv u τ = deriv u τ / (2 * fδ τ)
      ring
    have hd1_ev : (deriv fδ) =ᶠ[𝓝 t] fun τ ↦ deriv u τ / (2 * fδ τ) := by
      filter_upwards [htU] with τ hτ
      exact hd1_eq τ hτ
    have hfδ_d : HasDerivAt fδ (deriv u t / (2 * fδ t)) t := by
      have hg : HasDerivAt (fun x ↦ u x + δ ^ 2) (deriv u t) t := by
        simpa using (hu_d1 t (hIT_U ht)).add_const (δ ^ 2)
      have hs : HasDerivAt fδ (1 / (2 * fδ t) * deriv u t) t :=
        (Real.hasDerivAt_sqrt (hIT_U ht).2.ne').comp t hg
      convert hs using 1
      ring
    have hfδ_pos : 0 < fδ t := Real.sqrt_pos.mpr (hIT_U ht).2
    have h2f_ne : 2 * fδ t ≠ 0 := by positivity
    have hd2_at : HasDerivAt (fun τ ↦ deriv u τ / (2 * fδ τ))
        ((deriv (deriv u) t * (2 * fδ t) -
          deriv u t * (2 * (deriv u t / (2 * fδ t)))) / (2 * fδ t) ^ 2) t :=
      hu_d2.div (hfδ_d.const_mul 2) h2f_ne
    rw [hd1_ev.deriv_eq, hd2_at.deriv]
    have hfδ_sq : fδ t ^ 2 = u t + δ ^ 2 := Real.sq_sqrt (hIT_U ht).2.le
    have hfδ_ge : δ ≤ fδ t := by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_le_sqrt (by linarith [hu_nonneg t ht])
    have hw := hw_nonneg t ht
    have hcs_t := hcs t ht
    have hode_t := hode t ht
    have hnum_ge : 4 * μ ^ 2 * u t * fδ t ^ 2 ≤
        2 * (u t + δ ^ 2) * deriv (deriv u) t - (deriv u t) ^ 2 := by
      have h_pos1 : 0 ≤ 2 * (u t + δ ^ 2) := by linarith [hu_nonneg t ht, sq_nonneg δ]
      have h_mul := mul_le_mul_of_nonneg_left hode_t h_pos1
      have h0 : 0 ≤ δ ^ 2 * w t := mul_nonneg (sq_nonneg δ) hw
      have h1 : 0 ≤ μ ^ 2 * u t * δ ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg μ) (hu_nonneg t ht))
        (sq_nonneg δ)
      rw [hfδ_sq]
      linarith
    have hstep1 : μ ^ 2 * (u t / fδ t) ≤
        (deriv (deriv u) t * (2 * fδ t) -
          deriv u t * (2 * (deriv u t / (2 * fδ t)))) / (2 * fδ t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h_lhs : μ ^ 2 * (u t / fδ t) * (2 * fδ t) ^ 2 = 4 * μ ^ 2 * u t * fδ t := by
        field_simp [hfδ_pos.ne']
        norm_num
      have h_rhs : deriv (deriv u) t * (2 * fδ t) -
          deriv u t * (2 * (deriv u t / (2 * fδ t))) =
          (2 * (u t + δ ^ 2) * deriv (deriv u) t - (deriv u t) ^ 2) / fδ t := by
        field_simp [hfδ_pos.ne']
        rw [hfδ_sq]
      rw [h_lhs, h_rhs, le_div_iff₀ hfδ_pos]
      have hmul : 4 * μ ^ 2 * u t * fδ t * fδ t = 4 * μ ^ 2 * u t * fδ t ^ 2 := by ring
      linarith
    have hstep2 : fδ t - δ ≤ u t / fδ t := by
      rw [le_div_iff₀ hfδ_pos]
      have : (fδ t - δ) * fδ t = fδ t ^ 2 - δ * fδ t := by ring
      rw [this, hfδ_sq]
      nlinarith
    have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
    nlinarith
  intro t ht
  have h_delta : ∀ δ : ℝ, 0 < δ →
      Real.sqrt (u t + δ ^ 2) - δ ≤
        (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * (Real.sqrt (u 0 + δ ^ 2) - δ) +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * (Real.sqrt (u T + δ ^ 2) - δ) := by
    intro δ hδ
    rcases hF_reg δ hδ with ⟨⟨U, hU_open, hIT_U, _, hfδ_cd⟩, hineq⟩
    let gδ : ℝ → ℝ := fun τ ↦ Real.sqrt (u τ + δ ^ 2) - δ
    have hgδ_cd : ContDiffOn ℝ 2 gδ U := hfδ_cd.sub contDiffOn_const
    have hIoo_U : Ioo 0 T ⊆ U := subset_trans Ioo_subset_Icc_self hIT_U
    have hgδ_cont : ContinuousOn gδ (Icc 0 T) := hgδ_cd.continuousOn.mono hIT_U
    have hgδ_d1 : DifferentiableOn ℝ gδ (Ioo 0 T) :=
      (hgδ_cd.differentiableOn (by decide)).mono hIoo_U
    have hgδ_d2 : DifferentiableOn ℝ (deriv gδ) (Ioo 0 T) := by
      have hcd1 : ContDiffOn ℝ 1 (deriv gδ) U := by
        refine (hgδ_cd.derivWithin hU_open.uniqueDiffOn (by decide)).congr ?_
        intro τ hτ
        exact (derivWithin_of_isOpen hU_open hτ).symm
      exact (hcd1.differentiableOn one_ne_zero).mono hIoo_U
    have hineq' : ∀ τ ∈ Ioo 0 T, μ ^ 2 * gδ τ ≤ deriv (deriv gδ) τ := by
      intro τ hτ
      have hτU : U ∈ 𝓝 τ := hU_open.mem_nhds (hIoo_U hτ)
      have h1 : (deriv gδ) =ᶠ[𝓝 τ] deriv (fun x ↦ Real.sqrt (u x + δ ^ 2)) := by
        filter_upwards [hτU] with x _
        exact deriv_sub_const δ
      rw [h1.deriv_eq]
      exact hineq τ (Ioo_subset_Icc_self hτ)
    exact sinh_turnpike_bound hT hμ hgδ_cont hgδ_d1 hgδ_d2 hineq' t ht
  have hlim_pt : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun δ : ℝ ↦ Real.sqrt (s + δ ^ 2) - δ) (𝓝[>] 0) (𝓝 (Real.sqrt s)) := by
    intro s _
    have h1 : Tendsto (fun δ : ℝ ↦ Real.sqrt (s + δ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt (s + 0 ^ 2))) :=
      (Continuous.continuousAt (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_pow 2)))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
      (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * (Real.sqrt (u 0 + δ ^ 2) - δ) +
      (Real.sinh (μ * t) / Real.sinh (μ * T)) * (Real.sqrt (u T + δ ^ 2) - δ))
      (𝓝[>] 0)
      (𝓝 ((Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * Real.sqrt (u 0) +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * Real.sqrt (u T))) :=
    ((hlim_pt (u 0) (hu_nonneg 0 (left_mem_Icc.mpr hT.le))).const_mul _).add
      ((hlim_pt (u T) (hu_nonneg T (right_mem_Icc.mpr hT.le))).const_mul _)
  exact le_of_tendsto_of_tendsto (hlim_pt (u t) (hu_nonneg t ht)) hlim_rhs
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall h_delta))

end AnalysisBase.TimeSpaces
