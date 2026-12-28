/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval

/-!
# Euler–Lagrange equations and Hamilton's ordinary differential equations

This module proves the classical first-variation derivation of the Euler–Lagrange system for
`C²` minimizers of the action functional and the Legendre transformation of the Euler–Lagrange
system into Hamilton's ordinary differential equations together with conservation of the
Hamiltonian, following L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 3.3.1,
Theorems 1 and 2 (pp. 116–119).

## Main declarations

* `PDEBase.Control.euler_lagrange_equations`: Evans §3.3.1, Theorem 1 (p. 116)
  (`Euler-Lagrange-Equations`).
* `PDEBase.Control.hamiltons_ode`: Evans §3.3.1, Theorem 2 (p. 119)
  (`Hamiltons-ODE`).
-/

open Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace PDEBase.Control

/-! ### Private partial-gradient regularity and variational helpers -/

private theorem fderiv_lagrangian_decomp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E × E → ℝ} {v₀ q₀ : E}
    (hL_diff : DifferentiableAt ℝ L (v₀, q₀)) :
    HasFDerivAt (fun u => L (u, q₀))
      ((fderiv ℝ L (v₀, q₀)).comp (ContinuousLinearMap.inl ℝ E E)) v₀ ∧
    HasFDerivAt (fun q => L (v₀, q))
      ((fderiv ℝ L (v₀, q₀)).comp (ContinuousLinearMap.inr ℝ E E)) q₀ ∧
    ∀ dw dq : E,
      fderiv ℝ L (v₀, q₀) (dw, dq) =
        inner ℝ (gradient (fun u => L (u, q₀)) v₀) dw +
          inner ℝ (gradient (fun q => L (v₀, q)) q₀) dq := by
  have h1 : HasFDerivAt (fun u => L (u, q₀))
      ((fderiv ℝ L (v₀, q₀)).comp (ContinuousLinearMap.inl ℝ E E)) v₀ :=
    hL_diff.hasFDerivAt.comp v₀ ((hasFDerivAt_id v₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) q₀ v₀))
  have h2 : HasFDerivAt (fun q => L (v₀, q))
      ((fderiv ℝ L (v₀, q₀)).comp (ContinuousLinearMap.inr ℝ E E)) q₀ :=
    hL_diff.hasFDerivAt.comp q₀ ((hasFDerivAt_const (𝕜 := ℝ) v₀ q₀).prodMk (hasFDerivAt_id q₀))
  refine ⟨h1, h2, fun dw dq => ?_⟩
  have hg1 : inner ℝ (gradient (fun u => L (u, q₀)) v₀) dw = fderiv ℝ L (v₀, q₀) (dw, 0) := by
    rw [inner_gradient_left, h1.fderiv]
    rfl
  have hg2 : inner ℝ (gradient (fun q => L (v₀, q)) q₀) dq = fderiv ℝ L (v₀, q₀) (0, dq) := by
    rw [inner_gradient_left, h2.fderiv]
    rfl
  rw [hg1, hg2, ← (fderiv ℝ L (v₀, q₀)).map_add]
  congr 1
  ext <;> simp

private theorem contDiff_partialGradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E × E → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (fun z : E × E => gradient (fun u => L (u, z.2)) z.1) ∧
    ContDiff ℝ 1 (fun z : E × E => gradient (fun q => L (z.1, q)) z.2) := by
  let inlE := ContinuousLinearMap.inl ℝ E E
  let inrE := ContinuousLinearMap.inr ℝ E E
  let π₁L : (E × E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun M => (InnerProductSpace.toDual ℝ E).symm (M.comp inlE)
      map_add' := fun M₁ M₂ => by
        change (InnerProductSpace.toDual ℝ E).symm ((M₁ + M₂).comp inlE) = _
        rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c M => by
        change (InnerProductSpace.toDual ℝ E).symm ((c • M).comp inlE) = _
        rw [ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply] }
  let π₁ : (E × E →L[ℝ] ℝ) →L[ℝ] E :=
    π₁L.mkContinuous ‖inlE‖ fun M => by
      change ‖(InnerProductSpace.toDual ℝ E).symm (M.comp inlE)‖ ≤ ‖inlE‖ * ‖M‖
      rw [LinearIsometryEquiv.norm_map, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le M inlE
  let π₂L : (E × E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun M => (InnerProductSpace.toDual ℝ E).symm (M.comp inrE)
      map_add' := fun M₁ M₂ => by
        change (InnerProductSpace.toDual ℝ E).symm ((M₁ + M₂).comp inrE) = _
        rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c M => by
        change (InnerProductSpace.toDual ℝ E).symm ((c • M).comp inrE) = _
        rw [ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply] }
  let π₂ : (E × E →L[ℝ] ℝ) →L[ℝ] E :=
    π₂L.mkContinuous ‖inrE‖ fun M => by
      change ‖(InnerProductSpace.toDual ℝ E).symm (M.comp inrE)‖ ≤ ‖inrE‖ * ‖M‖
      rw [LinearIsometryEquiv.norm_map, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le M inrE
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ L) := hL.fderiv_right (m := 1) (by decide)
  have hL_diff : Differentiable ℝ L := hL.differentiable (by decide)
  have h_c1 : ContDiff ℝ 1 (fun z : E × E => π₁ (fderiv ℝ L z)) := π₁.contDiff.comp hfderiv
  have h_c2 : ContDiff ℝ 1 (fun z : E × E => π₂ (fderiv ℝ L z)) := π₂.contDiff.comp hfderiv
  have h_eq1 : (fun z : E × E => π₁ (fderiv ℝ L z)) =
      fun z : E × E => gradient (fun u => L (u, z.2)) z.1 := by
    funext ⟨z₁, z₂⟩
    obtain ⟨h1, _, _⟩ := fderiv_lagrangian_decomp (hL_diff (z₁, z₂))
    change (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ L (z₁, z₂)).comp inlE) =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u => L (u, z₂)) z₁)
    rw [h1.fderiv]
  have h_eq2 : (fun z : E × E => π₂ (fderiv ℝ L z)) =
      fun z : E × E => gradient (fun q => L (z.1, q)) z.2 := by
    funext ⟨z₁, z₂⟩
    obtain ⟨_, h2, _⟩ := fderiv_lagrangian_decomp (hL_diff (z₁, z₂))
    change (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ L (z₁, z₂)).comp inrE) =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun q => L (z₁, q)) z₂)
    rw [h2.fderiv]
  exact ⟨h_eq1 ▸ h_c1, h_eq2 ▸ h_c2⟩

private theorem first_variation_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E × E → ℝ} (hL : ContDiff ℝ 2 L)
    {t : ℝ} (ht : 0 < t)
    {x : ℝ → E} (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
    (hx_min : ∀ w : ℝ → E,
      ContDiffOn ℝ 2 w (Set.Icc 0 t) → w 0 = x 0 → w t = x t →
        (∫ s in (0 : ℝ)..t, L (derivWithin x (Set.Icc 0 t) s, x s)) ≤
          ∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s, w s))
    {y : ℝ → E} (hy_reg : ContDiff ℝ 2 y) (hy0 : y 0 = 0) (hyt : y t = 0) :
    (∫ s in (0 : ℝ)..t,
      (inner ℝ (gradient (fun v => L (v, x s)) (derivWithin x (Set.Icc 0 t) s)) (deriv y s) +
        inner ℝ (gradient (fun q => L (derivWithin x (Set.Icc 0 t) s, q)) (x s)) (y s))) = 0 := by
  set x' : ℝ → E := derivWithin x (Set.Icc 0 t)
  set y' : ℝ → E := deriv y
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc 0 t) := uniqueDiffOn_Icc ht
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := hx_reg.continuousOn
  have hx'_cont : ContinuousOn x' (Set.Icc 0 t) :=
    hx_reg.continuousOn_derivWithin hIcc_ud (by decide)
  have hy_cont : Continuous y := hy_reg.continuous
  have hy'_cont : Continuous y' := hy_reg.continuous_deriv (by decide)
  let F : ℝ → ℝ → ℝ := fun r s => L (x' s + r • y' s, x s + r • y s)
  let F' : ℝ → ℝ → ℝ := fun r s =>
    fderiv ℝ L (x' s + r • y' s, x s + r • y s) (y' s, y s)
  have h_w_deriv : ∀ r : ℝ, ∀ s ∈ Set.Icc 0 t,
      derivWithin (fun τ => x τ + r • y τ) (Set.Icc 0 t) s = x' s + r • y' s := by
    intro r s hs
    have hx_d : HasDerivWithinAt x (x' s) (Set.Icc 0 t) s :=
      (hx_reg.differentiableOn (by decide) s hs).hasDerivWithinAt
    have hy_d : HasDerivWithinAt y (y' s) (Set.Icc 0 t) s :=
      ((hy_reg.differentiable (by decide) s).hasDerivAt).hasDerivWithinAt
    exact (hx_d.add (hy_d.const_smul r)).derivWithin (hIcc_ud s hs)
  have h_min : IsLocalMin (fun r => ∫ s in (0 : ℝ)..t, F r s) 0 := by
    refine Filter.Eventually.of_forall fun r => ?_
    have hw_reg : ContDiffOn ℝ 2 (fun τ => x τ + r • y τ) (Set.Icc 0 t) :=
      hx_reg.add (hy_reg.contDiffOn.const_smul r)
    have hw0 : x 0 + r • y 0 = x 0 := by simp [hy0]
    have hwt : x t + r • y t = x t := by simp [hyt]
    have h_ineq := hx_min (fun τ => x τ + r • y τ) hw_reg hw0 hwt
    have h_congr : (∫ s in (0 : ℝ)..t, L (derivWithin (fun τ => x τ + r • y τ) (Set.Icc 0 t) s,
        x s + r • y s)) = ∫ s in (0 : ℝ)..t, F r s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      simp only [F, h_w_deriv r s hs]
    have h_zero : (∫ s in (0 : ℝ)..t, F 0 s) =
        ∫ s in (0 : ℝ)..t, L (x' s, x s) := by
      simp [F]
    change (∫ s in (0 : ℝ)..t, F 0 s) ≤ ∫ s in (0 : ℝ)..t, F r s
    rw [h_zero, ← h_congr]
    exact h_ineq
  have hF_cont : ∀ r : ℝ, ContinuousOn (F r) (Set.Icc 0 t) := fun r =>
    hL.continuous.comp_continuousOn
      ((hx'_cont.add (continuousOn_const.smul hy'_cont.continuousOn)).prodMk
        (hx_cont.add (continuousOn_const.smul hy_cont.continuousOn)))
  let K : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 t
  have h_maps_snd : Set.MapsTo Prod.snd K (Set.Icc 0 t) := fun _ hp => hp.2
  have hF'_joint_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
    have hfderiv_cont : Continuous (fderiv ℝ L) :=
      (hL.fderiv_right (m := 1) (by decide)).continuous
    have h_arg1 : ContinuousOn (fun p : ℝ × ℝ => x' p.2 + p.1 • y' p.2) K :=
      (hx'_cont.comp continuousOn_snd h_maps_snd).add
        (continuousOn_fst.smul (hy'_cont.comp continuous_snd).continuousOn)
    have h_arg2 : ContinuousOn (fun p : ℝ × ℝ => x p.2 + p.1 • y p.2) K :=
      (hx_cont.comp continuousOn_snd h_maps_snd).add
        (continuousOn_fst.smul (hy_cont.comp continuous_snd).continuousOn)
    have h_dir : ContinuousOn (fun p : ℝ × ℝ => (y' p.2, y p.2)) K :=
      ((hy'_cont.prodMk hy_cont).comp continuous_snd).continuousOn
    exact (hfderiv_cont.comp_continuousOn (h_arg1.prodMk h_arg2)).clm_apply h_dir
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_joint_cont
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_maps_zero : Set.MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Set.Icc 0 t) K :=
    fun _ hs => ⟨h0_mem, hs⟩
  have hF'_zero_cont : ContinuousOn (F' 0) (Set.Icc 0 t) :=
    hF'_joint_cont.comp (continuousOn_const.prodMk continuousOn_id) h_maps_zero
  have hL_diff : Differentiable ℝ L := hL.differentiable (by decide)
  have h_leibniz : HasDerivAt (fun r => ∫ s in (0 : ℝ)..t, F r s)
      (∫ s in (0 : ℝ)..t, F' 0 s) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => C)
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Filter.Eventually.of_forall fun r => ?_)
      ((hF_cont 0).intervalIntegrable_of_Icc ht.le)
      ?_
      (Filter.Eventually.of_forall fun s hs r hr => ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ r _ => ?_)).2
    · refine ((hF_cont r).mono ?_).aestronglyMeasurable measurableSet_uIoc
      rw [Set.uIoc_of_le ht.le]
      exact Set.Ioc_subset_Icc_self
    · refine (hF'_zero_cont.mono ?_).aestronglyMeasurable measurableSet_uIoc
      rw [Set.uIoc_of_le ht.le]
      exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le ht.le] at hs
      exact hC (r, s) ⟨hr, Set.Ioc_subset_Icc_self hs⟩
    · have h_curve : HasDerivAt (fun τ : ℝ => (x' s + τ • y' s, x s + τ • y s))
          (y' s, y s) r := by
        have h_c1 : HasDerivAt (fun τ : ℝ => x' s + τ • y' s) (y' s) r := by
          simpa using ((hasDerivAt_id r).smul_const (y' s)).const_add (x' s)
        have h_c2 : HasDerivAt (fun τ : ℝ => x s + τ • y s) (y s) r := by
          simpa using ((hasDerivAt_id r).smul_const (y s)).const_add (x s)
        exact h_c1.prodMk h_c2
      exact (hL_diff (x' s + r • y' s, x s + r • y s)).hasFDerivAt.comp_hasDerivAt r h_curve
  have h_zero_deriv : (∫ s in (0 : ℝ)..t, F' 0 s) = 0 :=
    h_min.hasDerivAt_eq_zero h_leibniz
  refine Eq.trans (intervalIntegral.integral_congr fun s hs => ?_) h_zero_deriv
  rw [Set.uIcc_of_le ht.le] at hs
  obtain ⟨_, _, h_dec⟩ := fderiv_lagrangian_decomp (hL_diff (x' s, x s))
  simpa [F'] using (h_dec (y' s) (y s)).symm

private theorem euler_lagrange_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E × E → ℝ} (hL : ContDiff ℝ 2 L)
    {t : ℝ} (ht : 0 < t)
    {x : ℝ → E} (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
    (hx_min : ∀ w : ℝ → E,
      ContDiffOn ℝ 2 w (Set.Icc 0 t) → w 0 = x 0 → w t = x t →
        (∫ s in (0 : ℝ)..t, L (derivWithin x (Set.Icc 0 t) s, x s)) ≤
          ∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s, w s)) :
    ∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ
        (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s ∧
      -deriv (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s +
        gradient (fun q => L (deriv x s, q)) (x s) = 0 := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc 0 t) := uniqueDiffOn_Icc ht
  obtain ⟨hGv_reg, hGx_reg⟩ := contDiff_partialGradient hL
  set x' : ℝ → E := derivWithin x (Set.Icc 0 t)
  have hx'_reg : ContDiffOn ℝ 1 x' (Set.Icc 0 t) :=
    hx_reg.derivWithin hIcc_ud (by decide)
  set P : ℝ → E := fun s => gradient (fun v => L (v, x s)) (x' s)
  set Q : ℝ → E := fun s => gradient (fun q => L (x' s, q)) (x s)
  have hP_reg : ContDiffOn ℝ 1 P (Set.Icc 0 t) :=
    hGv_reg.comp_contDiffOn (hx'_reg.prodMk (hx_reg.of_le (by decide)))
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t) :=
    hGx_reg.continuous.comp_continuousOn (hx'_reg.continuousOn.prodMk hx_reg.continuousOn)
  set P' : ℝ → E := derivWithin P (Set.Icc 0 t)
  have hP'_cont : ContinuousOn P' (Set.Icc 0 t) :=
    hP_reg.continuousOn_derivWithin hIcc_ud le_rfl
  have h_deriv_Ioo : ∀ s ∈ Set.Ioo 0 t,
      derivWithin x (Set.Icc 0 t) s = deriv x s ∧
      HasDerivAt (fun r => gradient (fun v => L (v, x r)) (deriv x r)) (P' s) s := by
    intro s hs
    have h_nhds : Set.Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hx_eq : derivWithin x (Set.Icc 0 t) s = deriv x s :=
      derivWithin_of_mem_nhds h_nhds
    have hP_diff : DifferentiableAt ℝ P s :=
      (hP_reg.contDiffAt h_nhds).differentiableAt (by decide)
    have hP_d : HasDerivAt P (P' s) s := by
      have hd := hP_diff.hasDerivAt
      rwa [← derivWithin_of_mem_nhds h_nhds] at hd
    have h_ev : P =ᶠ[𝓝 s] fun r => gradient (fun v => L (v, x r)) (deriv x r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hxr : derivWithin x (Set.Icc 0 t) r = deriv x r :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
      simp only [P, x', hxr]
    exact ⟨hx_eq, hP_d.congr_of_eventuallyEq h_ev.symm⟩
  set Φ : ℝ → E := fun s => -P' s + Q s
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) := hP'_cont.neg.add hQ_cont
  set Φ₀ : ℝ → E := (Set.Ioo 0 t).indicator Φ
  have hΦ₀_cont : ContinuousOn Φ₀ (Set.Ioo 0 t) :=
    (hΦ_cont.mono Set.Ioo_subset_Icc_self).congr fun s hs => Set.indicator_of_mem hs Φ
  have hΦ₀_loc : LocallyIntegrableOn Φ₀ (Set.Ioo 0 t) volume :=
    hΦ₀_cont.locallyIntegrableOn measurableSet_Ioo
  have h_test : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo 0 t → ∫ s : ℝ, g s • Φ₀ s = 0 := by
    intro g hg_diff hg_supp hg_sub
    have hg0 : g 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => (Set.mem_Ioo.mp (hg_sub h)).1.ne rfl
    have hgt : g t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => (Set.mem_Ioo.mp (hg_sub h)).2.ne rfl
    have hg_cont : ContinuousOn g (Set.uIcc 0 t) := hg_diff.continuous.continuousOn
    have hg'_cont : Continuous (deriv g) := hg_diff.continuous_deriv (by simp)
    have hg'_int : IntervalIntegrable (deriv g) volume 0 t :=
      hg'_cont.continuousOn.intervalIntegrable_of_Icc ht.le
    have hP_uIcc : ContinuousOn P (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.le]
      exact hP_reg.continuousOn
    have hP'_int : IntervalIntegrable P' volume 0 t := hP'_cont.intervalIntegrable_of_Icc ht.le
    have h_ibp : (∫ s in (0 : ℝ)..t, g s • P' s) =
        g t • P t - g 0 • P 0 - ∫ s in (0 : ℝ)..t, deriv g s • P s := by
      refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
        hg_cont hP_uIcc (fun s hs => ?_) (fun s hs => ?_) hg'_int hP'_int
      · exact (hg_diff.differentiable (by simp) s).hasDerivAt
      · rw [min_eq_left ht.le, max_eq_right ht.le] at hs
        have h_nhds : Set.Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hd := ((hP_reg.contDiffAt h_nhds).differentiableAt (by decide)).hasDerivAt
        rwa [← derivWithin_of_mem_nhds h_nhds] at hd
    rw [hg0, hgt, zero_smul, zero_smul, sub_zero, zero_sub] at h_ibp
    have h_var_vec : (∫ s in (0 : ℝ)..t, (deriv g s • P s + g s • Q s)) = 0 := by
      set Ivec : E := ∫ s in (0 : ℝ)..t, (deriv g s • P s + g s • Q s)
      have h_inner_zero : ∀ v₀ : E, inner ℝ v₀ Ivec = 0 := by
        intro v₀
        have hy_reg : ContDiff ℝ 2 (fun s => g s • v₀) :=
          (hg_diff.of_le (by simp)).smul contDiff_const
        have hy0 : g 0 • v₀ = 0 := by simp [hg0]
        have hyt : g t • v₀ = 0 := by simp [hgt]
        have hfv := first_variation_eq_zero hL ht hx_reg hx_min hy_reg hy0 hyt
        have hy_deriv : ∀ s : ℝ, deriv (fun τ => g τ • v₀) s = deriv g s • v₀ := fun s =>
          ((hg_diff.differentiable (by simp) s).hasDerivAt.smul_const v₀).deriv
        have h_int_term : IntervalIntegrable
            (fun s => deriv g s • P s + g s • Q s) volume 0 t :=
          ((hg'_cont.continuousOn.smul hP_reg.continuousOn).add
            (hg_diff.continuous.continuousOn.smul hQ_cont)).intervalIntegrable_of_Icc ht.le
        have h_comm := (InnerProductSpace.toDual ℝ E v₀).intervalIntegral_comp_comm h_int_term
        change inner ℝ v₀ Ivec = 0
        have h_dual : inner ℝ v₀ Ivec =
            ∫ s in (0 : ℝ)..t, (InnerProductSpace.toDual ℝ E v₀)
              (deriv g s • P s + g s • Q s) := h_comm.symm
        rw [h_dual]
        refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_) hfv
        simp only [InnerProductSpace.toDual_apply_apply, hy_deriv s, inner_add_right,
          inner_smul_right]
        rw [real_inner_comm (P s) v₀, real_inner_comm (Q s) v₀]
      have h_self := h_inner_zero Ivec
      exact inner_self_eq_zero.mp h_self
    have h_int_gP' : IntervalIntegrable (fun s => g s • P' s) volume 0 t :=
      (hg_diff.continuous.continuousOn.smul hP'_cont).intervalIntegrable_of_Icc ht.le
    have h_int_gQ : IntervalIntegrable (fun s => g s • Q s) volume 0 t :=
      (hg_diff.continuous.continuousOn.smul hQ_cont).intervalIntegrable_of_Icc ht.le
    have h_int_gdP : IntervalIntegrable (fun s => deriv g s • P s) volume 0 t :=
      (hg'_cont.continuousOn.smul hP_reg.continuousOn).intervalIntegrable_of_Icc ht.le
    rw [intervalIntegral.integral_add h_int_gdP h_int_gQ] at h_var_vec
    have h_interval : (∫ s in (0 : ℝ)..t, g s • Φ s) = 0 := by
      have h_congr_phi : (∫ s in (0 : ℝ)..t, g s • Φ s) =
          ∫ s in (0 : ℝ)..t, (g s • Q s - g s • P' s) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp [Φ, smul_add, smul_neg, sub_eq_neg_add]
      rw [h_congr_phi, intervalIntegral.integral_sub h_int_gQ h_int_gP', h_ibp, sub_neg_eq_add,
        add_comm, h_var_vec]
    have h_ind : (fun s : ℝ => g s • Φ₀ s) =
        (Set.Ioc 0 t).indicator (fun s => g s • Φ s) := by
      funext s
      by_cases hs : s ∈ Set.Ioo 0 t
      · have hs_Ioc : s ∈ Set.Ioc 0 t := Set.Ioo_subset_Ioc_self hs
        simp [Φ₀, hs, hs_Ioc]
      · have hgs : g s = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hs (hg_sub h)
        by_cases hs_Ioc : s ∈ Set.Ioc 0 t <;> simp [hgs, hs_Ioc]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le ht.le]
    exact h_interval
  have h_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 t → Φ₀ s = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΦ₀_loc h_test
  have h_zero_Ioo : ∀ s ∈ Set.Ioo 0 t, Φ₀ s = 0 :=
    AnalysisBase.FunctionalAnalysis.eqOn_zero_of_ae_eq_zero_Ioo hΦ₀_cont h_ae
  intro s hs
  obtain ⟨hx_eq, hP_d⟩ := h_deriv_Ioo s hs
  refine ⟨hP_d.differentiableAt, ?_⟩
  have hΦ_s : Φ s = 0 := by
    simpa only [Φ₀, Set.indicator_of_mem hs] using h_zero_Ioo s hs
  rw [hP_d.deriv]
  simpa [Φ, Q, x', hx_eq] using hΦ_s

private theorem hamiltons_ode_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L H : E × E → ℝ} {v : E × E → E}
    (hL : ContDiff ℝ 2 L)
    (hv : ContDiff ℝ 1 v)
    (h_inv : ∀ p₀ q₀ w : E, p₀ = gradient (fun u => L (u, q₀)) w ↔ w = v (p₀, q₀))
    (hH_def : ∀ p₀ q₀ : E, H (p₀, q₀) = inner ℝ p₀ (v (p₀, q₀)) - L (v (p₀, q₀), q₀))
    {t : ℝ} (ht : 0 < t)
    {x p : ℝ → E}
    (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
    (hx_el : ∀ s ∈ Set.Ioo 0 t,
      -deriv (fun r => gradient (fun w => L (w, x r)) (deriv x r)) s +
        gradient (fun q => L (deriv x s, q)) (x s) = 0)
    (hp_def : ∀ s ∈ Set.Ioo 0 t,
      p s = gradient (fun w => L (w, x s)) (deriv x s)) :
    (∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ p s ∧
      DifferentiableAt ℝ (fun p' => H (p', x s)) (p s) ∧
      DifferentiableAt ℝ (fun q => H (p s, q)) (x s) ∧
      deriv x s = gradient (fun p' => H (p', x s)) (p s) ∧
      deriv p s = -gradient (fun q => H (p s, q)) (x s) ∧
      HasDerivAt (fun r => H (p r, x r)) 0 s) ∧
    ∀ s₁ ∈ Set.Ioo 0 t, ∀ s₂ ∈ Set.Ioo 0 t,
      H (p s₁, x s₁) = H (p s₂, x s₂) := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc 0 t) := uniqueDiffOn_Icc ht
  have hL_diff : Differentiable ℝ L := hL.differentiable (by decide)
  have hv_diff : Differentiable ℝ v := hv.differentiable (by decide)
  have hH_fderiv : ∀ p₀ q₀ : E,
      ∃ DH : E × E →L[ℝ] ℝ,
        HasFDerivAt H DH (p₀, q₀) ∧
        ∀ dp dq : E,
          DH (dp, dq) =
            inner ℝ (v (p₀, q₀)) dp -
              inner ℝ (gradient (fun q => L (v (p₀, q₀), q)) q₀) dq := by
    intro p₀ q₀
    have hp₀ : p₀ = gradient (fun u => L (u, q₀)) (v (p₀, q₀)) :=
      (h_inv p₀ q₀ (v (p₀, q₀))).mpr rfl
    obtain ⟨_, _, hL_dec⟩ := fderiv_lagrangian_decomp (hL_diff (v (p₀, q₀), q₀))
    have hd_fst : HasFDerivAt (fun z : E × E => z.1)
        (ContinuousLinearMap.fst ℝ E E) (p₀, q₀) :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have hd_snd : HasFDerivAt (fun z : E × E => z.2)
        (ContinuousLinearMap.snd ℝ E E) (p₀, q₀) :=
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have hd_v : HasFDerivAt v (fderiv ℝ v (p₀, q₀)) (p₀, q₀) :=
      (hv_diff (p₀, q₀)).hasFDerivAt
    have hd_inner := hd_fst.inner ℝ hd_v
    have hd_Lcomp :=
      (hL_diff (v (p₀, q₀), q₀)).hasFDerivAt.comp (p₀, q₀) (hd_v.prodMk hd_snd)
    have hd_sub := hd_inner.sub hd_Lcomp
    have hd_H := hd_sub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨p', q'⟩ => hH_def p' q')
    refine ⟨_, hd_H, fun dp dq => ?_⟩
    change inner ℝ p₀ (fderiv ℝ v (p₀, q₀) (dp, dq)) + inner ℝ dp (v (p₀, q₀)) -
        fderiv ℝ L (v (p₀, q₀), q₀) (fderiv ℝ v (p₀, q₀) (dp, dq), dq) =
      inner ℝ (v (p₀, q₀)) dp - inner ℝ (gradient (fun q => L (v (p₀, q₀), q)) q₀) dq
    rw [hL_dec (fderiv ℝ v (p₀, q₀) (dp, dq)) dq, ← hp₀, real_inner_comm dp (v (p₀, q₀))]
    ring
  obtain ⟨hGv_reg, _⟩ := contDiff_partialGradient hL
  have hx'_reg : ContDiffOn ℝ 1 (derivWithin x (Set.Icc 0 t)) (Set.Icc 0 t) :=
    hx_reg.derivWithin hIcc_ud (by decide)
  let P_closed : ℝ → E := fun r =>
    gradient (fun w => L (w, x r)) (derivWithin x (Set.Icc 0 t) r)
  have hP_closed_reg : ContDiffOn ℝ 1 P_closed (Set.Icc 0 t) :=
    hGv_reg.comp_contDiffOn (hx'_reg.prodMk (hx_reg.of_le (by decide)))
  have h_main : ∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ p s ∧
      DifferentiableAt ℝ (fun p' => H (p', x s)) (p s) ∧
      DifferentiableAt ℝ (fun q => H (p s, q)) (x s) ∧
      deriv x s = gradient (fun p' => H (p', x s)) (p s) ∧
      deriv p s = -gradient (fun q => H (p s, q)) (x s) ∧
      HasDerivAt (fun r => H (p r, x r)) 0 s := by
    intro s hs
    have h_nhds : Set.Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hx_diff_s : DifferentiableAt ℝ x s :=
      (hx_reg.contDiffAt h_nhds).differentiableAt (by decide)
    have hP_diff_s : DifferentiableAt ℝ P_closed s :=
      (hP_closed_reg.contDiffAt h_nhds).differentiableAt (by decide)
    have h_ev_open : P_closed =ᶠ[𝓝 s] fun r => gradient (fun w => L (w, x r)) (deriv x r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hxr : derivWithin x (Set.Icc 0 t) r = deriv x r :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
      simp only [P_closed, hxr]
    have h_ev_p : P_closed =ᶠ[𝓝 s] p := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hxr : derivWithin x (Set.Icc 0 t) r = deriv x r :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
      rw [hp_def r hr]
      simp only [P_closed, hxr]
    have hp_hasDeriv : HasDerivAt p (deriv P_closed s) s :=
      hP_diff_s.hasDerivAt.congr_of_eventuallyEq h_ev_p.symm
    have hopen_hasDeriv : HasDerivAt
        (fun r => gradient (fun w => L (w, x r)) (deriv x r)) (deriv P_closed s) s :=
      hP_diff_s.hasDerivAt.congr_of_eventuallyEq h_ev_open.symm
    have hp_deriv_eq : deriv p s = gradient (fun q => L (deriv x s, q)) (x s) := by
      have hel := hx_el s hs
      rw [hopen_hasDeriv.deriv] at hel
      rw [hp_hasDeriv.deriv]
      have hsub : gradient (fun q => L (deriv x s, q)) (x s) - deriv P_closed s = 0 := by
        rwa [sub_eq_neg_add]
      exact (sub_eq_zero.mp hsub).symm
    have hv_eq : deriv x s = v (p s, x s) :=
      (h_inv (p s) (x s) (deriv x s)).mp (hp_def s hs)
    obtain ⟨DH, hDH, hDH_apply⟩ := hH_fderiv (p s) (x s)
    have hHp_fderiv : HasFDerivAt (fun p' => H (p', x s))
        (InnerProductSpace.toDual ℝ E (v (p s, x s))) (p s) := by
      have hc := hDH.comp (p s)
        ((hasFDerivAt_id (p s)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (x s) (p s)))
      refine hc.congr_fderiv ?_
      ext dp
      simpa [InnerProductSpace.toDual_apply_apply] using hDH_apply dp 0
    have hHq_fderiv : HasFDerivAt (fun q => H (p s, q))
        (InnerProductSpace.toDual ℝ E
          (-gradient (fun q => L (v (p s, x s), q)) (x s))) (x s) := by
      have hc := hDH.comp (x s)
        ((hasFDerivAt_const (𝕜 := ℝ) (p s) (x s)).prodMk (hasFDerivAt_id (x s)))
      refine hc.congr_fderiv ?_
      ext dq
      simpa [InnerProductSpace.toDual_apply_apply, inner_neg_left] using hDH_apply 0 dq
    have hHp_grad : gradient (fun p' => H (p', x s)) (p s) = v (p s, x s) :=
      (hasGradientAt_iff_hasFDerivAt.mpr hHp_fderiv).gradient
    have hHq_grad : gradient (fun q => H (p s, q)) (x s) =
        -gradient (fun q => L (v (p s, x s), q)) (x s) :=
      (hasGradientAt_iff_hasFDerivAt.mpr hHq_fderiv).gradient
    have hx_ode : deriv x s = gradient (fun p' => H (p', x s)) (p s) := by
      rw [hHp_grad, hv_eq]
    have hp_ode : deriv p s = -gradient (fun q => H (p s, q)) (x s) := by
      rw [hHq_grad, neg_neg, ← hv_eq, hp_deriv_eq]
    have hH_chain : HasDerivAt (fun r => H (p r, x r)) 0 s := by
      have h_pair : HasDerivAt (fun r => (p r, x r)) (deriv p s, deriv x s) s :=
        hp_hasDeriv.deriv ▸ hp_hasDeriv.prodMk hx_diff_s.hasDerivAt
      have h_comp := hDH.comp_hasDerivAt s h_pair
      refine h_comp.congr_deriv ?_
      rw [hDH_apply (deriv p s) (deriv x s), ← hv_eq, hp_deriv_eq,
        real_inner_comm (gradient (fun q => L (deriv x s, q)) (x s)) (deriv x s), sub_self]
    exact ⟨hp_hasDeriv.differentiableAt, hHp_fderiv.differentiableAt,
      hHq_fderiv.differentiableAt, hx_ode, hp_ode, hH_chain⟩
  refine ⟨h_main, ?_⟩
  have h_le_const : ∀ {a b : ℝ}, a ∈ Set.Ioo 0 t → b ∈ Set.Ioo 0 t → a ≤ b →
      H (p a, x a) = H (p b, x b) := by
    intro a b ha hb hab
    have h_sub : Set.Icc a b ⊆ Set.Ioo 0 t :=
      fun r hr => ⟨lt_of_lt_of_le ha.1 hr.1, lt_of_le_of_lt hr.2 hb.2⟩
    have h_cont : ContinuousOn (fun r => H (p r, x r)) (Set.Icc a b) :=
      fun r hr => (h_main r (h_sub hr)).2.2.2.2.2.continuousAt.continuousWithinAt
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h_cont
      (fun r hr => (h_main r (h_sub (Set.Ioo_subset_Icc_self hr))).2.2.2.2.2)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h_ftc
    linarith
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hle
  · exact h_le_const hs₁ hs₂ hle
  · exact (h_le_const hs₂ hs₁ hle).symm

/-! ### Public results -/

/-- Euler–Lagrange equations for a `C²` minimizer of the action functional (Evans 2010,
Section 3.3.1, Theorem 1, p. 116): if `L : ℝⁿ × ℝⁿ → ℝ` (with velocity in the first slot and
position in the second slot) is `C²` and `x ∈ C²([0, t]; ℝⁿ)` (`0 < t`) minimizes
`∫ s in 0..t, L (derivWithin w (Icc 0 t) s, w s)` among `C²` curves `w` with the same endpoints
`w 0 = x 0` and `w t = x t`, then on `(0, t)` the momentum map
`r ↦ D_v L(ẋ(r), x(r))` is differentiable and satisfies
`-d/ds (D_v L(ẋ(s), x(s))) + D_x L(ẋ(s), x(s)) = 0`.

Evans states `L` as smooth; `ContDiff ℝ 2 L` is the exact `C²` regularity needed so that every
action integrand is continuous on `[0, t]` and `r ↦ D_v L(ẋ(r), x(r))` is genuinely
differentiable at every `s ∈ (0, t)`. -/
theorem euler_lagrange_equations {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ContDiff ℝ 2 L)
    {t : ℝ} (ht : 0 < t)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
    (hx_min : ∀ w : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 w (Set.Icc 0 t) → w 0 = x 0 → w t = x t →
        (∫ s in (0 : ℝ)..t, L (derivWithin x (Set.Icc 0 t) s, x s)) ≤
          ∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s, w s)) :
    ∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ
        (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s ∧
      -deriv (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s +
        gradient (fun q => L (deriv x s, q)) (x s) = 0 :=
  euler_lagrange_hilbert hL ht hx_reg hx_min

/-- Derivation of Hamilton's ordinary differential equations and conservation of the Hamiltonian
along critical curves (Evans 2010, Section 3.3.1, Theorem 2, p. 119): if `L : ℝⁿ × ℝⁿ → ℝ` is
`C²`, the Legendre inversion equation `p₀ = D_v L(w, q₀)` is uniquely solved by `w = v(p₀, q₀)`
for a `C¹` map `v : ℝⁿ × ℝⁿ → ℝⁿ`, `H(p₀, q₀) = ⟪p₀, v(p₀, q₀)⟫ - L(v(p₀, q₀), q₀)`, and
`x ∈ C²([0, t]; ℝⁿ)` (`0 < t`) solves the Euler–Lagrange equations on `(0, t)` with generalized
momentum `p(s) = D_v L(ẋ(s), x(s))` on `(0, t)`, then `(x, p)` solves
`ẋ(s) = D_p H(p(s), x(s))`, `ṗ(s) = -D_x H(p(s), x(s))` for all `s ∈ (0, t)`,
`r ↦ H(p(r), x(r))` has zero derivative on `(0, t)`, and `s ↦ H(p(s), x(s))` is constant on
`(0, t)`.

Because Evans eq. (8) defines `p(s)` on `(0, t)`, constancy of `s ↦ H(p(s), x(s))` is stated on
`Set.Ioo 0 t`, together with explicit differentiability of `p` and both partial maps of `H` so
every derivative and gradient is genuine. -/
theorem hamiltons_ode {n : ℕ}
    {L H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hL : ContDiff ℝ 2 L)
    (hv : ContDiff ℝ 1 v)
    (h_inv : ∀ p₀ q₀ w : EuclideanSpace ℝ (Fin n),
      p₀ = gradient (fun u => L (u, q₀)) w ↔ w = v (p₀, q₀))
    (hH_def : ∀ p₀ q₀ : EuclideanSpace ℝ (Fin n),
      H (p₀, q₀) = inner ℝ p₀ (v (p₀, q₀)) - L (v (p₀, q₀), q₀))
    {t : ℝ} (ht : 0 < t)
    {x p : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
    (hx_el : ∀ s ∈ Set.Ioo 0 t,
      -deriv (fun r => gradient (fun w => L (w, x r)) (deriv x r)) s +
        gradient (fun q => L (deriv x s, q)) (x s) = 0)
    (hp_def : ∀ s ∈ Set.Ioo 0 t,
      p s = gradient (fun w => L (w, x s)) (deriv x s)) :
    (∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ p s ∧
      DifferentiableAt ℝ (fun p' => H (p', x s)) (p s) ∧
      DifferentiableAt ℝ (fun q => H (p s, q)) (x s) ∧
      deriv x s = gradient (fun p' => H (p', x s)) (p s) ∧
      deriv p s = -gradient (fun q => H (p s, q)) (x s) ∧
      HasDerivAt (fun r => H (p r, x r)) 0 s) ∧
    ∀ s₁ ∈ Set.Ioo 0 t, ∀ s₂ ∈ Set.Ioo 0 t,
      H (p s₁, x s₁) = H (p s₂, x s₂) :=
  hamiltons_ode_hilbert hL hv h_inv hH_def ht hx_reg hx_el hp_def

end PDEBase.Control
