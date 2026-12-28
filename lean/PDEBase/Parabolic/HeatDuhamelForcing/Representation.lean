/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatKernelIntegrals
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatSmoothing
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing.Basic
import PDEBase.Parabolic.HeatDuhamelForcing.TimeDerivative

/-!
# The forcing on `ℝⁿ × [0, T]` and the representation

Third part of `PDEBase.Parabolic.HeatDuhamelForcing`: the forcing on `ℝⁿ × [0, T]`, items 1 to 3
and the representation `w = S(t) g + v` of item 4.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-! ### The forcing on `ℝⁿ × [0, T]` -/

/-- The hypotheses on the forcing `f` on `ℝⁿ × [0, T]`: continuous and bounded by `M`, of class
`C¹` in `x`, with `D_x f` continuous and bounded by `L`. -/
structure IsDuhamelForcingOn {n : ℕ} (T : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M L : ℝ) :
    Prop where
  cont : ContinuousOn f (Set.univ ×ˢ Icc 0 T)
  bound : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (0 : ℝ) T, ‖f p‖ ≤ M
  smooth : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y => f (y, s))
  dcont : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fun y => f (y, p.2)) p.1)
    (Set.univ ×ˢ Icc 0 T)
  dbound : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (0 : ℝ) T,
    ‖fderiv ℝ (fun y => f (y, p.2)) p.1‖ ≤ L

/-- Clamping time into `[0, T]`. -/
def clampTime (T s : ℝ) : ℝ := max 0 (min s T)

theorem clampTime_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : clampTime T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampTime_of_mem {T s : ℝ} (hs : s ∈ Icc 0 T) : clampTime T s = s := by
  unfold clampTime
  rw [min_eq_left hs.2, max_eq_right hs.1]

theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) := by
  unfold clampTime
  fun_prop

theorem IsDuhamelForcingOn.clamp {n : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {M L : ℝ} (hT : 0 ≤ T) (hf : IsDuhamelForcingOn T f M L) :
    IsDuhamelForcing (fun p => f (p.1, clampTime T p.2)) M L := by
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, clampTime T p.2)) :=
    continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd)
  have hmem : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      (p.1, clampTime T p.2) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (0 : ℝ) T :=
    fun p => ⟨trivial, clampTime_mem hT p.2⟩
  exact
    { cont := hf.cont.comp_continuous hmap hmem
      bound := fun p => hf.bound _ (hmem p)
      smooth := fun s => hf.smooth _ (clampTime_mem hT s)
      dcont := hf.dcont.comp_continuous hmap hmem
      dbound := fun p => hf.dbound _ (hmem p) }

theorem heatDuhamelBounded_clamp {n : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    heatDuhamelBounded ε f x t =
      heatDuhamelBounded ε (fun p => f (p.1, clampTime T p.2)) x t := by
  unfold heatDuhamelBounded
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le ht.1] at hs
  show heatCauchy (fun y => f (y, s)) x (ε * (t - s)) =
    heatCauchy (fun y => f (y, clampTime T s)) x (ε * (t - s))
  rw [clampTime_of_mem ⟨hs.1, hs.2.trans ht.2⟩]

theorem contDiffOn_Ioi_of_deriv_continuousOn {g : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ g t)
    (hc : ContinuousOn (deriv g) (Ioi 0)) : ContDiffOn ℝ 1 g (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, contDiffOn_zero.mpr hc⟩

/-! ### Items 1 to 3 on `ℝⁿ × [0, T]` -/

/-- **Item 1.** `v` is continuous on `ℝⁿ × [0, T]`, `v(·, 0) = 0`, and
`|v(x, t)| ≤ t sup |f|`.
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, label
`Lec7-Cvarepsilon` (the viscous equation), `chapter1-HJ.tex` lines 1262–1293, where the book takes
the solution from the literature and proves nothing of this; the model is Evans §2.3.1, Theorem 2.
-/
theorem heatDuhamelBounded_item1 {n : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcingOn T f M L) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamelBounded ε f p.1 p.2)
        (Set.univ ×ˢ Icc 0 T) ∧
      (∀ x, heatDuhamelBounded ε f x 0 = 0) ∧
      ∀ x, ∀ t ∈ Icc 0 T, |heatDuhamelBounded ε f x t| ≤ t * M := by
  have hc := hf.clamp hT
  refine ⟨?_, fun x => by simp [heatDuhamelBounded], fun x t ht => ?_⟩
  · refine ((continuousOn_heatDuhamelBounded hε hc.cont hc.bound).mono
      (prod_mono subset_rfl Icc_subset_Ici_self)).congr (fun p hp => ?_)
    exact heatDuhamelBounded_clamp ε f hp.2 p.1
  · rw [heatDuhamelBounded_clamp ε f ht x, ← Real.norm_eq_abs]
    exact norm_heatDuhamelBounded_le hε hc.cont hc.bound x ht.1

theorem heatDuhamelBounded_fun_eq {n : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun x => heatDuhamelBounded ε f x t) =
      fun x => heatDuhamelBounded ε (fun p => f (p.1, clampTime T p.2)) x t :=
  funext fun x => heatDuhamelBounded_clamp ε f ht x

/-- **Item 2.** For `t ∈ (0, T]`, `v(·, t)` is `C²`, with the stated bounds, and its first and
second derivatives are continuous on `ℝⁿ × (0, T]`. The constant is `2 c₁ (t / ε)^{1/2}` with
`c₁ = 2^{n/2}`, as in `heatCauchy_fderiv_norm_le`.
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, label
`Lec7-Cvarepsilon` (the viscous equation), `chapter1-HJ.tex` lines 1262–1293, where the book takes
the solution from the literature and proves nothing of this; the model is Evans §2.3.1, Theorem 2.
-/
theorem heatDuhamelBounded_item2 {n : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcingOn T f M L) :
    (∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => heatDuhamelBounded ε f x t)) ∧
      (∀ x, ∀ t ∈ Ioc 0 T, ‖fderiv ℝ (fun z => heatDuhamelBounded ε f z t) x‖ ≤
        2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M) ∧
      (∀ x, ∀ t ∈ Ioc 0 T, ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) x‖ ≤
        2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L) ∧
      (∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fun y => heatDuhamelBounded ε f y p.2) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T)) ∧
      (∀ i j : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y p.2)) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (Set.univ ×ˢ Ioc 0 T)) := by
  have hc := hf.clamp hT
  have hIcc : ∀ t ∈ Ioc 0 T, t ∈ Icc 0 T := fun t ht => ⟨ht.1.le, ht.2⟩
  refine ⟨fun t ht => ?_, fun x t ht => ?_, fun x t ht => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [heatDuhamelBounded_fun_eq ε f (hIcc t ht)]
    exact contDiff_two_heatDuhamelBounded hε hc ht.1
  · rw [heatDuhamelBounded_fun_eq ε f (hIcc t ht)]
    exact norm_fderiv_heatDuhamelBounded_le hε hc x ht.1
  · rw [heatDuhamelBounded_fun_eq ε f (hIcc t ht)]
    exact norm_fderiv_fderiv_heatDuhamelBounded_le hε hc x ht.1
  · refine ((continuousOn_fderiv_apply_heatDuhamelBounded hε hc
      (EuclideanSpace.single i 1)).mono (prod_mono subset_rfl Ioc_subset_Ioi_self)).congr
      (fun p hp => ?_)
    rw [heatDuhamelBounded_fun_eq ε f (hIcc p.2 hp.2)]
  · refine ((continuousOn_fderiv_fderiv_apply_heatDuhamelBounded hε hc
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).mono
      (prod_mono subset_rfl Ioc_subset_Ioi_self)).congr (fun p hp => ?_)
    rw [heatDuhamelBounded_fun_eq ε f (hIcc p.2 hp.2)]

/-- **Item 3.** `v` has the regularity of `IsHeatRegular T`, and (next theorem) solves
`v_t - ε Δv = f` on `ℝⁿ × (0, T)`.
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, label
`Lec7-Cvarepsilon` (the viscous equation), `chapter1-HJ.tex` lines 1262–1293, where the book takes
the solution from the literature and proves nothing of this; the model is Evans §2.3.1, Theorem 2.
-/
theorem heatDuhamelBounded_isHeatRegular {n : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcingOn T f M L) :
    IsHeatRegular T (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamelBounded ε f p.1 p.2) := by
  have hc := hf.clamp hT
  have hIcc : ∀ t ∈ Ioc 0 T, t ∈ Icc 0 T := fun t ht => ⟨ht.1.le, ht.2⟩
  obtain ⟨-, h2, -, h4, h5⟩ := heatDuhamelBounded_item2 hε hT hf
  have hder : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun τ => heatDuhamelBounded ε (fun p => f (p.1, clampTime T p.2)) x τ)
        (f (x, clampTime T t) + ε * heatDuhamelBoundedLap ε
          (fun p => f (p.1, clampTime T p.2)) x t) t :=
    fun x t ht => hasDerivAt_heatDuhamelBounded_time hε hc x ht
  have hwc : ∀ x : EuclideanSpace ℝ (Fin n), ContinuousOn (fun t =>
      f (x, clampTime T t) + ε * heatDuhamelBoundedLap ε
        (fun p => f (p.1, clampTime T p.2)) x t) (Ioi 0) := by
    intro x
    have hlapc := continuousOn_heatDuhamelBoundedLap_x hε hc x
    exact (hc.cont.comp (continuous_const.prodMk continuous_id)).continuousOn.add
      (continuousOn_const.mul hlapc)
  refine ⟨fun t ht => ?_, fun x => ?_, fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · have := (heatDuhamelBounded_item2 hε hT hf).1 t ht
    exact this
  · have hcd : ContDiffOn ℝ 1 (fun τ => heatDuhamelBounded ε
        (fun p => f (p.1, clampTime T p.2)) x τ) (Ioi 0) := by
      refine contDiffOn_Ioi_of_deriv_continuousOn (fun t ht => (hder x t ht).differentiableAt) ?_
      exact (hwc x).congr (fun t ht => (hder x t ht).deriv)
    refine (hcd.mono Ioc_subset_Ioi_self).congr (fun t ht => ?_)
    exact heatDuhamelBounded_clamp ε f (hIcc t ht) x
  · exact h4 i
  · exact h5 i j
  · have hlap := continuousOn_heatDuhamelBoundedLap_joint hε hc
    have hw : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        f (p.1, clampTime T p.2) + ε * heatDuhamelBoundedLap ε
          (fun p => f (p.1, clampTime T p.2)) p.1 p.2) (Set.univ ×ˢ Ioi 0) :=
      hc.cont.continuousOn.add (continuousOn_const.mul hlap)
    refine (hw.mono (prod_mono subset_rfl Ioc_subset_Ioi_self)).congr (fun p hp => ?_)
    calc derivWithin (fun s => heatDuhamelBounded ε f p.1 s) (Ioc 0 T) p.2
        = derivWithin (fun s => heatDuhamelBounded ε (fun p => f (p.1, clampTime T p.2)) p.1 s)
            (Ioc 0 T) p.2 :=
          derivWithin_congr (fun s hs => heatDuhamelBounded_clamp ε f (hIcc s hs) p.1)
            (heatDuhamelBounded_clamp ε f (hIcc p.2 hp.2) p.1)
      _ = _ := ((hder p.1 p.2 hp.2.1).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Ioc 0 T p.2 hp.2)
  · exact (heatDuhamelBounded_item1 hε hT hf).1

/-- **Item 3.** `v_t - ε Δv = f` on `ℝⁿ × (0, T)`.
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, label
`Lec7-Cvarepsilon` (the viscous equation), `chapter1-HJ.tex` lines 1262–1293, where the book takes
the solution from the literature and proves nothing of this; the model is Evans §2.3.1, Theorem 2.
-/
theorem heatDuhamelBounded_pde_on {n : ℕ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcingOn T f M L) :
    ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioo (0 : ℝ) T,
      deriv (fun s => heatDuhamelBounded ε f p.1 s) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y p.2)) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p := by
  have hc := hf.clamp hT
  rintro ⟨x, t⟩ ⟨-, ht⟩
  have ht : t ∈ Ioo 0 T := ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hev : (fun s => heatDuhamelBounded ε f x s) =ᶠ[𝓝 t]
      fun s => heatDuhamelBounded ε (fun p => f (p.1, clampTime T p.2)) x s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact heatDuhamelBounded_clamp ε f ⟨hs.1.le, hs.2.le⟩ x
  have key := heatDuhamelBounded_pde hε hc x ht.1
  rw [clampTime_of_mem ht'] at key
  show deriv (fun s => heatDuhamelBounded ε f x s) t -
    ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f (x, t)
  rw [hev.deriv_eq, heatDuhamelBounded_fun_eq ε f ht']
  exact key

/-! ### Item 4: the representation `w = S(t) g + v` -/

/-- A function which is `C²` on `t > 0` and continuous up to `t = 0` has the regularity of
`IsHeatRegular`. -/
theorem isHeatRegular_of_contDiffOn {n : ℕ} {T : ℝ} {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F {p | 0 < p.2}) (hcont : ContinuousOn F (Set.univ ×ˢ Icc 0 T)) :
    IsHeatRegular T F := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hF1 : ContDiffOn ℝ 1 F {p | 0 < p.2} := hF.of_le (by norm_num)
  have hdF : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 < q.2 → DifferentiableAt ℝ F q := fun q hq =>
    (hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hG : ContDiffOn ℝ 1 (fderiv ℝ F) {p | 0 < p.2} := hF.fderiv_of_isOpen hU (by norm_num)
  have hdG : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 < q.2 →
      DifferentiableAt ℝ (fderiv ℝ F) q := fun q hq =>
    (hG.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero
  have hFc : ContinuousOn (fderiv ℝ F) {p | 0 < p.2} :=
    hF.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hGc : ContinuousOn (fderiv ℝ (fderiv ℝ F)) {p | 0 < p.2} :=
    hG.continuousOn_fderiv_of_isOpen hU le_rfl
  have hpart : ∀ (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ), 0 < θ →
      HasFDerivAt (fun y => F (y, θ))
        ((fderiv ℝ F (x, θ)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) x :=
    fun x θ hθ => (hdF (x, θ) hθ).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x θ)
  have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioc (0 : ℝ) T ⊆
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := fun p hp => hp.2.1
  refine ⟨fun t ht => ?_, fun x => ?_, fun i => ?_, fun i j => ?_, ?_, hcont⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact ContDiffAt.comp (g := F) (f := fun y : EuclideanSpace ℝ (Fin n) => (y, t)) x
      (hF.contDiffAt (hU.mem_nhds (show 0 < ((x, t) : EuclideanSpace ℝ (Fin n) × ℝ).2 from ht.1)))
      (contDiff_id.prodMk contDiff_const).contDiffAt
  · exact hF1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht => ht.1)
  · have : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ F p (EuclideanSpace.single i 1, 0)) {p | 0 < p.2} :=
      hFc.clm_apply continuousOn_const
    refine (this.mono hsub).congr (fun p hp => ?_)
    rw [(hpart p.1 p.2 hp.2.1).fderiv]
    simp
  · have this : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fderiv ℝ F) p (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0))
        {p | 0 < p.2} := (hGc.clm_apply continuousOn_const).clm_apply continuousOn_const
    refine (this.mono hsub).congr (fun p hp => ?_)
    have hθ : 0 < p.2 := hp.2.1
    have hderiv2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => fderiv ℝ F (y, p.2))
        ((fderiv ℝ (fderiv ℝ F) (p.1, p.2)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p.1 :=
      (hdG (p.1, p.2) hθ).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
    have hfd : fderiv ℝ (fun y => F (y, p.2)) =
        fun y => (fderiv ℝ F (y, p.2)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
            ℝ) :=
      funext fun y => (hpart y p.2 hθ).fderiv
    have hF'd : DifferentiableAt ℝ (fderiv ℝ (fun y => F (y, p.2))) p.1 := by
      rw [hfd]
      exact hderiv2.differentiableAt.clm_comp (differentiableAt_const _)
    rw [fderiv_apply_aux hF'd (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
    have h4 : (fun z => fderiv ℝ (fun y => F (y, p.2)) z (EuclideanSpace.single j 1)) =
        fun z => fderiv ℝ F (z, p.2) (EuclideanSpace.single j 1, 0) :=
      funext fun z => by rw [(hpart z p.2 hθ).fderiv]; simp
    rw [h4, (hderiv2.clm_apply (hasFDerivAt_const ((EuclideanSpace.single j 1, 0) :
      EuclideanSpace ℝ (Fin n) × ℝ) p.1)).fderiv]
    simp
  · have this : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ F p ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) {p | 0 < p.2} :=
      hFc.clm_apply continuousOn_const
    refine (this.mono hsub).congr (fun p hp => ?_)
    have hd : HasDerivAt (fun s : ℝ => F (p.1, s)) (fderiv ℝ F p ((0 : EuclideanSpace ℝ (Fin n)),
        (1 : ℝ))) p.2 :=
      (hdF p hp.2.1).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T p.2 hp.2)

theorem fderiv_fderiv_add {n : ℕ} {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y => a y + b y)) x =
      fderiv ℝ (fderiv ℝ a) x + fderiv ℝ (fderiv ℝ b) x := by
  have hfun : fderiv ℝ (fun y => a y + b y) = fun y => fderiv ℝ a y + fderiv ℝ b y :=
    funext fun y => fderiv_fun_add ((ha.differentiable (by norm_num)) y)
      ((hb.differentiable (by norm_num)) y)
  rw [hfun]
  exact fderiv_fun_add (((ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x)
    (((hb.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x)

theorem IsHeatRegular.add {n : ℕ} {T : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h₁ : IsHeatRegular T u₁) (h₂ : IsHeatRegular T u₂) :
    IsHeatRegular T (fun p => u₁ p + u₂ p) := by
  have d1 : ∀ t ∈ Ioc (0 : ℝ) T, ∀ y, DifferentiableAt ℝ (fun y => u₁ (y, t)) y :=
    fun t ht y => ((h₁.x_smooth t ht).differentiable (by norm_num)) y
  have d2 : ∀ t ∈ Ioc (0 : ℝ) T, ∀ y, DifferentiableAt ℝ (fun y => u₂ (y, t)) y :=
    fun t ht y => ((h₂.x_smooth t ht).differentiable (by norm_num)) y
  refine ⟨fun t ht => (h₁.x_smooth t ht).add (h₂.x_smooth t ht),
    fun x => (h₁.t_smooth x).add (h₂.t_smooth x), fun i => ?_, fun i j => ?_, ?_,
    h₁.cont.add h₂.cont⟩
  · refine ((h₁.dx_cont i).add (h₂.dx_cont i)).congr (fun p hp => ?_)
    show fderiv ℝ (fun y => u₁ (y, p.2) + u₂ (y, p.2)) p.1 (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_add (d1 p.2 hp.2 p.1) (d2 p.2 hp.2 p.1)]
    rfl
  · refine ((h₁.dxx_cont i j).add (h₂.dxx_cont i j)).congr (fun p hp => ?_)
    show fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2) + u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = _
    rw [fderiv_fderiv_add (h₁.x_smooth p.2 hp.2) (h₂.x_smooth p.2 hp.2) p.1]
    rfl
  · refine ((h₁.dt_cont).add (h₂.dt_cont)).congr (fun p hp => ?_)
    have e1 : DifferentiableWithinAt ℝ (fun s => u₁ (p.1, s)) (Ioc 0 T) p.2 :=
      ((h₁.t_smooth p.1).differentiableOn (by norm_num)) _ hp.2
    have e2 : DifferentiableWithinAt ℝ (fun s => u₂ (p.1, s)) (Ioc 0 T) p.2 :=
      ((h₂.t_smooth p.1).differentiableOn (by norm_num)) _ hp.2
    show derivWithin (fun s => u₁ (p.1, s) + u₂ (p.1, s)) (Ioc 0 T) p.2 = _
    rw [derivWithin_fun_add e1 e2]
    rfl

/-- The heat semigroup `S(t) g = heatCauchy g · (ε t)`, extended by `g` at `t = 0`. -/
def heatSemigroupExt {n : ℕ} (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  if p.2 = 0 then g p.1 else heatCauchy g p.1 (ε * p.2)

theorem heatSemigroupExt_of_pos {n : ℕ} (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatSemigroupExt ε g (x, t) = heatCauchy g x (ε * t) := by
  simp [heatSemigroupExt, ht.ne']

theorem contDiffOn_heatSemigroupExt {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {Bg : ℝ} (hBg : ∀ y, ‖g y‖ ≤ Bg) :
    ContDiffOn ℝ 2 (heatSemigroupExt ε g) {p | 0 < p.2} := by
  have hS := (heatCauchy_contDiffOn hg (memLp_top_of_bounded hg hBg)).of_le
    (show (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by
      simp)
  have hcomp : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 (ε * p.2))
      {p | 0 < p.2} :=
    hS.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun p hp => mul_pos hε hp)
  refine hcomp.congr (fun p hp => ?_)
  have : 0 < p.2 := hp
  simp [heatSemigroupExt, this.ne']

theorem continuousOn_heatSemigroupExt {n : ℕ} {ε T : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {Bg : ℝ} (hBg : ∀ y, ‖g y‖ ≤ Bg) :
    ContinuousOn (heatSemigroupExt ε g) (Set.univ ×ˢ Icc 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht0, htT⟩
  rcases (show (0 : ℝ) ≤ t₀ from ht0).eq_or_lt with h0 | hpos
  · have h0' : t₀ = 0 := h0.symm
    subst h0'
    have hgt := heatCauchy_tendsto hg (memLp_top_of_bounded hg hBg) x₀
    have hA : Tendsto (heatSemigroupExt ε g)
        (𝓝[(Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioc (0 : ℝ) T] (x₀, 0)) (𝓝 (g x₀)) := by
      have hmap : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, ε * p.2))
          (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0))
          (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, ε * p.2))
              (𝓝 (x₀, (0 : ℝ))) (𝓝 (x₀, ε * 0)) :=
            (continuous_fst.prodMk (continuous_const.mul continuous_snd)).tendsto _
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact mul_pos hε hp
      have h1 := (hgt.comp hmap).mono_left
        (nhdsWithin_mono _ (fun p hp => hp.2.1 :
          (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioc (0 : ℝ) T ⊆
            {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}))
      refine Tendsto.congr' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq2 : 0 < q.2 := hq.2.1
      simp [heatSemigroupExt, hq2.ne']
    have hB : Tendsto (heatSemigroupExt ε g)
        (𝓝[(Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({0} : Set ℝ)] (x₀, 0))
        (𝓝 (g x₀)) := by
      have : Tendsto (fun q : EuclideanSpace ℝ (Fin n) × ℝ => g q.1) (𝓝 (x₀, (0 : ℝ)))
          (𝓝 (g x₀)) := (hg.comp continuous_fst).tendsto _
      refine Tendsto.congr' ?_ (this.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq2 : q.2 = 0 := hq.2
      simp [heatSemigroupExt, hq2]
    have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (0 : ℝ) T ⊆
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({0} : Set ℝ)) ∪
          ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioc (0 : ℝ) T) := by
      rintro ⟨x, t⟩ ⟨-, h1, h2⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inl ⟨trivial, h.symm⟩
      · exact Or.inr ⟨trivial, h, h2⟩
    have hval : heatSemigroupExt ε g (x₀, 0) = g x₀ := by simp [heatSemigroupExt]
    show Tendsto _ _ (𝓝 (heatSemigroupExt ε g (x₀, 0)))
    rw [hval]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsub)
    rw [nhdsWithin_union]
    exact hB.sup hA
  · have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
      isOpen_lt continuous_const continuous_snd
    exact ((contDiffOn_heatSemigroupExt hε hg hBg).continuousOn.continuousAt
      (hU.mem_nhds (show 0 < ((x₀, t₀) : EuclideanSpace ℝ (Fin n) × ℝ).2 from
          hpos))).continuousWithinAt

theorem heatSemigroupExt_pde {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {Bg : ℝ} (hBg : ∀ y, ‖g y‖ ≤ Bg)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatSemigroupExt ε g (x, s)) t -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε g (y, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have hgb := memLp_top_of_bounded hg hBg
  have hθ : 0 < ε * t := mul_pos hε ht
  have hheat := heatCauchy_heat_eq hg hgb x hθ
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hdiff0 : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2) (x, ε * t) :=
    ((heatCauchy_contDiffOn hg hgb).contDiffAt (hopen.mem_nhds hθ)).differentiableAt
      (by simp)
  have hdiff : DifferentiableAt ℝ (fun θ => heatCauchy g x θ) (ε * t) :=
    hdiff0.comp (ε * t) (f := fun θ : ℝ => (x, θ))
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hder : HasDerivAt (fun s => heatCauchy g x (ε * s))
      (deriv (fun θ => heatCauchy g x θ) (ε * t) * (ε * 1)) t :=
    hdiff.hasDerivAt.comp t ((hasDerivAt_id t).const_mul ε)
  have hev : (fun s => heatSemigroupExt ε g (x, s)) =ᶠ[𝓝 t] fun s => heatCauchy g x (ε * s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact heatSemigroupExt_of_pos ε g x hs
  have hfun : (fun y => heatSemigroupExt ε g (y, t)) = fun y => heatCauchy g y (ε * t) :=
    funext fun y => heatSemigroupExt_of_pos ε g y ht
  have h1 : deriv (fun θ => heatCauchy g x θ) (ε * t) =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y (ε * t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by linarith [hheat]
  rw [hev.deriv_eq, hder.deriv, hfun, h1]
  ring

/-- The candidate `S(t) g + v` for the solution, with `S(0) g = g`. -/
def heatSemigroupDuhamel {n : ℕ} (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  heatSemigroupExt ε g p + heatDuhamelBounded ε f p.1 p.2

/-- **Item 4.** A bounded classical solution `w` of `w_t - ε Δw = f` on `ℝⁿ × (0, T)` with
`w(·, 0) = g` is `S(t) g + v` for `t ∈ (0, T]`, where `g` is continuous and bounded (uniform
continuity of `g` is not needed, because `heatCauchy_tendsto` gives the joint limit at `t = 0`).
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, label
`Lec7-Cvarepsilon` (the viscous equation), `chapter1-HJ.tex` lines 1262–1293, where the book takes
the solution from the literature and proves nothing of this; the model is Evans §2.3.1, Theorem 2.
-/
theorem heat_viscous_duhamel_representation {n : ℕ} (hn : 0 < n) {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 < T) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcingOn T f M L) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {Bg : ℝ} (hBg : ∀ y, ‖g y‖ ≤ Bg) {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw : IsHeatRegular T w)
    (hpde : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioo (0 : ℝ) T,
      deriv (fun s => w (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p)
    (hinit : ∀ x, w (x, 0) = g x) {B : ℝ} (hB : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |w (x, t)| ≤ B) :
    ∀ x, ∀ t ∈ Ioc (0 : ℝ) T, w (x, t) = heatCauchy g x (ε * t) + heatDuhamelBounded ε f x t := by
  have hv := heatDuhamelBounded_isHeatRegular hε hT.le hf
  have hS := isHeatRegular_of_contDiffOn (contDiffOn_heatSemigroupExt hε hg hBg)
    (continuousOn_heatSemigroupExt (T := T) hε hg hBg)
  have hu₂ : IsHeatRegular T (heatSemigroupDuhamel ε g f) := hS.add hv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf.bound (0, 0) ⟨trivial, le_rfl, hT.le⟩)
  have hpde₂ : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioo (0 : ℝ) T,
      deriv (fun s => heatSemigroupDuhamel ε g f (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatSemigroupDuhamel ε g f (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht : t ∈ Ioo 0 T := ht
    have hS1 : DifferentiableAt ℝ (fun s => heatSemigroupExt ε g (x, s)) t :=
      ((hS.t_smooth x).differentiableOn (by norm_num)).differentiableAt
        (Ioc_mem_nhds ht.1 ht.2)
    have hv1 : DifferentiableAt ℝ (fun s => heatDuhamelBounded ε f x s) t :=
      ((hv.t_smooth x).differentiableOn (by norm_num)).differentiableAt
        (Ioc_mem_nhds ht.1 ht.2)
    have hS2 : ContDiff ℝ 2 (fun y => heatSemigroupExt ε g (y, t)) :=
      hS.x_smooth t ⟨ht.1, ht.2.le⟩
    have hv2 : ContDiff ℝ 2 (fun y => heatDuhamelBounded ε f y t) :=
      hv.x_smooth t ⟨ht.1, ht.2.le⟩
    have h1 := heatSemigroupExt_pde hε hg hBg x ht.1
    have h2 : deriv (fun s => heatDuhamelBounded ε f x s) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f (x, t) :=
      heatDuhamelBounded_pde_on hε hT.le hf (x, t) ⟨trivial, ht⟩
    have e1 : deriv (fun s => heatSemigroupDuhamel ε g f (x, s)) t =
        deriv (fun s => heatSemigroupExt ε g (x, s)) t +
          deriv (fun s => heatDuhamelBounded ε f x s) t :=
      deriv_fun_add hS1 hv1
    have e2 : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatSemigroupDuhamel ε g f (y, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε g (y, t))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := fun i j => by
      have := fderiv_fderiv_add hS2 hv2 x
      show fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε g (y, t) +
        heatDuhamelBounded ε f y t)) x _ _ = _
      rw [this]
      rfl
    simp only [e2, Finset.sum_add_distrib]
    show deriv (fun s => heatSemigroupDuhamel ε g f (x, s)) t - _ = f (x, t)
    rw [e1]
    linarith [h1, h2]
  have hB₂ : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |heatSemigroupDuhamel ε g f (x, t)| ≤ Bg + T * M := by
    intro x t ht
    have h1 : |heatSemigroupExt ε g (x, t)| ≤ Bg := by
      rcases ht.1.eq_or_lt with h | h
      · have : heatSemigroupExt ε g (x, t) = g x := by simp [heatSemigroupExt, ← h]
        rw [this, ← Real.norm_eq_abs]
        exact hBg x
      · rw [heatSemigroupExt_of_pos ε g x h, ← Real.norm_eq_abs]
        exact heatCauchy_norm_le hg hBg x (mul_pos hε h)
    have h2 := (heatDuhamelBounded_item1 hε hT.le hf).2.2 x t ht
    have h3 : t * M ≤ T * M := mul_le_mul_of_nonneg_right ht.2 hM0
    calc |heatSemigroupDuhamel ε g f (x, t)| ≤
        |heatSemigroupExt ε g (x, t)| + |heatDuhamelBounded ε f x t| := abs_add_le _ _
      _ ≤ Bg + T * M := by linarith
  have hinit₂ : ∀ x, w (x, 0) = heatSemigroupDuhamel ε g f (x, 0) := fun x => by
    simp [heatSemigroupDuhamel, heatSemigroupExt, heatDuhamelBounded, hinit x]
  have key := heat_viscous_uniqueness hn hε hT hf.cont hw hu₂ hpde hpde₂ hinit₂
    (B := max B (Bg + T * M)) (fun x t ht => (hB x t ht).trans (le_max_left _ _))
    (fun x t ht => (hB₂ x t ht).trans (le_max_right _ _))
  intro x t ht
  have := key (x, t) ⟨trivial, ht.1.le, ht.2⟩
  rw [this]
  simp [heatSemigroupDuhamel, heatSemigroupExt, ht.1.ne']

end PDEBase.Parabolic
end
