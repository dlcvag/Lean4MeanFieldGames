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
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.HeatKernelDerivativeMoments
import PDEBase.Parabolic.HeatPotentialsHolder

/-!
# Parabolic Hölder regularity of the Hessian of the Duhamel heat potential

This module proves spatial, temporal, and parabolic `α`-Hölder continuity (`0 < α < 1`) for the
spatial Hessian `D²_x (heatDuhamel f)` under `IsHolderForcingOn T α f M H` (without requiring
time continuity of `f`), the fourth-order time-derivative bound for `D²_x (heatCauchy g)`, and the
endpoint time-derivative PDE (`HasDerivWithinAt` on `Icc 0 T`) for `heatDuhamel` and
`heatSemigroupExt`.

Sources:
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type* (`Lad`), Chapter IV.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
  (`GilTru`), Section 4.3 (Lemma 4.4, Theorem 4.6, pp. 57–60) as the elliptic model.
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`),
  Section 2.3.1 (pp. 45–50).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-! ### Private integration, Hölder, and Fréchet-derivative helpers -/

private lemma ae_mem_Ioo_of_Ioc' (a t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc a t)), s ∈ Ioo a t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [show ∀ᵐ s ∂volume, s ≠ t by simp [ae_iff] ] with s hne hs
  exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩

private lemma isHolderForcingOn_cont_slice {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun y => f y s) :=
  (hf.holder s hs).continuous hα

private lemma holderOnWith_of_dist_le' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {u : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r u s := fun x hx y hy => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma holderWith_of_dist_le' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {u : X → Y}
    (h : ∀ x y : X, dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r u :=
  holderOnWith_univ.mp (holderOnWith_of_dist_le' fun x _ y _ => h x y)

private lemma intervalIntegrable_const_mul_sub_rpow_ab' {C a b t p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ => C * (t - s) ^ p) volume a b := by
  simpa only [sub_sub_cancel] using (((intervalIntegral.intervalIntegrable_rpow'
    (a := t - b) (b := t - a) hp).const_mul C).comp_sub_left t).symm

private lemma intervalIntegrable_const_mul_sub_rpow' {C t a p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ => C * (t - s) ^ p) volume a t :=
  intervalIntegrable_const_mul_sub_rpow_ab' hp

private lemma intervalIntegral_const_mul_sub_rpow_eq' {A p t a b : ℝ} (hp : -1 < p) :
    ∫ s in a..b, A * (t - s) ^ p = (A / (p + 1)) * ((t - a) ^ (p + 1) - (t - b) ^ (p + 1)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ p) t,
    integral_rpow (Or.inl hp)]; ring

private lemma single_norm_le_one'' {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  rw [norm_eq_sqrt_real_inner]; simp

private lemma intervalIntegrable_fderiv_fderiv_heatCauchy_slice' {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s =>
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x) volume 0 t := by
  have : (0 : ℝ) < α := hα
  let L₁ := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun w => (innerSL ℝ w).smulRight (innerSL ℝ w)
  let hk : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => heatKernel n (x - p.1) (t - p.2)
  have hkm : Measurable hk := by dsimp only [hk]; unfold heatKernel; fun_prop
  let a : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p => (-(hk p / (2 * (t - p.2)))) * f p.1 p.2
  let b : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p => (hk p / (4 * (t - p.2) ^ 2)) * f p.1 p.2
  have ha_meas : Measurable a := ((hkm.div (by fun_prop)).neg).mul hf.meas
  have hb_meas : Measurable b := (hkm.div (by fun_prop)).mul hf.meas
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => L₁ (x - p.1)) :=
    L₁.continuous.comp (continuous_const.sub continuous_fst)
  have : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    secondCountableTopologyEither_of_left _ _
  have hL₂_sm :
      StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ => L₂ (x - p.1)) :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.comp₂
      hsub hsub).stronglyMeasurable
  have haesm : AEStronglyMeasurable (fun s : ℝ =>
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x)
      (volume.restrict (Ioc 0 t)) := by
    refine (((ha_meas.stronglyMeasurable.smul_const L₁).add
      (hb_meas.stronglyMeasurable.smul hL₂_sm)).integral_prod_left'
      (μ := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_Ioo_of_Ioc' 0 t] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    rw [fderiv_fderiv_heatCauchy_eq_integral (isHolderForcingOn_cont_slice hα hf hsT)
      (fun y => hf.bound y s hsT) x hτ]
    congr 1; ext y u v
    simp only [Pi.add_apply, Pi.smul_apply', fderiv_fderiv_heatKernel_eq (x - y) hτ, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, L₁, L₂, a, b, hk]; ring
  have hg_int := intervalIntegrable_const_mul_sub_rpow'
    (C := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)) (t := t) (a := 0)
    (p := (α : ℝ) / 2 - 1) (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0] at hg_int ⊢
  refine hg_int.mono' haesm ?_
  filter_upwards [ae_mem_Ioo_of_Ioc' 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
  exact norm_fderiv_fderiv_heatCauchy_le_holder
    (isHolderForcingOn_cont_slice hα hf hsT).aestronglyMeasurable
    (fun y => hf.bound y s hsT) (hf.holder s hsT) x (sub_pos.mpr hs.2)

private lemma norm_fderiv_fderiv_fderiv_eq_iteratedFDeriv_three {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z) x‖ = ‖iteratedFDeriv ℝ 3 u x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let e₂ : (E →L[ℝ] E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E [×2]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).symm.trans
      (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).symm
  have h2 : e₂ ∘ (fun z => fderiv ℝ (fderiv ℝ u) z) = iteratedFDeriv ℝ 2 u := by
    ext z m; exact (iteratedFDeriv_two_apply u z m).symm
  rw [← norm_iteratedFDeriv_one, ← e₂.norm_iteratedFDeriv_comp_left _ x 1, h2,
    norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]

/-! ### Higher-order time-derivative regularity of `D²_x (heatCauchy g)` -/

private def compInl1 (n : ℕ) :
    ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ _ _)

private def compInl2 (n : ℕ) :
    ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  let E := EuclideanSpace ℝ (Fin n)
  let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  LinearMap.mkContinuous
    { toFun := fun B => B.bilinearComp inl inl
      map_add' := fun _ _ => by ext v w; rfl
      map_smul' := fun _ _ => by ext v w; rfl }
    1 fun B => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
        fun w => ?_
      dsimp only [ContinuousLinearMap.bilinearComp_apply]
      have hv : ‖inl v‖ = ‖v‖ := by
        change ‖(v, (0 : ℝ))‖ = ‖v‖
        rw [Prod.norm_def, norm_zero, sup_eq_left.mpr (norm_nonneg v)]
      have hw : ‖inl w‖ = ‖w‖ := by
        change ‖(w, (0 : ℝ))‖ = ‖w‖
        rw [Prod.norm_def, norm_zero, sup_eq_left.mpr (norm_nonneg w)]
      exact (((B (inl v)).le_opNorm (inl w)).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm (inl v)) (norm_nonneg _))).trans_eq
        (by rw [hv, hw])

private lemma fderiv_fderiv_heatCauchy_eq_compInl2 {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x =
      compInl2 n (fderiv ℝ (fderiv ℝ fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        heatCauchy g p.1 p.2) (x, r)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u : E × ℝ → ℝ := fun p => heatCauchy g p.1 p.2
  have hcd := heatCauchy_contDiffOn hg (memLp_top_of_bounded hg hM)
  have hU : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hinl : ∀ z : E, HasFDerivAt (fun y : E => (y, r)) inl z := fun z =>
    (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const r z)
  have hslice : ∀ z : E,
      fderiv ℝ (fun y => heatCauchy g y r) z = compInl1 n (fderiv ℝ u (z, r)) :=
    fun z => by
      have hu_diff : DifferentiableAt ℝ u (z, r) :=
        ((hcd (z, r) hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
      change fderiv ℝ (u ∘ fun y => (y, r)) z = _
      rw [(hu_diff.hasFDerivAt.comp z (hinl z)).fderiv]; rfl
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, r) :=
    (((hcd (x, r) hr).contDiffAt (hU.mem_nhds hr)).of_le (m := (2 : ℕ∞))
      (by norm_num)).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero
  have hcomp := (compInl1 n |>.hasFDerivAt.comp (x, r) hfd_diff.hasFDerivAt).comp x (hinl x)
  have hfun : (⇑(compInl1 n) ∘ fderiv ℝ u) ∘ (fun z : E => (z, r)) =
      fderiv ℝ (fun y => heatCauchy g y r) := by
    ext z v; simp only [Function.comp_apply, hslice z]
  rw [← hfun, hcomp.fderiv]
  ext v w; rfl

private lemma compInl2_fderiv3_heatCauchy_apply {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    compInl2 n ((fderiv ℝ (fderiv ℝ (fderiv ℝ fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        heatCauchy g p.1 p.2)) (x, τ)) (0, 1)) v w =
      ∑ i : Fin n, iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x
        ![v, w, EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgb := memLp_top_of_bounded hg hM
  have hcd := heatCauchy_contDiffOn hg hgb
  let u : E × ℝ → ℝ := fun p => heatCauchy g p.1 p.2
  have hU : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hinl : ∀ z : E, HasFDerivAt (fun y : E => (y, τ)) inl z := fun z =>
    (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const τ z)
  let ev_w : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (w, 0)
  let ev_t : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let compEvW :
      ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (E × ℝ) ((E × ℝ) →L[ℝ] ℝ) ℝ ev_w
  let G_w : E × ℝ → ℝ := fun p => ev_w (fderiv ℝ u p)
  let H_t : E → ℝ := fun z => ev_t (fderiv ℝ u (z, τ))
  have hG_cd : ∀ z : E, ContDiffAt ℝ 3 G_w (z, τ) := fun z =>
    ev_w.contDiff.contDiffAt.comp (z, τ)
      ((((hcd (z, τ) hτ).contDiffAt (hU.mem_nhds hτ)).of_le (m := (4 : ℕ∞))
        (by norm_num)).fderiv_right (m := 3) (by norm_num))
  have hG_fd : ∀ p ∈ {q : E × ℝ | 0 < q.2},
      fderiv ℝ G_w p = ev_w.comp (fderiv ℝ (fderiv ℝ u) p) :=
    fun p hp => by
      have hp_fd : DifferentiableAt ℝ (fderiv ℝ u) p :=
        (((hcd p hp).contDiffAt (hU.mem_nhds hp)).of_le (m := (2 : ℕ∞))
          (by norm_num)).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero
      exact (ev_w.hasFDerivAt.comp p hp_fd.hasFDerivAt).fderiv
  have hfd2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (x, τ) :=
    ((((hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)).of_le (m := (3 : ℕ∞))
      (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) le_rfl |>.differentiableAt one_ne_zero
  have hG_fd2 : fderiv ℝ (fderiv ℝ G_w) (x, τ) =
      compEvW.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x, τ)) := by
    have hcomp := compEvW.hasFDerivAt.comp (x, τ) hfd2_diff.hasFDerivAt
    exact (hcomp.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hτ] with p hp; exact hG_fd p hp)).fderiv
  have hswap1 : compInl2 n ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x, τ)) (0, 1)) v w =
      fderiv ℝ (fderiv ℝ G_w) (x, τ) (v, 0) (0, 1) := by
    have hsymmG : IsSymmSndFDerivAt ℝ G_w (x, τ) :=
      ((hG_cd x).of_le (m := (2 : ℕ∞)) (by norm_num)).isSymmSndFDerivAt (by norm_num)
    rw [← hsymmG.eq (0, 1) (v, 0), hG_fd2]; rfl
  have hGt_eq_Ht : ∀ z : E, fderiv ℝ G_w (z, τ) (0, 1) = fderiv ℝ H_t z w := fun z => by
    have hu_top := (hcd (z, τ) hτ).contDiffAt (hU.mem_nhds hτ)
    have hsymmU : IsSymmSndFDerivAt ℝ u (z, τ) :=
      (hu_top.of_le (m := (2 : ℕ∞)) (by norm_num)).isSymmSndFDerivAt (by norm_num)
    have hfd_u : DifferentiableAt ℝ (fderiv ℝ u) (z, τ) :=
      ((hu_top.of_le (m := (2 : ℕ∞)) (by norm_num)).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    have hHt_fd : HasFDerivAt H_t ((ev_t.comp (fderiv ℝ (fderiv ℝ u) (z, τ))).comp inl) z := by
      simpa only [H_t, Function.comp_def] using
        (ev_t.hasFDerivAt.comp (z, τ) hfd_u.hasFDerivAt).comp z (hinl z)
    rw [hG_fd (z, τ) hτ, ContinuousLinearMap.comp_apply]
    dsimp only [ev_w]
    rw [ContinuousLinearMap.apply_apply, hsymmU.eq (0, 1) (w, 0), hHt_fd.fderiv]; rfl
  have hG_lhs : fderiv ℝ (fderiv ℝ G_w) (x, τ) (v, 0) (0, 1) =
      fderiv ℝ (fun z => fderiv ℝ H_t z w) x v := by
    have hG_fd_diff : DifferentiableAt ℝ (fderiv ℝ G_w) (x, τ) :=
      ((hG_cd x).of_le (m := (2 : ℕ∞)) (by norm_num)).fderiv_right
        (m := 1) le_rfl |>.differentiableAt one_ne_zero
    have hcomb := (ev_t.hasFDerivAt.comp (x, τ) hG_fd_diff.hasFDerivAt).comp x (hinl x)
    have hfun : (fun z => fderiv ℝ H_t z w) =
        ((ev_t ∘ fderiv ℝ G_w) ∘ fun z : E => (z, τ)) := by
      ext z; simp only [Function.comp_apply, ev_t, ContinuousLinearMap.apply_apply, hGt_eq_Ht z]
    rw [hfun, hcomb.fderiv]; rfl
  have hHt_formula : H_t = fun z => ∑ i : Fin n,
      iteratedFDeriv ℝ 2 (fun y => heatCauchy g y τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := funext fun z => by
    have hdiff_p : DifferentiableAt ℝ u (z, τ) :=
      ((hcd (z, τ) hτ).contDiffAt (hU.mem_nhds hτ)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => heatCauchy g z s) (fderiv ℝ u (z, τ) (0, 1)) τ :=
      hdiff_p.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ z).prodMk (hasDerivAt_id τ))
    change fderiv ℝ u (z, τ) (0, 1) = _
    rw [← h1.deriv, sub_eq_zero.mp (heatCauchy_heat_eq hg hgb z hτ)]
    exact Finset.sum_congr rfl fun i _ =>
      (iteratedFDeriv_two_apply (fun y => heatCauchy g y τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm
  have hhc : ∀ k : ℕ,
      Differentiable ℝ (iteratedFDeriv ℝ k (fun y => heatCauchy g y τ)) := fun k =>
    (heatCauchy_iteratedFDeriv_eq hg.aestronglyMeasurable hM hτ k).1
  have hHt_fderiv : ∀ z : E, fderiv ℝ H_t z w = ∑ i : Fin n,
      iteratedFDeriv ℝ 3 (fun y => heatCauchy g y τ) z
        ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1] := fun z => by
    have hterm : ∀ i : Fin n, HasFDerivAt (fun y =>
        iteratedFDeriv ℝ 2 (fun q => heatCauchy g q τ) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1])
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).comp
            (fderiv ℝ (iteratedFDeriv ℝ 2 (fun q => heatCauchy g q τ)) z)) z := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).hasFDerivAt.comp z
          ((hhc 2 z).hasFDerivAt)
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hfsum : H_t = ∑ i : Fin n, fun y => iteratedFDeriv ℝ 2 (fun q => heatCauchy g q τ) y
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
      rw [hHt_formula]; ext y; rw [Finset.sum_apply]
    rw [hfsum, hsum.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simpa [Fin.tail] using (iteratedFDeriv_succ_apply_left (𝕜 := ℝ)
        (f := fun q => heatCauchy g q τ) (x := z)
        ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm
  have hHt_fderiv2 : fderiv ℝ (fun z => fderiv ℝ H_t z w) x v = ∑ i : Fin n,
      iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x
        ![v, w, EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    have hterm : ∀ i : Fin n, HasFDerivAt (fun z =>
        iteratedFDeriv ℝ 3 (fun q => heatCauchy g q τ) z
          ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1])
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => E) ℝ
          ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]).comp
            (fderiv ℝ (iteratedFDeriv ℝ 3 (fun q => heatCauchy g q τ)) x)) x := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => E) ℝ
        ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]).hasFDerivAt.comp x
          ((hhc 3 x).hasFDerivAt)
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hfsum : (fun z => fderiv ℝ H_t z w) = ∑ i : Fin n, fun z =>
        iteratedFDeriv ℝ 3 (fun q => heatCauchy g q τ) z
          ![w, EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
      ext z; rw [hHt_fderiv, Finset.sum_apply]
    rw [hfsum, hsum.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simpa [Fin.tail] using (iteratedFDeriv_succ_apply_left (𝕜 := ℝ)
        (f := fun q => heatCauchy g q τ) (x := x)
        ![v, w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm
  rw [hswap1, hG_lhs, hHt_fderiv2]

/-- Time-derivative regularity and fourth-order spatial bound for `D²_x (heatCauchy g · r) x`.
For bounded continuous `g`, `r ↦ ∂_r (D²_x (heatCauchy g · r) x)` is continuous on `(0, ∞)`
and at every `τ > 0` satisfies
`‖∂_τ (D²_x (heatCauchy g · τ) x)‖ ≤ n * ‖D⁴_x (heatCauchy g · τ) x‖`. -/
theorem deriv_fderiv_fderiv_heatCauchy_time_props {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun r => deriv (fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z s)) x) r)
        (Ioi 0) ∧
      ∀ τ : ℝ, 0 < τ →
        DifferentiableAt ℝ (fun r => fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x) τ ∧
        ‖deriv (fun r => fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x) τ‖ ≤
          (n : ℝ) * ‖iteratedFDeriv ℝ 4 (fun z => heatCauchy g z τ) x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgb := memLp_top_of_bounded hg hM
  have hcd := heatCauchy_contDiffOn hg hgb
  let u : E × ℝ → ℝ := fun p => heatCauchy g p.1 p.2
  have hU : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hder : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun r => fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x)
        (compInl2 n ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x, τ)) (0, 1))) τ :=
    fun τ hτ => by
      have hu_top := (hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)
      have hfd2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (x, τ) :=
        ((hu_top.of_le (m := (3 : ℕ∞)) (by norm_num)).fderiv_right (m := 2)
          (by norm_num)).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero
      have hcurve :=
        ((compInl2 n).hasFDerivAt.comp (x, τ) hfd2_diff.hasFDerivAt).comp_hasDerivAt τ
          ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
      refine hcurve.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hτ] with r hr
      exact fderiv_fderiv_heatCauchy_eq_compInl2 hg hM x hr
  have hcont : ContinuousOn (fun r =>
      deriv (fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z s)) x) r) (Ioi 0) := by
    intro τ hτ; refine ContinuousAt.continuousWithinAt ?_
    have hu_top := (hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)
    have hu4 : ContDiffAt ℝ 4 u (x, τ) := hu_top.of_le (m := (4 : ℕ∞)) (by norm_num)
    have hfd3_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (x, τ) :=
      (((hu4.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).continuousAt
    have hc : ContinuousAt (fun r =>
        compInl2 n ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x, r)) (0, 1))) τ :=
      (compInl2 n).continuous.continuousAt.comp
        (((ContinuousLinearMap.apply ℝ _ ((0 : E), (1 : ℝ))).continuous.continuousAt.comp
          hfd3_cont).comp (continuousAt_const.prodMk continuousAt_id))
    refine hc.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with r hr
    exact (hder r hr).deriv.symm
  refine ⟨hcont, fun τ hτ => ⟨(hder τ hτ).differentiableAt, ?_⟩⟩
  rw [(hder τ hτ).deriv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [compInl2_fderiv3_heatCauchy_apply hg hM x hτ v w]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin n, ‖iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x
        ![v, w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]‖
      ≤ ∑ _i : Fin n,
          ‖iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x‖ * (‖v‖ * ‖w‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x)
          ![v, w, EuclideanSpace.single i 1, EuclideanSpace.single i 1]
        have hi1 := single_norm_le_one'' i
        have hprod : ∏ j : Fin 4, ‖(![v, w, EuclideanSpace.single i 1,
            EuclideanSpace.single i 1] : Fin 4 → _) j‖ ≤ ‖v‖ * ‖w‖ := by
          rw [Fin.prod_univ_four]
          calc ‖v‖ * ‖w‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
              ‖EuclideanSpace.single i (1 : ℝ)‖
              ≤ ‖v‖ * ‖w‖ * 1 * 1 := by gcongr
            _ = ‖v‖ * ‖w‖ := by ring
        exact hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ = (n : ℝ) * ‖iteratedFDeriv ℝ 4 (fun y => heatCauchy g y τ) x‖ *
          ‖v‖ * ‖w‖ := by
        simp [nsmul_eq_mul, mul_assoc]

/-! ### Duhamel Hessian: spatial, temporal, and parabolic Hölder continuity -/

/-- **Duhamel Hessian, spatial `α`-Hölder estimate (`0 < α < 1`):**
`‖D²_x w(x₁, t) - D²_x w(x₂, t)‖ ≤ C(n, α) H ‖x₁ - x₂‖^α` uniformly on
`[0, T]`, without assuming time continuity of `f`. -/
theorem norm_fderiv_fderiv_heatDuhamel_space_sub_le {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {M : ℝ} {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x₁ -
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x₂‖ ≤
      ((4 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ)) * (H : ℝ) *
        ‖x₁ - x₂‖ ^ (α : ℝ) := by
  have : (0 : ℝ) < α := hα0
  have : (α : ℝ) < 1 := hα1
  have hC2 := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have hC3 := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with hr0 | hr_pos
  · have hx : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp hr0.symm)
    subst hx
    simp [Real.zero_rpow (by positivity : (α : ℝ) ≠ 0)]
  let r : ℝ := ‖x₁ - x₂‖
  let K₁ :
      ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x₁
  let K₂ :
      ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x₂
  have hK₁ := intervalIntegrable_fderiv_fderiv_heatCauchy_slice' hα0 hf x₁ ht0 htT
  have hK₂ := intervalIntegrable_fderiv_fderiv_heatCauchy_slice' hα0 hf x₂ ht0 htT
  rw [(hasFDerivAt_fderiv_heatDuhamel_holder hα0 hf x₁ ht0 htT).fderiv,
    (hasFDerivAt_fderiv_heatDuhamel_holder hα0 hf x₂ ht0 htT).fderiv]
  change ‖(∫ s in (0 : ℝ)..t, K₁ s) - (∫ s in (0 : ℝ)..t, K₂ s)‖ ≤ _
  let m : ℝ := max 0 (t - r ^ 2)
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm_t : m ≤ t := max_le ht0 (by linarith [sq_nonneg r])
  have hsplit : (∫ s in (0 : ℝ)..t, K₁ s) - (∫ s in (0 : ℝ)..t, K₂ s) =
      (∫ s in m..t, K₁ s) - (∫ s in m..t, K₂ s) +
        (∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)) := by
    have h1 :
        ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ t → IntervalIntegrable K₁ volume u v :=
      fun hu hv hvt => hK₁.mono_set
        (Set.uIcc_of_le ht0 ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    have h2 :
        ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ t → IntervalIntegrable K₂ volume u v :=
      fun hu hv hvt => hK₂.mono_set
        (Set.uIcc_of_le ht0 ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (h1 le_rfl hm0 hm_t) (h1 hm0 hm_t le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (h2 le_rfl hm0 hm_t) (h2 hm0 hm_t le_rfl),
      intervalIntegral.integral_sub (h1 le_rfl hm0 hm_t) (h2 le_rfl hm0 hm_t)]
    abel
  let A₂ : ℝ := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)
  have hA₂ : 0 ≤ A₂ := mul_nonneg hC2 H.coe_nonneg
  have hrα : 0 ≤ r ^ (α : ℝ) := Real.rpow_nonneg hr_pos.le _
  have hnear : ∀ (x : EuclideanSpace ℝ (Fin n)),
      ‖∫ s in m..t,
          fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x‖ ≤
        (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) *
          (H : ℝ) * r ^ (α : ℝ) := fun x => by
    have hbd : ‖∫ s in m..t, fderiv ℝ (fderiv ℝ
        (fun z => heatCauchy (fun y => f y s) z (t - s))) x‖ ≤
        ∫ s in m..t, A₂ * (t - s) ^ ((α : ℝ) / 2 - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hm_t ?_
        (intervalIntegrable_const_mul_sub_rpow' (by linarith : (-1 : ℝ) < (α : ℝ) / 2 - 1))
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc' m t] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hm0.trans hs.1.le, hs.2.le.trans htT⟩
      exact norm_fderiv_fderiv_heatCauchy_le_holder
        (isHolderForcingOn_cont_slice hα0 hf hsT).aestronglyMeasurable
        (fun y => hf.bound y s hsT) (hf.holder s hsT) x (sub_pos.mpr hs.2)
    have h0r : (t - t) ^ ((α : ℝ) / 2) = 0 := by rw [sub_self, Real.zero_rpow (by positivity)]
    rw [intervalIntegral_const_mul_sub_rpow_eq' (by linarith : (-1 : ℝ) < (α : ℝ) / 2 - 1),
      show ((α : ℝ) / 2 - 1 + 1) = (α : ℝ) / 2 by ring, h0r, sub_zero] at hbd
    have htm_le : t - m ≤ r ^ 2 := by
      dsimp only [m]; linarith [le_max_right (0 : ℝ) (t - r ^ 2)]
    have hpow : (t - m) ^ ((α : ℝ) / 2) ≤ r ^ (α : ℝ) := by
      have h1 := Real.rpow_le_rpow
        (sub_nonneg.mpr hm_t) htm_le (by positivity : 0 ≤ (α : ℝ) / 2)
      rwa [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
        show ((2 : ℕ) : ℝ) * ((α : ℝ) / 2) = (α : ℝ) by ring] at h1
    calc
      ‖∫ s in m..t,
          fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x‖
          ≤ (A₂ / ((α : ℝ) / 2)) * (t - m) ^ ((α : ℝ) / 2) := hbd
      _ ≤ (A₂ / ((α : ℝ) / 2)) * r ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg hA₂ (by positivity))
      _ = (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * r ^ (α : ℝ) := by
            dsimp only [A₂]; ring
  have hfar : ‖∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)‖ ≤
      (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) *
        (H : ℝ) * r ^ (α : ℝ) := by
    by_cases hm_eq : m = 0
    · simp only [hm_eq, intervalIntegral.integral_same, norm_zero]
      have : 0 ≤ r ^ (α : ℝ) := Real.rpow_nonneg hr_pos.le _
      have : 0 ≤ 1 - (α : ℝ) := by linarith
      positivity
    have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_eq)
    have hm_val : m = t - r ^ 2 := max_eq_right (not_le.mp (fun h => hm_eq (max_eq_left h))).le
    have hne0 : (0 : ℝ) ∉ [[t - m, t]] := by
      rw [Set.uIcc_of_le (by linarith : t - m ≤ t)]
      intro h0; have : t - m = r ^ 2 := by rw [hm_val]; ring
      linarith [h0.1, sq_pos_of_pos hr_pos]
    let B₃ : ℝ := heatKernelDerivMoment n 3 (α : ℝ) * (H : ℝ) * r
    have hB₃ : 0 ≤ B₃ := mul_nonneg (mul_nonneg hC3 H.coe_nonneg) hr_pos.le
    have hb_int : IntervalIntegrable (fun s => B₃ * (t - s) ^ (((α : ℝ) - 3) / 2))
        volume 0 m := by
      simpa only [sub_self, sub_sub_cancel] using
        (((intervalIntegral.intervalIntegrable_rpow (r := ((α : ℝ) - 3) / 2)
          (a := t - m) (b := t) (Or.inr hne0)).const_mul B₃).comp_sub_left t).symm
    have hbd : ‖∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)‖ ≤
        ∫ s in (0 : ℝ)..m, B₃ * (t - s) ^ (((α : ℝ) - 3) / 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hm0 ?_ hb_int
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc' 0 m] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hm_t |>.trans htT⟩
      have hτ : 0 < t - s := by linarith [hs.2, hm_t]
      have hcs := isHolderForcingOn_cont_slice hα0 hf hsT
      have hcd3 : ContDiff ℝ 2
          (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) :=
        (contDiff_heatCauchy hcs.aestronglyMeasurable (fun y => hf.bound y s hsT)
          hτ).of_le (m := (3 : ℕ∞)) (by norm_num) |>.fderiv_right (m := 2) (by norm_num)
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (f := fun z => fderiv ℝ (fderiv ℝ (fun y => heatCauchy (fun w => f w s) y (t - s))) z)
        (fun z _ => (hcd3.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z)
        (fun z _ => by
          rw [norm_fderiv_fderiv_fderiv_eq_iteratedFDeriv_three]
          exact norm_iteratedFDeriv_three_heatCauchy_le_holder hcs.aestronglyMeasurable
            (fun y => hf.bound y s hsT) (hf.holder s hsT) z hτ)
        (Set.mem_univ x₂) (Set.mem_univ x₁)
      exact hmv.trans_eq (by dsimp only [K₁, K₂, r, B₃]; ring)
    have heval : ∫ s in (0 : ℝ)..m, B₃ * (t - s) ^ (((α : ℝ) - 3) / 2) =
        B₃ * ((t ^ (((α : ℝ) - 1) / 2) - (r ^ 2) ^ (((α : ℝ) - 1) / 2)) /
          (((α : ℝ) - 1) / 2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (((α : ℝ) - 3) / 2)) t,
        sub_zero, integral_rpow (Or.inr ⟨by linarith, hne0⟩),
        show ((α : ℝ) - 3) / 2 + 1 = ((α : ℝ) - 1) / 2 by ring,
        show t - m = r ^ 2 by rw [hm_val]; ring]
    have hdrop : (t ^ (((α : ℝ) - 1) / 2) - (r ^ 2) ^ (((α : ℝ) - 1) / 2)) /
        (((α : ℝ) - 1) / 2) ≤ (2 / (1 - (α : ℝ))) * (r ^ 2) ^ (((α : ℝ) - 1) / 2) := by
      have hneg : ((α : ℝ) - 1) / 2 < 0 := by linarith
      have ht_pow : 0 ≤ t ^ (((α : ℝ) - 1) / 2) := Real.rpow_nonneg ht0 _
      have h1 : (t ^ (((α : ℝ) - 1) / 2) - (r ^ 2) ^ (((α : ℝ) - 1) / 2)) /
          (((α : ℝ) - 1) / 2) ≤ -(r ^ 2) ^ (((α : ℝ) - 1) / 2) / (((α : ℝ) - 1) / 2) :=
        div_le_div_of_nonpos_of_le hneg.le (by linarith)
      refine h1.trans_eq ?_
      rw [show -(r ^ 2) ^ (((α : ℝ) - 1) / 2) / (((α : ℝ) - 1) / 2) =
          (r ^ 2) ^ (((α : ℝ) - 1) / 2) * (-(1 : ℝ) / (((α : ℝ) - 1) / 2)) by ring,
        show -(1 : ℝ) / (((α : ℝ) - 1) / 2) = 2 / (1 - (α : ℝ)) from by
          rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
      ring
    have hrpow_id : r * (r ^ 2) ^ (((α : ℝ) - 1) / 2) = r ^ (α : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
        show ((2 : ℕ) : ℝ) * (((α : ℝ) - 1) / 2) = (α : ℝ) - 1 by ring]
      calc
        r * r ^ ((α : ℝ) - 1) = r ^ (1 : ℝ) * r ^ ((α : ℝ) - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + ((α : ℝ) - 1)) := (Real.rpow_add hr_pos 1 ((α : ℝ) - 1)).symm
        _ = r ^ (α : ℝ) := by ring_nf
    calc
      ‖∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)‖
          ≤ B₃ * ((2 / (1 - (α : ℝ))) * (r ^ 2) ^ (((α : ℝ) - 1) / 2)) :=
            (hbd.trans_eq heval).trans (mul_le_mul_of_nonneg_left hdrop hB₃)
      _ = (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) * (H : ℝ) *
            (r * (r ^ 2) ^ (((α : ℝ) - 1) / 2)) := by dsimp only [B₃]; ring
      _ = (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) *
            (H : ℝ) * r ^ (α : ℝ) := by
            rw [hrpow_id]
  rw [hsplit]
  have htri :
      ‖(∫ s in m..t, K₁ s) - (∫ s in m..t, K₂ s) +
          ∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)‖ ≤
      ‖∫ s in m..t, K₁ s‖ + ‖∫ s in m..t, K₂ s‖ +
        ‖∫ s in (0 : ℝ)..m, (K₁ s - K₂ s)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  exact (htri.trans (add_le_add (add_le_add (hnear x₁) (hnear x₂)) hfar)).trans_eq (by ring)

/-- **Duhamel Hessian, spatial `α`-Hölder regularity (`0 < α < 1`):**
for `t ∈ [0, T]`, `D²_x w(·, t)` satisfies `HolderWith _ α` on `ℝⁿ`. -/
theorem holderWith_fderiv_fderiv_heatDuhamel_space {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ}
    {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let C : ℝ≥0 := NNReal.mk
      (((4 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ)) * (H : ℝ))
      (by
        have : (0 : ℝ) < α := hα0
        have : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        have := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
        positivity)
    HolderWith C α (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x) := by
  intro C
  refine holderWith_of_dist_le' fun x₁ x₂ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (norm_fderiv_fderiv_heatDuhamel_space_sub_le hα0 hα1 hf ht0 htT x₁ x₂).trans_eq rfl

/-- **Duhamel Hessian, temporal `(α / 2)`-Hölder estimate (`0 < α < 2`):**
`‖D²_x w(x, t₂) - D²_x w(x, t₁)‖ ≤ C(n, α) H (t₂ - t₁)^{α/2}` on
`0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem norm_fderiv_fderiv_heatDuhamel_time_sub_le {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {M : ℝ} {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t₂)) x -
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t₁)) x‖ ≤
      ((6 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ)) * (H : ℝ) *
        (t₂ - t₁) ^ ((α : ℝ) / 2) := by
  have : (0 : ℝ) < α := hα0
  have : (α : ℝ) < 2 := hα2
  have hC2 := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have hC4 := heatKernelDerivMoment_nonneg n 4 (α : ℝ)
  rcases eq_or_lt_of_le ht12 with rfl | ht12_lt
  · simp [Real.zero_rpow (by positivity : (α : ℝ) / 2 ≠ 0)]
  let δ : ℝ := t₂ - t₁
  have hδ : 0 < δ := sub_pos.mpr ht12_lt
  rw [(hasFDerivAt_fderiv_heatDuhamel_holder hα0 hf x ht₁ (ht12.trans ht₂)).fderiv,
    (hasFDerivAt_fderiv_heatDuhamel_holder hα0 hf x (ht₁.trans ht12) ht₂).fderiv]
  let g₂ := fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t₂ - s))) x
  let g₁ := fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t₁ - s))) x
  have hg₂ :=
    intervalIntegrable_fderiv_fderiv_heatCauchy_slice' hα0 hf x (ht₁.trans ht12) ht₂
  have hg₁ :=
    intervalIntegrable_fderiv_fderiv_heatCauchy_slice' hα0 hf x ht₁ (ht12.trans ht₂)
  let m : ℝ := max 0 (t₁ - δ)
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm_t₁ : m ≤ t₁ := max_le ht₁ (by linarith)
  have hdecomp : (∫ s in (0 : ℝ)..t₂, g₂ s) - (∫ s in (0 : ℝ)..t₁, g₁ s) =
      (∫ s in t₁..t₂, g₂ s) + (∫ s in m..t₁, (g₂ s - g₁ s)) +
        (∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)) := by
    have h2s : ∀ {u v : ℝ},
        0 ≤ u → u ≤ v → v ≤ t₂ → IntervalIntegrable g₂ volume u v :=
      fun hu hv hvt => hg₂.mono_set
        (Set.uIcc_of_le (ht₁.trans ht12) ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    have h1s : ∀ {u v : ℝ},
        0 ≤ u → u ≤ v → v ≤ t₁ → IntervalIntegrable g₁ volume u v :=
      fun hu hv hvt => hg₁.mono_set
        (Set.uIcc_of_le ht₁ ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h2s le_rfl ht₁ ht12)
        (h2s ht₁ ht12 le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
        (h2s le_rfl hm0 (hm_t₁.trans ht12)) (h2s hm0 hm_t₁ ht12),
      ← intervalIntegral.integral_add_adjacent_intervals (h1s le_rfl hm0 hm_t₁)
        (h1s hm0 hm_t₁ le_rfl),
      intervalIntegral.integral_sub (h2s le_rfl hm0 (hm_t₁.trans ht12))
        (h1s le_rfl hm0 hm_t₁),
      intervalIntegral.integral_sub (h2s hm0 hm_t₁ ht12) (h1s hm0 hm_t₁ le_rfl)]
    abel
  let A₂ : ℝ := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)
  have hA₂ : 0 ≤ A₂ := mul_nonneg hC2 H.coe_nonneg
  have hδp : 0 < δ ^ ((α : ℝ) / 2) := Real.rpow_pos_of_pos hδ _
  have hp_lt : (-1 : ℝ) < (α : ℝ) / 2 - 1 := by linarith
  have hp_nonpos : (α : ℝ) / 2 - 1 ≤ 0 := by linarith
  have hpiece1 : ‖∫ s in t₁..t₂, g₂ s‖ ≤
      (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) *
        (H : ℝ) * δ ^ ((α : ℝ) / 2) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le ht12 (by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc' t₁ t₂] with s hs
      have hsT : s ∈ Icc 0 T := ⟨ht₁.trans hs.1.le, hs.2.le.trans ht₂⟩
      exact norm_fderiv_fderiv_heatCauchy_le_holder
        (isHolderForcingOn_cont_slice hα0 hf hsT).aestronglyMeasurable
        (fun y => hf.bound y s hsT) (hf.holder s hsT) x (sub_pos.mpr hs.2))
      (intervalIntegrable_const_mul_sub_rpow' (C := A₂) hp_lt)
    have h0r : (t₂ - t₂) ^ ((α : ℝ) / 2) = 0 := by
      rw [sub_self, Real.zero_rpow (by positivity)]
    rw [intervalIntegral_const_mul_sub_rpow_eq' hp_lt,
      show (α : ℝ) / 2 - 1 + 1 = (α : ℝ) / 2 by ring, h0r, sub_zero] at hbd
    exact hbd.trans_eq (by dsimp only [A₂]; ring)
  have hpiece2 : ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ ≤
      (4 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) *
        (H : ℝ) * δ ^ ((α : ℝ) / 2) := by
    have hnorm : ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ ≤
        ∫ s in m..t₁, 2 * A₂ * (t₁ - s) ^ ((α : ℝ) / 2 - 1) :=
      intervalIntegral.norm_integral_le_of_norm_le hm_t₁ (by
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_mem_Ioo_of_Ioc' m t₁] with s hs
        have hsT : s ∈ Icc 0 T := ⟨hm0.trans hs.1.le, hs.2.le.trans (ht12.trans ht₂)⟩
        have hτ₁ : 0 < t₁ - s := sub_pos.mpr hs.2
        have hτ₂ : 0 < t₂ - s := lt_of_lt_of_le hτ₁ (sub_le_sub_right ht12 s)
        have hrp := Real.rpow_le_rpow_of_nonpos hτ₁ (sub_le_sub_right ht12 s) hp_nonpos
        have hcont : AEStronglyMeasurable (fun y => f y s) volume :=
          (isHolderForcingOn_cont_slice hα0 hf hsT).aestronglyMeasurable
        have hm2 := norm_fderiv_fderiv_heatCauchy_le_holder hcont
          (fun y => hf.bound y s hsT) (hf.holder s hsT) x hτ₂
        have hm1 := norm_fderiv_fderiv_heatCauchy_le_holder hcont
          (fun y => hf.bound y s hsT) (hf.holder s hsT) x hτ₁
        calc
          ‖g₂ s - g₁ s‖ ≤ ‖g₂ s‖ + ‖g₁ s‖ := norm_sub_le _ _
          _ ≤ A₂ * (t₂ - s) ^ ((α : ℝ) / 2 - 1) +
                A₂ * (t₁ - s) ^ ((α : ℝ) / 2 - 1) :=
              add_le_add hm2 hm1
          _ ≤ A₂ * (t₁ - s) ^ ((α : ℝ) / 2 - 1) +
                A₂ * (t₁ - s) ^ ((α : ℝ) / 2 - 1) := by gcongr
          _ = 2 * A₂ * (t₁ - s) ^ ((α : ℝ) / 2 - 1) := by ring)
        (intervalIntegrable_const_mul_sub_rpow' hp_lt)
    have h0r : (t₁ - t₁) ^ ((α : ℝ) / 2) = 0 := by
      rw [sub_self, Real.zero_rpow (by positivity)]
    rw [intervalIntegral_const_mul_sub_rpow_eq' hp_lt,
      show (α : ℝ) / 2 - 1 + 1 = (α : ℝ) / 2 by ring, h0r, sub_zero] at hnorm
    have hpow : (t₁ - m) ^ ((α : ℝ) / 2) ≤ δ ^ ((α : ℝ) / 2) := Real.rpow_le_rpow
      (sub_nonneg.mpr hm_t₁) (by dsimp only [m]; linarith [le_max_right (0 : ℝ) (t₁ - δ)])
      (by positivity)
    calc
      ‖∫ s in m..t₁, (g₂ s - g₁ s)‖
          ≤ (2 * A₂ / ((α : ℝ) / 2)) * (t₁ - m) ^ ((α : ℝ) / 2) := hnorm
      _ ≤ (2 * A₂ / ((α : ℝ) / 2)) * δ ^ ((α : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow
              (div_nonneg (mul_nonneg zero_le_two hA₂) (by positivity))
      _ = (4 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) *
            (H : ℝ) * δ ^ ((α : ℝ) / 2) := by
            dsimp only [A₂]; ring
  have hpiece3 : ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ ≤
      (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ) * (H : ℝ) *
        δ ^ ((α : ℝ) / 2) := by
    by_cases hm_eq : m = 0
    · simp only [hm_eq, intervalIntegral.integral_same, norm_zero]
      have : 0 ≤ δ ^ ((α : ℝ) / 2) := Real.rpow_nonneg hδ.le _
      have : 0 ≤ 2 - (α : ℝ) := by linarith
      positivity
    have hm_val : m = t₁ - δ := max_eq_right (not_le.mp (fun h => hm_eq (max_eq_left h))).le
    have hne0 : (0 : ℝ) ∉ [[t₁ - m, t₁]] := by
      rw [Set.uIcc_of_le (by linarith : t₁ - m ≤ t₁)]
      intro h0; have : t₁ - m = δ := by rw [hm_val]; ring
      linarith [h0.1]
    let B₄ : ℝ := heatKernelDerivMoment n 4 (α : ℝ) * (H : ℝ)
    have hB₄ : 0 ≤ B₄ := mul_nonneg hC4 H.coe_nonneg
    have hb_int : IntervalIntegrable
        (fun s => (n : ℝ) * B₄ * δ * (t₁ - s) ^ ((α : ℝ) / 2 - 2)) volume 0 m := by
      simpa only [sub_self, sub_sub_cancel] using
        (((intervalIntegral.intervalIntegrable_rpow (r := (α : ℝ) / 2 - 2)
          (a := t₁ - m) (b := t₁) (Or.inr hne0)).const_mul
            ((n : ℝ) * B₄ * δ)).comp_sub_left t₁).symm
    have hnorm : ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ ≤
        ∫ s in (0 : ℝ)..m, (n : ℝ) * B₄ * δ * (t₁ - s) ^ ((α : ℝ) / 2 - 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hm0 ?_ hb_int
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc' 0 m] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, (hs.2.le.trans hm_t₁).trans (ht12.trans ht₂)⟩
      have hτ₁ : 0 < t₁ - s := by linarith [hs.2, hm_t₁]
      have hτ12 : t₁ - s ≤ t₂ - s := sub_le_sub_right ht12 s
      have hcont := isHolderForcingOn_cont_slice hα0 hf hsT
      have hprops := deriv_fderiv_fderiv_heatCauchy_time_props hcont (fun y => hf.bound y s hsT) x
      have hIcc_sub : [[t₁ - s, t₂ - s]] ⊆ Ioi 0 :=
        Set.uIcc_of_le hτ12 ▸ fun τ hτ => lt_of_lt_of_le hτ₁ hτ.1
      rw [← intervalIntegral.integral_deriv_eq_sub
        (fun τ hτ => (hprops.2 τ (hIcc_sub hτ)).1) (hprops.1.mono hIcc_sub).intervalIntegrable]
      have hbd_const : ‖∫ τ in (t₁ - s)..(t₂ - s),
          deriv (fun r =>
            fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z r)) x) τ‖ ≤
          ∫ _ in (t₁ - s)..(t₂ - s), (n : ℝ) * B₄ * (t₁ - s) ^ ((α : ℝ) / 2 - 2) :=
        intervalIntegral.norm_integral_le_of_norm_le hτ12 (Eventually.of_forall fun τ hτ => by
          have hτ_pos := hτ₁.trans hτ.1
          have hrp : τ ^ ((α : ℝ) / 2 - 2) ≤ (t₁ - s) ^ ((α : ℝ) / 2 - 2) :=
            Real.rpow_le_rpow_of_nonpos hτ₁ hτ.1.le (by linarith)
          have h4 := norm_iteratedFDeriv_succ_heatCauchy_le_holder (k := 3)
            hcont.aestronglyMeasurable (fun y => hf.bound y s hsT) (hf.holder s hsT) x hτ_pos
          have h4' : ‖iteratedFDeriv ℝ 4 (fun z => heatCauchy (fun y => f y s) z τ) x‖ ≤
              B₄ * τ ^ ((α : ℝ) / 2 - 2) := by
            simpa only [B₄, show (((3 + 1 : ℕ) : ℝ)) = 4 by norm_num,
              show ((α : ℝ) - 4) / 2 = (α : ℝ) / 2 - 2 by ring] using h4
          exact ((hprops.2 τ hτ_pos).2.trans (mul_le_mul_of_nonneg_left
            (h4'.trans (mul_le_mul_of_nonneg_left hrp hB₄))
            (Nat.cast_nonneg n))).trans_eq (by ring)) intervalIntegrable_const
      refine hbd_const.trans_eq (by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        rw [show (t₂ - s) - (t₁ - s) = δ by simp only [δ]; ring]; ring)
    have heval : ∫ s in (0 : ℝ)..m, (n : ℝ) * B₄ * δ * (t₁ - s) ^ ((α : ℝ) / 2 - 2) =
        (n : ℝ) * B₄ * δ * ((t₁ ^ ((α : ℝ) / 2 - 1) - δ ^ ((α : ℝ) / 2 - 1)) /
          ((α : ℝ) / 2 - 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ ((α : ℝ) / 2 - 2)) t₁,
        sub_zero, integral_rpow (Or.inr ⟨by linarith, hne0⟩),
        show (α : ℝ) / 2 - 2 + 1 = (α : ℝ) / 2 - 1 by ring,
        show t₁ - m = δ by rw [hm_val]; ring]
    have hdrop :
        (t₁ ^ ((α : ℝ) / 2 - 1) - δ ^ ((α : ℝ) / 2 - 1)) / ((α : ℝ) / 2 - 1) ≤
        (2 / (2 - (α : ℝ))) * δ ^ ((α : ℝ) / 2 - 1) := by
      have hneg : (α : ℝ) / 2 - 1 < 0 := by linarith
      have ht_pow : 0 ≤ t₁ ^ ((α : ℝ) / 2 - 1) := Real.rpow_nonneg ht₁ _
      have h1 : (t₁ ^ ((α : ℝ) / 2 - 1) - δ ^ ((α : ℝ) / 2 - 1)) / ((α : ℝ) / 2 - 1) ≤
          -δ ^ ((α : ℝ) / 2 - 1) / ((α : ℝ) / 2 - 1) :=
        div_le_div_of_nonpos_of_le hneg.le (by linarith)
      refine h1.trans_eq ?_
      rw [show -δ ^ ((α : ℝ) / 2 - 1) / ((α : ℝ) / 2 - 1) =
          δ ^ ((α : ℝ) / 2 - 1) * (-(1 : ℝ) / ((α : ℝ) / 2 - 1)) by ring,
        show -(1 : ℝ) / ((α : ℝ) / 2 - 1) = 2 / (2 - (α : ℝ)) from by
          rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
      ring
    have hδ_pow : δ * δ ^ ((α : ℝ) / 2 - 1) = δ ^ ((α : ℝ) / 2) := by
      calc
        δ * δ ^ ((α : ℝ) / 2 - 1)
            = δ ^ (1 : ℝ) * δ ^ ((α : ℝ) / 2 - 1) := by rw [Real.rpow_one]
        _ = δ ^ (1 + ((α : ℝ) / 2 - 1)) := (Real.rpow_add hδ 1 ((α : ℝ) / 2 - 1)).symm
        _ = δ ^ ((α : ℝ) / 2) := by ring_nf
    calc
      ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖
          ≤ (n : ℝ) * B₄ * δ * ((2 / (2 - (α : ℝ))) * δ ^ ((α : ℝ) / 2 - 1)) :=
            (hnorm.trans_eq heval).trans (mul_le_mul_of_nonneg_left hdrop
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB₄) hδ.le))
      _ = (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ) * (H : ℝ) *
            (δ * δ ^ ((α : ℝ) / 2 - 1)) := by dsimp only [B₄]; ring
      _ = (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ) * (H : ℝ) *
            δ ^ ((α : ℝ) / 2) := by rw [hδ_pow]
  change ‖(∫ s in (0 : ℝ)..t₂, g₂ s) - (∫ s in (0 : ℝ)..t₁, g₁ s)‖ ≤ _
  rw [hdecomp]
  have htri : ‖(∫ s in t₁..t₂, g₂ s) + (∫ s in m..t₁, (g₂ s - g₁ s)) +
      (∫ s in (0 : ℝ)..m, (g₂ s - g₁ s))‖ ≤
      ‖∫ s in t₁..t₂, g₂ s‖ + ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ +
        ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact (htri.trans (add_le_add (add_le_add hpiece1 hpiece2) hpiece3)).trans_eq
    (by simp only [δ]; ring)

/-- **Duhamel Hessian, temporal `(α / 2)`-Hölder regularity (`0 < α < 2`):**
`t ↦ D²_x w(x, t)` satisfies `HolderOnWith _ (α / 2)` on `[0, T]` uniformly in `x` and `M`,
with constant linear in `H`. -/
theorem holderOnWith_fderiv_fderiv_heatDuhamel_time {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {M : ℝ} {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) :
    let C : ℝ≥0 := NNReal.mk
      (((6 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ)) * (H : ℝ))
      (by
        have : (0 : ℝ) < α := hα0
        have : 0 < 2 - (α : ℝ) := sub_pos.mpr hα2
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        have := heatKernelDerivMoment_nonneg n 4 (α : ℝ)
        positivity)
    HolderOnWith C (α / 2) (fun t : ℝ =>
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x) (Icc 0 T) := by
  intro C
  refine holderOnWith_of_dist_le' fun t₁ ht₁ t₂ ht₂ => ?_
  rw [dist_eq_norm, Real.dist_eq, show (((α / 2 : ℝ≥0) : ℝ)) = (α : ℝ) / 2 by norm_num]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact norm_fderiv_fderiv_heatDuhamel_time_sub_le hα0 hα2 hf x ht₁.1 h12 ht₂.2
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact norm_fderiv_fderiv_heatDuhamel_time_sub_le hα0 hα2 hf x ht₂.1 h21 ht₁.2

/-- **Duhamel Hessian, parabolic `α`-Hölder regularity (`0 < α < 1`):**
`(x, t) ↦ D²_x (heatDuhamel f · t) x` satisfies `HolderOnWith _ α` on `parabolicSlab n T`
with constant linear in `H` and depending otherwise only on `n` and `α` (not on `T` or `M`). -/
theorem holderOnWith_fderiv_fderiv_heatDuhamel_parabolicSlab {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {M : ℝ} {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H) :
    let C : ℝ≥0 := NNReal.mk
      (((10 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) +
        (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ)) * (H : ℝ))
      (by
        have : (0 : ℝ) < α := hα0
        have : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
        have : 0 < 2 - (α : ℝ) := by linarith [show (α : ℝ) < 1 from hα1]
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        have := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
        have := heatKernelDerivMoment_nonneg n 4 (α : ℝ)
        positivity)
    HolderOnWith C α (fun p : ParabolicPoint n =>
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z p.time)) p.space) (parabolicSlab n T) := by
  intro C
  have hα2 : α < 2 := hα1.trans (by norm_num)
  have : (0 : ℝ) < α := hα0
  have : (α : ℝ) < 1 := hα1
  have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
  have := heatKernelDerivMoment_nonneg n 4 (α : ℝ)
  refine holderOnWith_of_dist_le' fun p hp q hq => ?_
  have hsp_dist : dist p.space q.space ≤ dist p q := by
    rw [parabolicPoint_dist_eq]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hsp := ((holderWith_fderiv_fderiv_heatDuhamel_space hα0 hα1 hf hp.1 hp.2).dist_le
    p.space q.space).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hsp_dist α.coe_nonneg) (by positivity))
  have h1 := (holderOnWith_fderiv_fderiv_heatDuhamel_time hα0 hα2 hf q.space).dist_le hp hq
  have hrw : dist p.time q.time ^ (((α / 2 : ℝ≥0) : ℝ)) =
      (Real.sqrt (dist p.time q.time)) ^ (α : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul dist_nonneg, NNReal.coe_div, NNReal.coe_ofNat]
    congr 1; ring
  rw [hrw] at h1
  have htm_dist : Real.sqrt (dist p.time q.time) ≤ dist p q := by
    rw [parabolicPoint_dist_eq]; exact le_add_of_nonneg_left dist_nonneg
  have htm := h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) htm_dist α.coe_nonneg) (by positivity))
  exact (dist_triangle _ _ _).trans ((add_le_add hsp htm).trans_eq
    (by simp only [C, NNReal.coe_mk]; ring))

/-! ### Endpoint time-derivative PDE on `[0, T]` -/

section EndpointPDE

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {T : ℝ} (hT : 0 < T)
    {φ ψ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 T)) (hψcont : ContinuousOn ψ (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt φ (ψ t) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (ψ t) (Icc 0 T) t := by
  let ψ_ext : ℝ → ℝ := fun r => ψ (clampTime T r)
  have hψ_ext_cont : Continuous ψ_ext :=
    hψcont.comp_continuous (continuous_clampTime T) (fun r => clampTime_mem hT.le r)
  have hftc : ∀ s ∈ Icc 0 T, φ s = φ 0 + ∫ r in (0 : ℝ)..s, ψ_ext r := fun s hs => by
    have hint : IntervalIntegrable ψ_ext volume 0 s := hψ_ext_cont.intervalIntegrable 0 s
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hcont.mono (Icc_subset_Icc_right hs.2))
      (fun r hr => by
        have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le hs.2⟩
        simpa only [ψ_ext, clampTime_of_mem ⟨hrT.1.le, hrT.2.le⟩] using hderiv r hrT)
      hint
    linarith
  intro t ht
  have hprim : HasDerivAt (fun s => φ 0 + ∫ r in (0 : ℝ)..s, ψ_ext r) (ψ_ext t) t := by
    have hI := intervalIntegral.integral_hasDerivAt_right (hψ_ext_cont.intervalIntegrable 0 t)
      hψ_ext_cont.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter
      hψ_ext_cont.continuousAt
    exact hI.const_add (φ 0)
  refine (hprim.hasDerivWithinAt.congr hftc (hftc t ht)).congr_deriv ?_
  simp only [ψ_ext, clampTime_of_mem ht]

/-- **Duhamel potential, endpoint PDE on `[0, T]`:** if `f` satisfies `IsHolderForcingOn` and is
continuous in time on `[0, T]` (`0 < α < 2`), then `t ↦ heatDuhamel f x t` has a derivative
within `[0, T]` at every `t ∈ [0, T]` equal to `f x t + Δ_x w(x, t)`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §2.3.1
(pp. 45–50). -/
theorem heatDuhamel_hasDerivWithinAt_Icc {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H)
    (hft : ∀ y : EuclideanSpace ℝ (Fin n), ContinuousOn (fun s => f y s) (Icc 0 T))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => heatDuhamel f x s)
      (f x t + ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc 0 T) t := by
  have hw_cont : ContinuousOn (fun s => heatDuhamel f x s) (Icc 0 T) := by
    let C := M + (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
      T ^ ((α : ℝ) / 2)
    have hM0 : 0 ≤ M := (norm_nonneg (f 0 0)).trans (hf.bound 0 0 (left_mem_Icc.mpr hT.le))
    have hC0 : 0 ≤ C := by
      have : (0 : ℝ) < α := hα0
      have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
      positivity
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ?_
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun s hs hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hsub : |heatDuhamel f x s - heatDuhamel f x t| ≤ C * |s - t| := by
      rcases le_total t s with hts | hst_le
      · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
        exact norm_heatDuhamel_time_sub_le hα0 hf x ht.1 hts hs.2
      · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst_le), abs_sub_comm]
        exact norm_heatDuhamel_time_sub_le hα0 hf x hs.1 hst_le ht.2
    calc
      |heatDuhamel f x s - heatDuhamel f x t| ≤ C * |s - t| := hsub
      _ ≤ (C + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hst (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hhess_cont : ContinuousOn (fun s =>
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z s)) x) (Icc 0 T) :=
    (holderOnWith_fderiv_fderiv_heatDuhamel_time hα0 hα2 hf x).continuousOn (half_pos hα0)
  have hψ_cont : ContinuousOn (fun t => f x t + ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc 0 T) := by
    refine (hft x).add (continuousOn_finsetSum Finset.univ fun i _ => ?_)
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))
    exact ev.continuous.comp_continuousOn hhess_cont
  obtain ⟨hcd, hpde⟩ := heatDuhamel_pde_holder hα0 hf hft x
  refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hT hw_cont hψ_cont fun t ht => ?_
  have hdiff : DifferentiableAt ℝ (fun s => heatDuhamel f x s) t :=
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero)
  have hderiv : deriv (fun s => heatDuhamel f x s) t = f x t + ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    linarith [hpde t ht]
  simpa only [hderiv] using hdiff.hasDerivAt

/-- **Duhamel potential at `t = 0`:** `∂ₜ w(x, 0) = f(x, 0)` within `[0, T]`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §2.3.1
(pp. 45–50). -/
theorem heatDuhamel_hasDerivWithinAt_zero {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H)
    (hft : ∀ y : EuclideanSpace ℝ (Fin n), ContinuousOn (fun s => f y s) (Icc 0 T))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s => heatDuhamel f x s) (f x 0) (Icc 0 T) 0 := by
  have h := heatDuhamel_hasDerivWithinAt_Icc hα0 hα2 hT hf hft x 0 (left_mem_Icc.mpr hT.le)
  have h0 : fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z 0)) x = 0 := by
    have h1 : fderiv ℝ (fun z => heatDuhamel f z 0) = fun _ => 0 := funext fun z =>
      ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (Eventually.of_forall fun w => heatDuhamel_zero f w)).fderiv
    rw [h1]
    exact (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x).fderiv
  simpa only [h0, FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero,
    add_zero] using h

/-- **Cauchy potential, endpoint PDE on `[0, T]`:** for `g ∈ C^{2, α}(ℝⁿ)` (`0 < α ≤ 2`),
`t ↦ heatSemigroupExt 1 g (x, t)` has derivative within `[0, T]` equal to
`Δ_x (heatSemigroupExt 1 g)` at every `t ∈ [0, T]`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §2.3.1
(pp. 45–50). -/
theorem heatSemigroupExt_hasDerivWithinAt_Icc {n : ℕ} {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀)
    (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g))) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => heatSemigroupExt 1 g (x, s))
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc 0 T) t := by
  have hcont : ContinuousOn (fun s => heatSemigroupExt 1 g (x, s)) (Icc 0 T) :=
    (continuousOn_heatSemigroupExt one_pos hg.continuous hM₀).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨trivial, hs⟩)
  have hhess_cont : ContinuousOn (fun s =>
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, s))) x) (Icc 0 T) :=
    ((holderOnWith_fderiv_fderiv_heatSemigroupExt_time
      hg hM₀ hM₁ hM₂ hα0 hα2 hH₂ x).continuousOn (half_pos hα0)).mono (fun _ ht => ht.1)
  have hψ_cont : ContinuousOn (fun t => ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc 0 T) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))
    exact ev.continuous.comp_continuousOn hhess_cont
  refine hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hT hcont hψ_cont fun t ht => ?_
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hcd := contDiffOn_heatSemigroupExt one_pos hg.continuous hM₀
  have hdiff_p : DifferentiableAt ℝ (heatSemigroupExt 1 g) (x, t) :=
    ((hcd.contDiffAt (hU.mem_nhds ht.1)).differentiableAt (by simp))
  have hdiff : DifferentiableAt ℝ (fun s => heatSemigroupExt 1 g (x, s)) t :=
    hdiff_p.comp t ((differentiableAt_const x).prodMk differentiableAt_id)
  have hpde := heatSemigroupExt_pde one_pos hg.continuous hM₀ x ht.1
  have hderiv : deriv (fun s => heatSemigroupExt 1 g (x, s)) t = ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [one_mul] at hpde; linarith
  simpa only [hderiv] using hdiff.hasDerivAt

/-- **Cauchy potential at `t = 0`:** `∂ₜ(Φ(·) ⋆ g)(x, 0) = Δg(x)` within `[0, T]`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §2.3.1
(pp. 45–50). -/
theorem heatSemigroupExt_hasDerivWithinAt_zero {n : ℕ} {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀)
    (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g))) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s => heatSemigroupExt 1 g (x, s))
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc 0 T) 0 := by
  have h := heatSemigroupExt_hasDerivWithinAt_Icc hT hg hM₀ hM₁ hM₂ hα0 hα2 hH₂ x 0
    (left_mem_Icc.mpr hT.le)
  have h0 : (fun z => heatSemigroupExt 1 g (z, 0)) = g := by ext z; simp [heatSemigroupExt]
  simpa only [h0] using h

end EndpointPDE

end PDEBase.Parabolic

