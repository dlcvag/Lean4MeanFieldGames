/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.TimeDependentExistence.FirstOrderEnergy
import PDEBase.FokkerPlanck.EntropyDissipation
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Additional First-Order Estimates for Parabolic Mean-Field Games

This module proves Proposition 6.7 and Corollary 6.8 from Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 6, §6.3, printed p. 64),
for smooth spatially periodic solutions on the torus model `AnalysisBase.Domains` over `[0, T]`
(`0 < T`) with viscosity `ε = 1`:

* `timeDependent_mfg_grad_log_sqrt_bound` (Proposition 6.7, p. 64): uniform space-time `L²` bound
  on `D(ln m)` and `D(m^{1/2})` obtained by combining the first-order energy estimate
  (`timeDependent_first_order_energy_bound`, Proposition 6.6) with the Fokker–Planck logarithmic
  and Boltzmann entropy dissipation estimates (`fokker_planck_grad_log_l2_bound`, Corollary 4.6,
  and `fokker_planck_entropy_dissipation`, Proposition 4.4 / Corollary 4.7).
* `timeDependent_mfg_grad_m_lq_bound` (Corollary 6.8, p. 64): for power coupling `F(m) = m^α`
  (`α > 0`), uniform space-time `L^q` bound on `Dm` with `q = 2(1 + α) / (2 + α)`.

No `structure` for classical solutions and no new public definitions are introduced.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset AnalysisBase.Domains
open scoped ContDiff Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell measurableSet_euclideanCell)

namespace MFG.TimeDependentExistence

/-! ### Private helpers -/

private theorem integrableOn_cell_slice {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun x => g (x, t)) (euclideanCell d) :=
  integrableOn_euclideanCell (continuousOn_univ.mp
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, ht⟩))

private theorem volume_real_euclideanCell (d : ℕ) : volume.real (euclideanCell d) = 1 := by
  have hlift := integral_lift d (fun _ : UnitAddTorus (Fin d) => (1 : ℝ))
  simp [torusMeasure, Measure.real] at hlift
  exact hlift.symm

private theorem continuousOn_cell_integral {d : ℕ} {T : ℝ} {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun s => ∫ x in euclideanCell d, g (x, s)) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedCell d).prod isCompact_Icc).bddAbove_image
    (hg.norm.mono fun p hp => ⟨trivial, hp.2⟩)
  intro s₀ hs₀
  refine continuousWithinAt_of_dominated (bound := fun _ : EuclideanSpace ℝ (Fin d) => M)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      (continuousOn_univ.mp (hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨trivial, hs⟩)).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
      filter_upwards [ae_restrict_mem (measurableSet_euclideanCell d)] with x hx
      exact hM ⟨(x, s), ⟨fun i => Ioc_subset_Icc_self (hx i), hs⟩, rfl⟩)
    (integrableOn_euclideanCell continuous_const) ?_
  filter_upwards with x
  exact (hg (x, s₀) ⟨trivial, hs₀⟩).comp
    (continuousWithinAt_const.prodMk continuousWithinAt_id) fun s hs => ⟨trivial, hs⟩

private theorem intervalIntegrable_cell_integral {d : ℕ} {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T)) :
    IntervalIntegrable (fun s => ∫ x in euclideanCell d, g (x, s)) volume 0 T :=
  (continuousOn_cell_integral hg).intervalIntegrable_of_Icc hT.le

private theorem contDiff_partialDeriv_slice {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => partialDeriv i (f p.2) p.1) := by
  have hf' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.2 p.1) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) p (EuclideanSpace.single i 1, 0)) :=
    (hf'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) p (EuclideanSpace.single i 1, 0)) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ => partialDeriv i (f p.2) p.1 := by
    funext p
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hcomp := (hf'.differentiable (by simp) p).hasFDerivAt.comp p.1 hinl
    have hfun : (fun y => f p.2 y) = (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) ∘ fun y => (y, p.2) := rfl
    change _ = fderiv ℝ (fun y => f p.2 y) p.1 (EuclideanSpace.single i 1)
    rw [hfun, hcomp.fderiv]
    rfl
  rwa [heq] at hfd

/-- Any continuous periodic function on `ℝ^d` achieves its minimum on the compact unit cube,
hence has a uniform positive lower bound when pointwise positive. -/
private theorem exists_pos_lower_bound_of_periodic {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsPeriodic f) (hf_pos : ∀ x, 0 < f x) :
    ∃ γ > 0, ∀ x, γ < f x := by
  have hK_ne : ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1}).Nonempty :=
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hmin⟩ := (isCompact_closedCell d).exists_isMinOn hK_ne hf_cont.continuousOn
  refine ⟨f x₀ / 2, half_pos (hf_pos x₀), fun x => ?_⟩
  let k : Fin d → ℤ := fun i => -⌊x i⌋
  let y : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
  have hyK : y ∈ {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
    intro i
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  have hfy : f y = f x := hf_per k x
  have hle : f x₀ ≤ f y := hmin hyK
  linarith [hf_pos x₀]

private theorem norm_sq_gradient_eq_sum_partialDeriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 = ∑ i : Fin d, (partialDeriv i f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : gradient f x i = partialDeriv i f x := by
    have h1 : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    simp [partialDeriv]
  rw [Real.norm_eq_abs, sq_abs, hcoord]

private theorem gradient_sqrt_norm_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < f x) :
    ‖gradient (fun y => Real.sqrt (f y)) x‖ ^ 2 = ‖gradient f x‖ ^ 2 / (4 * f x) := by
  have hcomp : HasFDerivAt (fun y => Real.sqrt (f y))
      ((1 / (2 * Real.sqrt (f x))) • fderiv ℝ f x) x :=
    (Real.hasDerivAt_sqrt hx.ne').comp_hasFDerivAt x (hf x).hasFDerivAt
  have hgrad : gradient (fun y => Real.sqrt (f y)) x =
      (1 / (2 * Real.sqrt (f x))) • gradient f x := by
    unfold gradient
    rw [hcomp.fderiv, map_smul]
  rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsq : (1 / (2 * Real.sqrt (f x))) ^ 2 = 1 / (4 * f x) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hx.le]
    ring
  rw [hsq]
  ring

private theorem gradient_log_norm_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < f x) :
    ‖gradient (fun y => Real.log (f y)) x‖ ^ 2 = ‖gradient f x‖ ^ 2 / (f x) ^ 2 := by
  have hcomp : HasFDerivAt (fun y => Real.log (f y)) ((f x)⁻¹ • fderiv ℝ f x) x :=
    (Real.hasDerivAt_log hx.ne').comp_hasFDerivAt x (hf x).hasFDerivAt
  have hgrad : gradient (fun y => Real.log (f y)) x = (f x)⁻¹ • gradient f x := by
    unfold gradient
    rw [hcomp.fderiv, map_smul]
  rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_eq_div]

private theorem neg_one_le_mul_log {z : ℝ} (hz : 0 < z) : -1 ≤ z * Real.log z := by
  have h1 : Real.log (1 / z) ≤ 1 / z - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)
  rw [one_div, Real.log_inv] at h1
  have h2 : z * (-Real.log z) ≤ z * (z⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hz.le
  have h3 : z * (z⁻¹ - 1) = 1 - z := by field_simp [hz.ne']
  linarith

private theorem boltzmann_phi_contDiffOn : ContDiffOn ℝ 2 (fun z : ℝ => z * Real.log z) (Ioi 0) :=
  contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hz => ne_of_gt hz)

private theorem boltzmann_phi_deriv {z : ℝ} (hz : 0 < z) :
    deriv (fun y : ℝ => y * Real.log y) z = Real.log z + 1 := by
  have h1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log z + z * z⁻¹) z :=
    (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
  rw [h1.deriv, one_mul, mul_inv_cancel₀ hz.ne']

private theorem boltzmann_phi_deriv2 {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun y : ℝ => y * Real.log y)) z = 1 / z := by
  have heq : deriv (fun y : ℝ => y * Real.log y) =ᶠ[𝓝 z] fun y => Real.log y + 1 := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact boltzmann_phi_deriv hy
  have hd : HasDerivAt (fun y : ℝ => Real.log y + 1) (z⁻¹ + 0) z :=
    (Real.hasDerivAt_log hz.ne').add (hasDerivAt_const z (1 : ℝ))
  rw [(hd.congr_of_eventuallyEq heq).deriv, add_zero, one_div]

/-- Corollary 4.7 (GPV, p. 37): Boltzmann entropy dissipation gives the space-time `L²` bound
on `D(m^{1/2})` in terms of `m₀ ln m₀` and `∫_0^T ∫ m |b|²`. -/
private theorem fokker_planck_grad_sqrt_l2_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Icc 0 T))
    (hmx : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Icc 0 T))
    (hb_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Icc 0 T,
      derivWithin (fun s => m (x, s)) (Icc 0 T) t +
        ∑ i : Fin d, partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
      ∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => m (y, t))) x)
    (hm₀ : ∀ x, m (x, 0) = m₀ x) :
    (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ‖gradient (fun y => Real.sqrt (m (y, t))) x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in euclideanCell d, m₀ x * Real.log (m₀ x)) + 1 / 2 +
        (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m (x, t) * ‖b (x, t)‖ ^ 2) := by
  let φ : ℝ → ℝ := fun z => z * Real.log z
  obtain ⟨hE_cd, hE_eqs⟩ := PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation
    hT hm hmx hm_per hm_pos hb hb_per boltzmann_phi_contDiffOn hpde
  let E : ℝ → ℝ := fun s => ∫ x in euclideanCell d, φ (m (x, s))
  let G : ℝ → ℝ := fun s => ∫ x in euclideanCell d, ‖gradient (fun y => m (y, s)) x‖ ^ 2 / m (x, s)
  let B : ℝ → ℝ := fun s => ∫ x in euclideanCell d, m (x, s) * ‖b (x, s)‖ ^ 2
  have hdiff_ineq : ∀ t ∈ Icc 0 T,
      derivWithin E (Icc 0 T) t + (1 / 2 : ℝ) * G t ≤ (1 / 2 : ℝ) * B t := by
    intro t ht
    have hid := (hE_eqs t ht).2
    have hgrad_cont : Continuous (fun x => gradient (fun y => m (y, t)) x) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hmx t ht).continuous_fderiv (by decide))
    have hbx_cont : Continuous (fun x => b (x, t)) :=
      continuousOn_univ.mp (hb.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨trivial, ht⟩)
    have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht).continuous
    have hG_int : IntegrableOn (fun x => ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t))
        (euclideanCell d) :=
      integrableOn_euclideanCell ((hgrad_cont.norm.pow 2).div hm_cont fun x => (hm_pos x t ht).ne')
    have hB_int : IntegrableOn (fun x => m (x, t) * ‖b (x, t)‖ ^ 2) (euclideanCell d) :=
      integrableOn_euclideanCell (hm_cont.mul (hbx_cont.norm.pow 2))
    have hinner_int : IntegrableOn (fun x => inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)))
        (euclideanCell d) :=
      integrableOn_euclideanCell (hgrad_cont.inner hbx_cont)
    have hlhs_eq : (∫ x in euclideanCell d,
        m (x, t) * deriv (deriv φ) (m (x, t)) *
          inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) =
        ∫ x in euclideanCell d, inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hpos := hm_pos x t ht
      dsimp only [φ]
      rw [boltzmann_phi_deriv2 hpos, mul_one_div_cancel hpos.ne', one_mul]
    have hrhs_eq : (∫ x in euclideanCell d,
        deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) = G t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hpos := hm_pos x t ht
      dsimp only [φ]
      rw [boltzmann_phi_deriv2 hpos, one_div_mul_eq_div]
    rw [hlhs_eq, hrhs_eq] at hid
    have hyoung : (∫ x in euclideanCell d, inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) ≤
        (1 / 2 : ℝ) * G t + (1 / 2 : ℝ) * B t := by
      have hcomb : (1 / 2 : ℝ) * G t + (1 / 2 : ℝ) * B t =
          ∫ x in euclideanCell d,
            ((1 / 2 : ℝ) * (‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t)) +
              (1 / 2 : ℝ) * (m (x, t) * ‖b (x, t)‖ ^ 2)) := by
        rw [integral_add (hG_int.const_mul _) (hB_int.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hcomb]
      refine setIntegral_mono_on hinner_int ((hG_int.const_mul _).add (hB_int.const_mul _))
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hpos := hm_pos x t ht
      have hcs : inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
          ‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖ := real_inner_le_norm _ _
      have hsq : 0 ≤ (‖gradient (fun y => m (y, t)) x‖ / Real.sqrt (m (x, t)) -
          Real.sqrt (m (x, t)) * ‖b (x, t)‖) ^ 2 := sq_nonneg _
      have hexp : (‖gradient (fun y => m (y, t)) x‖ / Real.sqrt (m (x, t)) -
          Real.sqrt (m (x, t)) * ‖b (x, t)‖) ^ 2 =
          ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) -
            2 * (‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖) +
            m (x, t) * ‖b (x, t)‖ ^ 2 := by
        have hsne : Real.sqrt (m (x, t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hpos.le]
        field_simp [hsne, hpos.ne']
      rw [hexp] at hsq
      linarith
    linarith
  have hE'_cont : ContinuousOn (derivWithin E (Icc 0 T)) (Icc 0 T) :=
    hE_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hQ : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hdm_cont : ∀ i : Fin d, ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      partialDeriv i (fun y => m (y, p.2)) p.1) (Set.univ ×ˢ Icc 0 T) := by
    intro i
    have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        fderivWithin ℝ m (Set.univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0))
        (Set.univ ×ˢ Icc 0 T) :=
      (hm.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
    refine hc.congr fun p hp => ?_
    have hdiff := (hm.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2)) Set.univ (Set.univ ×ˢ Icc 0 T) :=
      fun _ _ => ⟨trivial, hp.2⟩
    have hcomp : HasFDerivWithinAt (fun y => m (y, p.2))
        ((fderivWithin ℝ m (Set.univ ×ˢ Icc 0 T) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) Set.univ p.1 :=
      hdiff.comp p.1 hinl.hasFDerivWithinAt hmaps
    simp [partialDeriv, (hasFDerivWithinAt_univ.mp hcomp).fderiv]
  have hG_integrand : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (fun y => m (y, p.2)) p.1‖ ^ 2 / m p)
      (Set.univ ×ˢ Icc 0 T) := by
    have hsum : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (∑ i : Fin d, (partialDeriv i (fun y => m (y, p.2)) p.1) ^ 2) / m p)
        (Set.univ ×ˢ Icc 0 T) :=
      (continuousOn_finsetSum Finset.univ fun i _ => (hdm_cont i).pow 2).div hm.continuousOn
        fun p hp => (hm_pos p.1 p.2 hp.2).ne'
    exact hsum.congr fun p _ => by
      dsimp only
      rw [norm_sq_gradient_eq_sum_partialDeriv]
  have hB_integrand : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => m p * ‖b p‖ ^ 2) (Set.univ ×ˢ Icc 0 T) :=
    hm.continuousOn.mul (hb.continuousOn.norm.pow 2)
  have hE'_int : IntervalIntegrable (derivWithin E (Icc 0 T)) volume 0 T :=
    hE'_cont.intervalIntegrable_of_Icc hT.le
  have hG_int : IntervalIntegrable G volume 0 T :=
    intervalIntegrable_cell_integral hT hG_integrand
  have hB_int : IntervalIntegrable B volume 0 T :=
    intervalIntegrable_cell_integral hT hB_integrand
  have hftc : ∫ t in (0 : ℝ)..T, derivWithin E (Icc 0 T) t = E T - E 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hE_cd.continuousOn ?_ hE'_int
    intro t ht
    have hdw : HasDerivWithinAt E (derivWithin E (Icc 0 T) t) (Icc 0 T) t :=
      (hE_cd.differentiableOn (by decide) t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    exact hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint_mono :
      (∫ t in (0 : ℝ)..T, (derivWithin E (Icc 0 T) t + (1 / 2 : ℝ) * G t)) ≤
        ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * B t :=
    intervalIntegral.integral_mono_on hT.le (hE'_int.add (hG_int.const_mul _))
      (hB_int.const_mul _) hdiff_ineq
  rw [intervalIntegral.integral_add hE'_int (hG_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hint_mono
  have hET_ge : -1 ≤ E T := by
    have hmono : (∫ _x in euclideanCell d, (-1 : ℝ)) ≤ E T :=
      setIntegral_mono_on (integrableOn_euclideanCell continuous_const)
        (integrableOn_euclideanCell
          (boltzmann_phi_contDiffOn.continuousOn.comp_continuous (hmx T ⟨hT.le, le_rfl⟩).continuous
            fun x => hm_pos x T ⟨hT.le, le_rfl⟩))
        (measurableSet_euclideanCell d) fun x _ => neg_one_le_mul_log (hm_pos x T ⟨hT.le, le_rfl⟩)
    simpa [volume_real_euclideanCell d] using hmono
  have hE0_eq : E 0 = ∫ x in euclideanCell d, m₀ x * Real.log (m₀ x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [φ, hm₀ x])
  have hsqrt_eq :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ‖gradient (fun y => Real.sqrt (m (y, t))) x‖ ^ 2) =
        (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..T, G t := by
    symm
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
    have hmx_diff : Differentiable ℝ (fun y => m (y, t)) :=
      (hmx t htT).differentiable (by decide)
    dsimp only [G]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hsq := gradient_sqrt_norm_sq (f := fun y => m (y, t)) hmx_diff (hm_pos x t htT)
    rw [hsq]
    ring
  rw [hsqrt_eq]
  linarith

/-! ### Proposition 6.7: Space-time `L²` bounds on `D(ln m)` and `D(m^{1/2})` -/

/-- **Uniform space-time `L²` bounds on `D(ln m)` and `D(m^{1/2})`** (GPV, Chapter 6, §6.3,
Proposition 6.7, printed p. 64).

For classical smooth periodic solutions `(u, m)` of the parabolic mean-field game system `(6.2)`
with viscosity `ε = 1` on `ℝ^d × [0, T]` (`0 < T`), under the coupling condition `(6.4)` and
a uniform lower bound `z F(z) ≥ -cF` for `z > 0`, there exists a constant `C > 0` depending only
on the problem data `(V, uT, m0, F, CF, cF, T)` such that
$$\int_0^T \int_{\mathbb{T}^d} \bigl(|D \ln m|^2 + |D(m^{1/2})|^2\bigr)\,dx\,dt \le C.$$ -/
theorem timeDependent_mfg_grad_log_sqrt_bound {d : ℕ}
    (V uT m0 : SmoothPeriodic d) (F : ℝ → ℝ) (CF cF T : ℝ)
    (hT : 0 < T)
    (hm0_pos : ∀ x, 0 < m0 x)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_lower : ∀ z > 0, -cF ≤ z * F z)
    (hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x)) :
    ∃ C > 0, ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = F (m t x)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        (‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 +
          ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2)) ≤ C := by
  obtain ⟨C₁, hC₁_pos, hE₁⟩ := timeDependent_first_order_energy_bound V uT m0 F CF 1 T
    zero_le_one hT hm0_pos hm0_mass hF_cont hF_cond
  obtain ⟨γ, hγ_pos, hγ⟩ := exists_pos_lower_bound_of_periodic m0.smooth.continuous m0.periodic
    hm0_pos
  obtain ⟨Clog, hClog_pos, Cγ, hCγ_pos, hlog_bound⟩ :=
    PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound hγ_pos
  let cF' : ℝ := max cF 0
  let E0 : ℝ := ∫ x in euclideanCell d, m0 x * Real.log (m0 x)
  let C_tot : ℝ := Clog * (2 * (C₁ + T * cF') / γ) + Cγ +
    ((1 / 2 : ℝ) * |E0| + 1 / 2 + (1 / 2 : ℝ) * (C₁ + T * cF'))
  have hC_tot_pos : 0 < C_tot := by
    have hcF' : 0 ≤ cF' := le_max_right _ _
    have h1 : 0 ≤ 2 * (C₁ + T * cF') / γ := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * |E0| := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * (C₁ + T * cF') := by positivity
    dsimp only [C_tot]
    nlinarith
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0 hhj hfp
  have henergy : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
        m t x * F (m t x))) ≤ C₁ :=
    hE₁ u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0
      (fun t ht x => by simpa using hhj t ht x) (fun t ht x => by simpa using hfp t ht x)
  let m' : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => m p.2 p.1
  let b' : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 (fun i => -partialDeriv i (u p.2) p.1)
  have hm'_sm : ContDiff ℝ ∞ m' := hm_sm.comp (contDiff_snd.prodMk contDiff_fst)
  have hm'_cd1 : ContDiffOn ℝ 1 m' (Set.univ ×ˢ Icc 0 T) :=
    (hm'_sm.of_le (m := 1) (by decide)).contDiffOn
  have hm'_x : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => m' (x, t)) := fun t _ =>
    (hm'_sm.comp (contDiff_id.prodMk contDiff_const)).of_le (m := 2) (by decide)
  have hb'_sm : ContDiff ℝ ∞ b' :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => (contDiff_partialDeriv_slice hu_sm i).neg)
  have hb'_cd1 : ContDiffOn ℝ 1 b' (Set.univ ×ˢ Icc 0 T) :=
    (hb'_sm.of_le (m := 1) (by decide)).contDiffOn
  have hb'_per : ∀ t ∈ Icc 0 T, IsPeriodic (fun x => b' (x, t)) := by
    intro t ht k x
    ext i
    change -partialDeriv i (u t) (x + WithLp.toLp 2 (fun j => (k j : ℝ))) = -partialDeriv i (u t) x
    rw [(hu_per t ht).partialDeriv i k x]
  have hpde' : ∀ x, ∀ t ∈ Icc 0 T,
      derivWithin (fun s => m' (x, s)) (Icc 0 T) t +
        ∑ i : Fin d, partialDeriv i (fun y => b' (y, t) i * m' (y, t)) x =
      ∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => m' (y, t))) x := by
    intro x t ht
    have hmt_diff : DifferentiableAt ℝ (fun s => m s x) t :=
      (hm_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
    have hdw : derivWithin (fun s => m' (x, s)) (Icc 0 T) t = deriv (fun s => m s x) t :=
      hmt_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
    have hdiv : ∀ i : Fin d,
        partialDeriv i (fun y => b' (y, t) i * m' (y, t)) x =
          -partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x := by
      intro i
      have hfun : (fun y => b' (y, t) i * m' (y, t)) =
          fun y => -(m t y * partialDeriv i (u t) y) := by
        funext y; dsimp only [b', m']; ring
      rw [hfun]
      unfold partialDeriv
      rw [fderiv_fun_neg]
      simp
    rw [hdw]
    simp_rw [hdiv]
    rw [Finset.sum_neg_distrib]
    linarith [hfp t ht x]
  have hb'_norm_sq : ∀ x t, ‖b' (x, t)‖ ^ 2 = ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2 := by
    intro x t
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [b', Real.norm_eq_abs]
  have hbm_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      (m' p + m0 p.1) * (‖b' p‖ ^ 2 / 2)) (Set.univ ×ˢ Icc 0 T) :=
    ((hm'_sm.continuous.add (m0.smooth.continuous.comp continuous_fst)).mul
      ((hb'_sm.continuous.norm.pow 2).div_const 2)).continuousOn
  have hmF_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => m' p * F (m' p)) (Set.univ ×ˢ Icc 0 T) :=
    hm'_sm.continuous.continuousOn.mul
      (hF_cont.comp hm'_sm.continuous.continuousOn fun p hp => hm_pos p.2 hp.2 p.1)
  have hbm_bound :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (m t x + m0 x) * (‖b' (x, t)‖ ^ 2 / 2)) ≤
        C₁ + T * cF' := by
    have hsplit : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
          m t x * F (m t x))) =
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (m t x + m0 x) * (‖b' (x, t)‖ ^ 2 / 2)) +
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * F (m t x)) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_cell_integral hT hbm_cont)
        (intervalIntegrable_cell_integral hT hmF_cont)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
      have hi1 : IntegrableOn (fun x => (m t x + m0 x) * (‖b' (x, t)‖ ^ 2 / 2))
          (euclideanCell d) :=
        integrableOn_euclideanCell (continuousOn_univ.mp
          (hbm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, htT⟩))
      have hi2 : IntegrableOn (fun x => m t x * F (m t x)) (euclideanCell d) :=
        integrableOn_euclideanCell (continuousOn_univ.mp
          (hmF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, htT⟩))
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hb'_norm_sq]
    have hF_int_ge : -(T * cF') ≤ ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * F (m t x) := by
      have hconst_int : ∫ _t in (0 : ℝ)..T, ∫ _x in euclideanCell d, (-cF' : ℝ) = -(T * cF') := by
        simp [volume_real_euclideanCell d]
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_cell_integral hT continuousOn_const)
        (intervalIntegrable_cell_integral hT hmF_cont) fun t ht => ?_
      refine setIntegral_mono_on (integrableOn_euclideanCell continuous_const)
        (integrableOn_euclideanCell (continuousOn_univ.mp
          (hmF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, ht⟩)))
        (measurableSet_euclideanCell d) fun x _ => ?_
      have := hF_lower (m t x) (hm_pos t ht x)
      have : cF ≤ cF' := le_max_left _ _
      linarith
    linarith
  have hm_b_bound :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m' (x, t) * ‖b' (x, t)‖ ^ 2) ≤
        2 * (C₁ + T * cF') := by
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m' (x, t) * ‖b' (x, t)‖ ^ 2) ≤
        2 * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (m t x + m0 x) * (‖b' (x, t)‖ ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_cell_integral hT
          (hm'_sm.continuous.mul (hb'_sm.continuous.norm.pow 2)).continuousOn)
        ((intervalIntegrable_cell_integral hT hbm_cont).const_mul 2) fun t ht => ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_euclideanCell
          ((hm'_x t ht).continuous.mul
            ((hb'_sm.comp (contDiff_id.prodMk contDiff_const)).continuous.norm.pow 2)))
        ((integrableOn_euclideanCell (continuousOn_univ.mp
          (hbm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, ht⟩))).const_mul 2)
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hm0_nn : 0 ≤ m0 x := (hm0_pos x).le
      have hb_nn : 0 ≤ ‖b' (x, t)‖ ^ 2 := sq_nonneg _
      dsimp only [m']
      nlinarith
    linarith
  have hb_bound :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖b' (x, t)‖ ^ 2) ≤
        2 * (C₁ + T * cF') / γ := by
    have hle : γ * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖b' (x, t)‖ ^ 2) ≤
        2 * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (m t x + m0 x) * (‖b' (x, t)‖ ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        ((intervalIntegrable_cell_integral hT (hb'_sm.continuous.norm.pow 2).continuousOn).const_mul γ)
        ((intervalIntegrable_cell_integral hT hbm_cont).const_mul 2) fun t ht => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on
        ((integrableOn_euclideanCell
          ((hb'_sm.comp (contDiff_id.prodMk contDiff_const)).continuous.norm.pow 2)).const_mul γ)
        ((integrableOn_euclideanCell (continuousOn_univ.mp
          (hbm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, ht⟩))).const_mul 2)
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hm_nn : 0 ≤ m t x := (hm_pos t ht x).le
      have hb_nn : 0 ≤ ‖b' (x, t)‖ ^ 2 := sq_nonneg _
      have hγx : γ ≤ m0 x := (hγ x).le
      nlinarith
    rw [le_div_iff₀ hγ_pos]
    nlinarith
  have hlog_est := hlog_bound hT hm'_cd1 hm'_x hm_per (fun x t ht => hm_pos t ht x)
    hb'_cd1 hb'_per hpde' hm0 hm0_mass hγ
  have hsqrt_est := fokker_planck_grad_sqrt_l2_bound hT hm'_cd1 hm'_x hm_per
    (fun x t ht => hm_pos t ht x) hb'_cd1 hb'_per hpde' hm0
  have hgrad_m_sq_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^ 2) := by
    have hsum : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ∑ i : Fin d, (partialDeriv i (m p.2) p.1) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ => (contDiff_partialDeriv_slice hm_sm i).continuous.pow 2
    exact hsum.congr fun p => (norm_sq_gradient_eq_sum_partialDeriv p.1).symm
  have hlog_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ‖gradient (fun y => Real.log (m p.2 y)) p.1‖ ^ 2) (Set.univ ×ˢ Icc 0 T) := by
    have hdiv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^ 2 / (m p.2 p.1) ^ 2)
        (Set.univ ×ˢ Icc 0 T) :=
      hgrad_m_sq_cont.continuousOn.div (hm'_sm.continuous.pow 2).continuousOn
        (fun p hp => pow_ne_zero 2 (hm_pos p.2 hp.2 p.1).ne')
    exact hdiv.congr fun p hp =>
      gradient_log_norm_sq ((hm'_x p.2 hp.2).differentiable (by decide)) (hm_pos p.2 hp.2 p.1)
  have hsqrt_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ‖gradient (fun y => Real.sqrt (m p.2 y)) p.1‖ ^ 2) (Set.univ ×ˢ Icc 0 T) := by
    have hdiv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^ 2 / (4 * m p.2 p.1))
        (Set.univ ×ˢ Icc 0 T) :=
      hgrad_m_sq_cont.continuousOn.div (continuous_const.mul hm'_sm.continuous).continuousOn
        (fun p hp => mul_ne_zero (by norm_num) (hm_pos p.2 hp.2 p.1).ne')
    exact hdiv.congr fun p hp =>
      gradient_sqrt_norm_sq ((hm'_x p.2 hp.2).differentiable (by decide)) (hm_pos p.2 hp.2 p.1)
  have hsum_split :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        (‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 +
          ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2)) =
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (fun y => Real.log (m t y)) x‖ ^ 2) +
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_cell_integral hT hlog_cont)
      (intervalIntegrable_cell_integral hT hsqrt_cont)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
    exact integral_add (integrableOn_cell_slice hlog_cont htT)
      (integrableOn_cell_slice hsqrt_cont htT)
  rw [hsum_split]
  have hE0_le : E0 ≤ |E0| := le_abs_self E0
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ‖gradient (fun y => Real.log (m t y)) x‖ ^ 2) ≤ Clog * (2 * (C₁ + T * cF') / γ) + Cγ := by
    have : Clog * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖b' (x, t)‖ ^ 2) ≤
        Clog * (2 * (C₁ + T * cF') / γ) :=
      mul_le_mul_of_nonneg_left hb_bound hClog_pos.le
    linarith
  have h2 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2) ≤
      (1 / 2 : ℝ) * |E0| + 1 / 2 + (1 / 2 : ℝ) * (C₁ + T * cF') := by
    have h14 : (1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m' (x, t) * ‖b' (x, t)‖ ^ 2) ≤
        (1 / 2 : ℝ) * (C₁ + T * cF') := by linarith [hm_b_bound]
    have hE0' : (1 / 2 : ℝ) * (∫ x in euclideanCell d, m0 x * Real.log (m0 x)) ≤
        (1 / 2 : ℝ) * |E0| := by
      change (1 / 2 : ℝ) * E0 ≤ (1 / 2 : ℝ) * |E0|
      linarith [hE0_le]
    have hsqrt_est' : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x in euclideanCell d, m0 x * Real.log (m0 x)) + 1 / 2 +
          (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m' (x, t) * ‖b' (x, t)‖ ^ 2) :=
      hsqrt_est
    linarith [hsqrt_est', h14, hE0']
  exact add_le_add h1 h2

/-! ### Corollary 6.8: Space-time `L^q` bound on `Dm` for power coupling `F(m) = m^α` -/

/-- **Space-time `L^q` bound on `Dm` for power coupling `F(m) = m^α`** (GPV, Chapter 6, §6.3,
Corollary 6.8, printed p. 64).

For `α > 0`, `q = 2(1 + α) / (2 + α)`, and classical smooth periodic solutions `(u, m)` of `(6.2)`
with `ε = 1` and `F(m) = m^α`, there exists a constant `C > 0` depending only on
`(V, uT, m0, α, T)` such that
$$\int_0^T \int_{\mathbb{T}^d} |Dm(x, t)|^q\,dx\,dt \le C.$$ -/
theorem timeDependent_mfg_grad_m_lq_bound {d : ℕ}
    (V uT m0 : SmoothPeriodic d) {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    (hm0_pos : ∀ x, 0 < m0 x)
    (hm0_mass : (∫ x in euclideanCell d, m0 x) = 1) :
    ∃ C > 0, ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry m) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (u t)) →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (m t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 < m t x) →
      (∀ x, u T x = uT x) →
      (∀ x, m 0 x = m0 x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        -deriv (fun s => u s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2 + V x = (m t x) ^ α) →
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        deriv (fun s => m s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
          (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ‖gradient (m t) x‖ ^ (2 * (1 + α) / (2 + α))) ≤ C := by
  let F : ℝ → ℝ := fun z => z ^ α
  have hF_cont : ContinuousOn F (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hz => Or.inl (ne_of_gt hz)
  have hF_lower : ∀ z > 0, -(0 : ℝ) ≤ z * F z := fun z hz => by
    simp only [neg_zero]
    exact mul_nonneg hz.le (Real.rpow_nonneg hz.le α)
  have hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        (2 : ℝ) ^ α + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x) := by
    intro ρ hρ_pos _
    have hFρ_cont : Continuous (fun x => F (ρ x)) :=
      hF_cont.comp_continuous ρ.smooth.continuous hρ_pos
    have hρF_cont : Continuous (fun x => ρ x * F (ρ x)) :=
      ρ.smooth.continuous.mul hFρ_cont
    have hrhs_eq : (2 : ℝ) ^ α + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x) =
        ∫ x in euclideanCell d, ((2 : ℝ) ^ α + (1 / 2 : ℝ) * (ρ x * F (ρ x))) := by
      rw [integral_add (integrableOn_euclideanCell continuous_const)
        ((integrableOn_euclideanCell hρF_cont).const_mul _),
        integral_const_mul, setIntegral_const, volume_real_euclideanCell d, smul_eq_mul, one_mul]
    rw [hrhs_eq]
    refine setIntegral_mono_on (integrableOn_euclideanCell hFρ_cont)
      ((integrableOn_euclideanCell continuous_const).add
        ((integrableOn_euclideanCell hρF_cont).const_mul _))
      (measurableSet_euclideanCell d) fun x _ => ?_
    have hpx := hρ_pos x
    rcases le_total (ρ x) 2 with hle | hge
    · have h1 : (ρ x) ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hpx.le hle hα.le
      have h2 : 0 ≤ (1 / 2 : ℝ) * (ρ x * (ρ x) ^ α) :=
        mul_nonneg (by norm_num) (mul_nonneg hpx.le (Real.rpow_nonneg hpx.le α))
      dsimp only [F]; linarith
    · have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
      have h2 : (ρ x) ^ α ≤ (1 / 2 : ℝ) * (ρ x * (ρ x) ^ α) := by
        have hpa : 0 ≤ (ρ x) ^ α := Real.rpow_nonneg hpx.le α
        nlinarith
      dsimp only [F]; linarith
  obtain ⟨C₁, hC₁_pos, hE₁⟩ := timeDependent_first_order_energy_bound V uT m0 F ((2 : ℝ) ^ α) 1 T
    zero_le_one hT hm0_pos hm0_mass hF_cont hF_cond
  obtain ⟨C₂, hC₂_pos, hE₂⟩ := timeDependent_mfg_grad_log_sqrt_bound V uT m0 F ((2 : ℝ) ^ α) 0 T
    hT hm0_pos hm0_mass hF_cont hF_lower hF_cond
  let r : ℝ := (2 + α) / (1 + α)
  let r' : ℝ := 2 + α
  have hr_gt1 : 1 < r := by
    dsimp only [r]; rw [one_lt_div (by linarith)]; linarith
  have hr'_gt1 : 1 < r' := by dsimp only [r']; linarith
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr_gt1, ?_⟩
    dsimp only [r, r']
    field_simp [show (1 + α) ≠ 0 by linarith, show (2 + α) ≠ 0 by linarith]
    ring
  refine ⟨4 * C₂ / r + C₁ / r', by positivity, ?_⟩
  intro u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0 hhj hfp
  have hE1_u := hE₁ u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0
    (fun t ht x => by simpa [F] using hhj t ht x) (fun t ht x => by simpa using hfp t ht x)
  have hE2_u := hE₂ u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0 hhj hfp
  let m' : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => m p.2 p.1
  have hm'_sm : ContDiff ℝ ∞ m' := hm_sm.comp (contDiff_snd.prodMk contDiff_fst)
  have hgrad_m_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖) := by
    have hsq : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        Real.sqrt (∑ i : Fin d, (partialDeriv i (m p.2) p.1) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_partialDeriv_slice hm_sm i).continuous.pow 2)
    exact hsq.congr fun p => by
      rw [← norm_sq_gradient_eq_sum_partialDeriv, Real.sqrt_sq (norm_nonneg _)]
  let q : ℝ := 2 * (1 + α) / (2 + α)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hlhs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^ q)
      (Set.univ ×ˢ Icc 0 T) :=
    (hgrad_m_cont.rpow_const fun _ => Or.inr hq_pos.le).continuousOn
  have hfish_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^ 2 / m p.2 p.1)
      (Set.univ ×ˢ Icc 0 T) :=
    (hgrad_m_cont.pow 2).continuousOn.div hm'_sm.continuous.continuousOn
      fun p hp => (hm_pos p.2 hp.2 p.1).ne'
  have hmα_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => m p.2 p.1 * (m p.2 p.1) ^ α)
      (Set.univ ×ˢ Icc 0 T) :=
    hm'_sm.continuous.continuousOn.mul
      (hF_cont.comp hm'_sm.continuous.continuousOn fun p hp => hm_pos p.2 hp.2 p.1)
  have hpt_young : ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖gradient (m t) x‖ ^ q ≤
        (‖gradient (m t) x‖ ^ 2 / m t x) / r + (m t x * (m t x) ^ α) / r' := by
    intro t ht x
    have hmx := hm_pos t ht x
    set g := ‖gradient (m t) x‖
    have hg_nn : 0 ≤ g := norm_nonneg _
    let s : ℝ := (1 + α) / (2 + α)
    have ha_nn : 0 ≤ g ^ q / (m t x) ^ s :=
      div_nonneg (Real.rpow_nonneg hg_nn q) (Real.rpow_nonneg hmx.le s)
    have hb_nn : 0 ≤ (m t x) ^ s := Real.rpow_nonneg hmx.le s
    have hprod : g ^ q = (g ^ q / (m t x) ^ s) * (m t x) ^ s := by
      have hne : (m t x) ^ s ≠ 0 := (Real.rpow_pos_of_pos hmx s).ne'
      field_simp [hne]
    have hy := Real.young_inequality_of_nonneg ha_nn hb_nn hconj
    have hpow1 : (g ^ q / (m t x) ^ s) ^ r = g ^ 2 / m t x := by
      rw [Real.div_rpow (Real.rpow_nonneg hg_nn q) (Real.rpow_nonneg hmx.le s),
        ← Real.rpow_mul hg_nn, ← Real.rpow_mul hmx.le]
      have hqr : q * r = 2 := by
        dsimp only [q, r]
        field_simp [show (1 + α) ≠ 0 by linarith, show (2 + α) ≠ 0 by linarith]
      have hsr : s * r = 1 := by
        dsimp only [s, r]
        field_simp [show (1 + α) ≠ 0 by linarith, show (2 + α) ≠ 0 by linarith]
      rw [hqr, hsr, Real.rpow_two, Real.rpow_one]
    have hpow2 : ((m t x) ^ s) ^ r' = m t x * (m t x) ^ α := by
      rw [← Real.rpow_mul hmx.le]
      have hsr' : s * r' = 1 + α := by
        dsimp only [s, r']
        field_simp [show (2 + α) ≠ 0 by linarith]
      rw [hsr', Real.rpow_add hmx, Real.rpow_one]
    rw [hprod, ← hpow1, ← hpow2]
    exact hy
  have hmain_le :
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ q) ≤
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / m t x) / r +
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * (m t x) ^ α) / r' := by
    have hrhs_eq :
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / m t x) / r +
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * (m t x) ^ α) / r' =
        ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((‖gradient (m t) x‖ ^ 2 / m t x) / r + (m t x * (m t x) ^ α) / r') := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_cell_integral hT hfish_cont).div_const r)
          ((intervalIntegrable_cell_integral hT hmα_cont).div_const r')]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
      have hi1 := integrableOn_cell_slice (hfish_cont.div_const r) htT
      have hi2 := integrableOn_cell_slice (hmα_cont.div_const r') htT
      rw [← integral_div, ← integral_div, ← integral_add hi1 hi2]
    rw [hrhs_eq]
    refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT hlhs_cont)
      (intervalIntegrable_cell_integral hT ((hfish_cont.div_const r).add (hmα_cont.div_const r')))
      fun t ht => ?_
    exact setIntegral_mono_on (integrableOn_cell_slice hlhs_cont ht)
      (integrableOn_cell_slice ((hfish_cont.div_const r).add (hmα_cont.div_const r')) ht)
      (measurableSet_euclideanCell d) fun x _ => hpt_young t ht x
  have hfish_le : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ‖gradient (m t) x‖ ^ 2 / m t x) ≤ 4 * C₂ := by
    have htot_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradient (fun y => Real.log (m p.2 y)) p.1‖ ^ 2 +
          ‖gradient (fun y => Real.sqrt (m p.2 y)) p.1‖ ^ 2) (Set.univ ×ˢ Icc 0 T) := by
      have hdiv1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ‖gradient (m p.2) p.1‖ ^ 2 / (m p.2 p.1) ^ 2) (Set.univ ×ˢ Icc 0 T) :=
        (hgrad_m_cont.pow 2).continuousOn.div (hm'_sm.continuous.pow 2).continuousOn
          (fun p hp => pow_ne_zero 2 (hm_pos p.2 hp.2 p.1).ne')
      have hdiv2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ‖gradient (m p.2) p.1‖ ^ 2 / (4 * m p.2 p.1)) (Set.univ ×ˢ Icc 0 T) :=
        (hgrad_m_cont.pow 2).continuousOn.div
          (continuous_const.mul hm'_sm.continuous).continuousOn
          (fun p hp => mul_ne_zero (by norm_num) (hm_pos p.2 hp.2 p.1).ne')
      exact (hdiv1.add hdiv2).congr fun p hp => by
        have hm_diff : Differentiable ℝ (m p.2) :=
          (hm_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        rw [gradient_log_norm_sq hm_diff (hm_pos p.2 hp.2 p.1),
          gradient_sqrt_norm_sq hm_diff (hm_pos p.2 hp.2 p.1)]
        rfl
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / m t x) ≤
        4 * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          (‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 +
            ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT hfish_cont)
        ((intervalIntegrable_cell_integral hT htot_cont).const_mul 4) fun t ht => ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_cell_slice hfish_cont ht)
        ((integrableOn_cell_slice htot_cont ht).const_mul 4)
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hm_diff : Differentiable ℝ (m t) :=
        (hm_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      rw [gradient_sqrt_norm_sq hm_diff (hm_pos t ht x)]
      have h1 : 0 ≤ ‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 := sq_nonneg _
      have h4 : 4 * (‖gradient (m t) x‖ ^ 2 / (4 * m t x)) = ‖gradient (m t) x‖ ^ 2 / m t x := by
        field_simp [(hm_pos t ht x).ne']
      linarith
    linarith
  have hmα_le : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * (m t x) ^ α) ≤ C₁ := by
    have hrhs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (m p.2 p.1 + m0 p.1) * ((∑ i : Fin d, (partialDeriv i (u p.2) p.1) ^ 2) / 2) +
          m p.2 p.1 * (m p.2 p.1) ^ α) (Set.univ ×ˢ Icc 0 T) :=
      ((hm'_sm.continuous.add (m0.smooth.continuous.comp continuous_fst)).mul
        ((continuous_finsetSum Finset.univ fun i _ =>
          (contDiff_partialDeriv_slice hu_sm i).continuous.pow 2).div_const 2)
        ).continuousOn.add hmα_cont
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * (m t x) ^ α) ≤
        ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) +
            m t x * (m t x) ^ α) := by
      refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT hmα_cont)
        (intervalIntegrable_cell_integral hT hrhs_cont) fun t ht => ?_
      refine setIntegral_mono_on
        (integrableOn_euclideanCell (continuousOn_univ.mp
          (hmα_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, ht⟩)))
        (integrableOn_euclideanCell (continuousOn_univ.mp
          (hrhs_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ _ => ⟨trivial, ht⟩)))
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hnn : 0 ≤ (m t x + m0 x) * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) / 2) :=
        mul_nonneg (add_nonneg (hm_pos t ht x).le (hm0_pos x).le)
          (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num))
      linarith
    linarith
  have hdiv1 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / m t x) / r ≤
      4 * C₂ / r := div_le_div_of_nonneg_right hfish_le (by linarith)
  have hdiv2 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x * (m t x) ^ α) / r' ≤
      C₁ / r' := div_le_div_of_nonneg_right hmα_le (by linarith)
  linarith

end MFG.TimeDependentExistence
