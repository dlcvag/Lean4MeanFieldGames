/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusSobolevEmbedding
import PDEBase.FokkerPlanck.EntropyDissipation
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices

/-!
# Integrability estimates for the Fokker–Planck equation on the torus

This module formalizes the remaining integrability estimates of Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), Chapter 4, §4.2, printed pp. 37–39:

1. **Corollary 4.7** (`fokker_planck_entropy_fisher_bound`, inequality (4.11), p. 37): integrated
   entropy–Fisher information estimate for positive `C^{2,1}` spatially periodic solutions of
   `m_t + div_x (b m) = Δ_x m`.
2. **Proposition 4.8** (`fokker_planck_power_gradient_bound`, pp. 37–38, smooth positive unit-mass
   form as in Remark 4.9): for `0 < α < 1`, there exists `C > 0` depending only on `α` such that
   `∫_0^T ∫_{𝕋^d} ‖D (m^(α/2))‖² ≤ C + C ∫_0^T ∫_{𝕋^d} ‖b‖² m^α`.
3. **Proposition 4.10** (`torus_sobolev_subquadratic_power_bound`, pp. 38–39): for `d ≥ 3` and
   `0 < r < 2`, there exists `C > 0` depending on `d` and `r` such that every `u ∈ W^{1,2}(𝕋^d)`
   satisfies `‖u‖_{L^{2*}(𝕋^d)} ≤ C (‖Du‖_{L²(𝕋^d)} + ‖u‖_{L^r(𝕋^d)})`, where `2* = 2d / (d - 2)`.

Corollary 4.6 (p. 37, inequality (4.10)) is already proved in
`PDEBase.FokkerPlanck.EntropyDissipation` as `fokker_planck_grad_log_l2_bound`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Function Finset Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell)
open PDEBase.FokkerPlanck.CellSlices
  (contDiff_slice_x)

namespace PDEBase.FokkerPlanck

/-! ### Private continuity, gradient, and cell-integration helpers -/

private theorem integral_const_euclideanCell (d : ℕ) (c : ℝ) :
    (∫ _ in AnalysisBase.Domains.euclideanCell d, c) = c := by
  have h := AnalysisBase.Domains.integral_lift d (fun _ : UnitAddTorus (Fin d) => c)
  simpa [AnalysisBase.Domains.torusMeasure] using h.symm

private theorem volume_real_euclideanCell (d : ℕ) :
    volume.real (AnalysisBase.Domains.euclideanCell d) = 1 := by
  have h := integral_const_euclideanCell d 1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

private theorem integral_cell_mono {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, f x) ≤
      ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_mono (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg) hfg

private theorem integral_cell_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (f x + g x)) =
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x) +
        ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_add (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg)

private theorem integral_cell_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (f x - g x)) =
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x) -
        ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_sub (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg)

private theorem continuousOn_partialDeriv_slice_x {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T))
    (i : Fin d) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      AnalysisBase.Domains.partialDeriv i (fun y => f (y, p.2)) p.1) (Set.univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0))
      (Set.univ ×ˢ Icc 0 T) :=
    (hf.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp => ?_
  have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p)
      (Set.univ ×ˢ Icc 0 T) p :=
    (hf.differentiableOn (by decide) p hp).hasFDerivWithinAt
  have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
      Set.univ (Set.univ ×ˢ Icc 0 T) := fun _ _ => ⟨trivial, hp.2⟩
  have hcomp : HasFDerivWithinAt (fun y => f (y, p.2))
      ((fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) Set.univ p.1 :=
    hdiff.comp p.1 hinl.hasFDerivWithinAt hmaps
  have hfderiv : fderiv ℝ (fun y => f (y, p.2)) p.1 =
      (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :=
    (hasFDerivWithinAt_univ.mp hcomp).fderiv
  simp [AnalysisBase.Domains.partialDeriv, hfderiv]

private theorem continuousOn_cell_integral {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)) (Icc 0 T) := by
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have huc : UniformContinuousOn g K :=
    hK_comp.uniformContinuousOn_of_continuous (hg.mono fun _ hp => ⟨trivial, hp.2⟩)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hcs : Continuous (fun x => g (x, s)) :=
    hg.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hs⟩
  have hct : Continuous (fun x => g (x, t)) :=
    hg.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  rw [Real.dist_eq, ← integral_cell_sub hcs hct, ← Real.norm_eq_abs]
  have hpt : ∀ x ∈ AnalysisBase.Domains.euclideanCell d, ‖g (x, s) - g (x, t)‖ ≤ ε / 2 := by
    intro x hx
    have hx_closed : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i => Ioc_subset_Icc_self (hx i)
    have hd : dist (x, s) (x, t) < δ := by simpa [Prod.dist_eq] using hst
    exact (hdist (x, s) ⟨hx_closed, hs⟩ (x, t) ⟨hx_closed, ht⟩ hd).le
  have hbound : ‖∫ x in AnalysisBase.Domains.euclideanCell d, (g (x, s) - g (x, t))‖ ≤
      (ε / 2) * volume.real (AnalysisBase.Domains.euclideanCell d) := by
    refine norm_setIntegral_le_of_norm_le_const ?_ hpt
    have hcell_sub : AnalysisBase.Domains.euclideanCell d ⊆
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
      fun _ hx i => Ioc_subset_Icc_self (hx i)
    exact (isCompact_closedCell d).isBounded.subset hcell_sub |>.measure_lt_top
  rw [volume_real_euclideanCell d, mul_one] at hbound
  linarith

private theorem gradient_apply_eq_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient g x i = AnalysisBase.Domains.partialDeriv i g x := by
  have hdual : inner ℝ (gradient g x) (EuclideanSpace.single i 1) =
      fderiv ℝ g x (EuclideanSpace.single i 1) := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g x))
      (EuclideanSpace.single i 1) = _
    rw [toDual_gradient]
  have hinner : inner ℝ (gradient g x) (EuclideanSpace.single i 1) = gradient g x i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [← hinner, hdual]
  rfl

private theorem norm_sq_gradient_eq_sum_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient g x‖ ^ 2 = ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i g x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_partialDeriv]

private theorem inner_gradient_eq_sum_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g x) v = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i g x * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv, mul_comm]

private theorem partialDeriv_comp_eq {d : ℕ} {ψ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ ψ (g x))
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (fun y => ψ (g y)) x =
      deriv ψ (g x) * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  have hcomp : HasFDerivAt (ψ ∘ g) (deriv ψ (g x) • fderiv ℝ g x) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt
  change fderiv ℝ (ψ ∘ g) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private theorem norm_sq_gradient_rpow_eq {d : ℕ} {α : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < g x) :
    ‖gradient (fun y => (g y) ^ (α / 2)) x‖ ^ 2 =
      (α ^ 2 / 4) * (g x) ^ (α - 2) * ‖gradient g x‖ ^ 2 := by
  rw [norm_sq_gradient_eq_sum_partialDeriv, norm_sq_gradient_eq_sum_partialDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hhd : HasDerivAt (fun z : ℝ => z ^ (α / 2)) ((α / 2) * (g x) ^ (α / 2 - 1)) (g x) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  rw [partialDeriv_comp_eq hhd.differentiableAt (hg x) i, hhd.deriv, mul_pow, mul_pow]
  have hrpow : ((g x) ^ (α / 2 - 1)) ^ 2 = (g x) ^ (α - 2) := by
    rw [← Real.rpow_natCast ((g x) ^ (α / 2 - 1)) 2, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [hrpow]
  ring

private theorem rpow_le_linear_of_unit_interval {z α : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1) :
    z ^ α ≤ α * z + (1 - α) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1.le)
    hz.le zero_le_one (by ring : α + (1 - α) = 1)
  simpa only [Real.one_rpow, mul_one] using h

/-! ### Corollary 4.7: Integrated entropy–Fisher information bound -/

/-- **Integrated entropy–Fisher information estimate for Fokker–Planck** (GPV, Chapter 4, §4.2,
Corollary 4.7, inequality (4.11), printed p. 37): for every positive `C^{2,1}` spatially periodic
solution `m > 0` on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially
periodic drift `b`, the entropy at time `T` plus half the integrated Fisher information is bounded
by half the integrated kinetic energy plus the initial entropy. -/
theorem fokker_planck_entropy_fisher_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, T) * Real.log (m (x, T))) +
        (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t)) x‖ ^ 2 / (2 * m (x, t))) ≤
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖b (x, t)‖ ^ 2 * m (x, t)) +
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) * Real.log (m (x, 0))) := by
  obtain ⟨_, _, _, _, hlog_diss⟩ := fokker_planck_log_entropy_dissipation
  obtain ⟨_, _, hF_cd, hineqs⟩ := hlog_diss hT hm hmx hm_per hm_pos hb hb_per hpde
  let F : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) * Real.log (m (x, s))
  let B : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, s)‖ ^ 2 * m (x, s)
  let G : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d,
      ‖gradient (fun y => m (y, s)) x‖ ^ 2 / (2 * m (x, s))
  have hF'_cont : ContinuousOn (derivWithin F (Icc 0 T)) (Icc 0 T) :=
    hF_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    continuousOn_cell_integral ((hb.continuousOn.norm.pow 2).mul hm.continuousOn)
  have hgrad_sq_joint : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (fun y => m (y, p.2)) p.1‖ ^ 2)
      (Set.univ ×ˢ Icc 0 T) := by
    have hsum_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => m (y, p.2)) p.1) ^ 2)
        (Set.univ ×ˢ Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        (continuousOn_partialDeriv_slice_x hT hm i).pow 2
    exact hsum_cont.congr fun p _ => norm_sq_gradient_eq_sum_partialDeriv _ _
  have hG_integrand_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradient (fun y => m (y, p.2)) p.1‖ ^ 2 / (2 * m p))
      (Set.univ ×ˢ Icc 0 T) :=
    hgrad_sq_joint.div (continuousOn_const.mul hm.continuousOn) fun p hp =>
      mul_ne_zero two_ne_zero (ne_of_gt (hm_pos p.1 p.2 hp.2))
  have hG_cont : ContinuousOn G (Icc 0 T) := continuousOn_cell_integral hG_integrand_cont
  have hF'_int : IntervalIntegrable (derivWithin F (Icc 0 T)) volume 0 T :=
    hF'_cont.intervalIntegrable_of_Icc hT.le
  have hB_int : IntervalIntegrable B volume 0 T := hB_cont.intervalIntegrable_of_Icc hT.le
  have hG_int : IntervalIntegrable G volume 0 T := hG_cont.intervalIntegrable_of_Icc hT.le
  have hpt_t : ∀ t ∈ Icc (0 : ℝ) T, derivWithin F (Icc 0 T) t ≤ (1 / 2) * B t - G t := by
    intro t ht
    have h49 := (hineqs t ht).2.2
    let mx : EuclideanSpace ℝ (Fin d) → ℝ := fun x => m (x, t)
    let bx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => b (x, t)
    have hmx_cont : Continuous mx := (contDiff_slice_x hm ht).continuous
    have hbx_cont : Continuous bx := (contDiff_slice_x hb ht).continuous
    have hgrad_sq_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2) := by
      have hsum_eq : (fun x => ‖gradient mx x‖ ^ 2) =
          fun x => ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i mx x) ^ 2 :=
        funext (norm_sq_gradient_eq_sum_partialDeriv mx)
      rw [hsum_eq]
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (((hmx t ht).fderiv_right (m := 1) (by decide)).clm_apply
        contDiff_const).continuous.pow 2
    have hgrad_cont : Continuous (fun x => ‖gradient mx x‖) := by
      have heq : (fun x => ‖gradient mx x‖) = fun x => √(‖gradient mx x‖ ^ 2) :=
        funext fun x => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]
      exact Real.continuous_sqrt.comp hgrad_sq_cont
    have hbm_cont : Continuous (fun x => ‖bx x‖ * ‖gradient mx x‖) :=
      hbx_cont.norm.mul hgrad_cont
    have hgm_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2 / mx x) :=
      hgrad_sq_cont.div hmx_cont fun x => ne_of_gt (hm_pos x t ht)
    have hb2m_cont : Continuous (fun x => ‖bx x‖ ^ 2 * mx x) :=
      (hbx_cont.norm.pow 2).mul hmx_cont
    have hg2m_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2 / (2 * mx x)) :=
      hgrad_sq_cont.div (continuous_const.mul hmx_cont)
        fun x => mul_ne_zero two_ne_zero (ne_of_gt (hm_pos x t ht))
    have hmono :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (‖bx x‖ * ‖gradient mx x‖ - ‖gradient mx x‖ ^ 2 / mx x)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          ((1 / 2) * (‖bx x‖ ^ 2 * mx x) - ‖gradient mx x‖ ^ 2 / (2 * mx x)) := by
      refine integral_cell_mono (hbm_cont.sub hgm_cont)
        ((continuous_const.mul hb2m_cont).sub hg2m_cont) fun x => ?_
      have hm0 : 0 < mx x := hm_pos x t ht
      have hsq : 0 ≤ (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / (2 * mx x) := by positivity
      have hid : ((1 / 2) * (‖bx x‖ ^ 2 * mx x) - ‖gradient mx x‖ ^ 2 / (2 * mx x)) -
          (‖bx x‖ * ‖gradient mx x‖ - ‖gradient mx x‖ ^ 2 / mx x) =
          (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / (2 * mx x) := by
        field_simp [ne_of_gt hm0]
        ring
      linarith
    rw [integral_cell_sub (f := fun x => ‖bx x‖ * ‖gradient mx x‖)
        (g := fun x => ‖gradient mx x‖ ^ 2 / mx x) hbm_cont hgm_cont,
      integral_cell_sub (f := fun x => (1 / 2) * (‖bx x‖ ^ 2 * mx x))
        (g := fun x => ‖gradient mx x‖ ^ 2 / (2 * mx x))
        (continuous_const.mul hb2m_cont) hg2m_cont,
      integral_const_mul] at hmono
    exact h49.trans hmono
  have hF_deriv_oo : ∀ s ∈ Ioo 0 T, HasDerivAt F (derivWithin F (Icc 0 T) s) s := fun s hs =>
    (hF_cd.differentiableOn (by decide) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hftc_F : (∫ t in (0 : ℝ)..T, derivWithin F (Icc 0 T) t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cd.continuousOn hF_deriv_oo
      hF'_int
  have hint_le :
      (∫ t in (0 : ℝ)..T, derivWithin F (Icc 0 T) t) ≤
        ∫ t in (0 : ℝ)..T, ((1 / 2) * B t - G t) :=
    intervalIntegral.integral_mono_on hT.le hF'_int ((hB_int.const_mul (1 / 2)).sub hG_int) hpt_t
  rw [hftc_F, intervalIntegral.integral_sub (hB_int.const_mul (1 / 2)) hG_int,
    intervalIntegral.integral_const_mul] at hint_le
  dsimp only [F, B, G] at hint_le
  linarith

/-! ### Proposition 4.8: Power-entropy gradient bound -/

/-- **Power-entropy gradient estimate for Fokker–Planck** (GPV, Chapter 4, §4.2, Proposition 4.8,
printed pp. 37–38, smooth positive unit-mass form as in Remark 4.9): for every `0 < α < 1`, there
exists `C > 0` depending only on `α` such that every positive `C^{2,1}` spatially periodic solution
`m > 0` of `m_t + div_x (b m) = Δ_x m` on `ℝ^d × [0, T]` (`0 < T`) with `C¹` spatially periodic
drift `b` and initial mass `∫_{euclideanCell d} m(·, 0) = 1` satisfies
`∫_0^T ∫_{euclideanCell d} ‖D (m^(α/2))‖² ≤ C + C ∫_0^T ∫_{euclideanCell d} ‖b‖² m^α`. -/
theorem fokker_planck_power_gradient_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} {T : ℝ}, 0 < T →
        ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
          {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)},
          ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
          ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
          (∀ x, ∀ t ∈ Set.Icc 0 T,
            derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
              ∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i
                  (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) = 1 →
          (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => (m (y, t)) ^ (α / 2)) x‖ ^ 2) ≤
            C + C * (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖b (x, t)‖ ^ 2 * (m (x, t)) ^ α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let c₁ : ℝ := α / (2 * (1 - α))
  let c₂ : ℝ := α ^ 2 / 4
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro d T hT m b hm hmx hm_per hm_pos hb hb_per hpde hmass0
  have hφ_cd : ContDiffOn ℝ 2 (fun z : ℝ => z ^ α) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hz => ne_of_gt hz)
  have hφ_d2 : ∀ {z : ℝ}, 0 < z →
      deriv (deriv (fun w : ℝ => w ^ α)) z = α * (α - 1) * z ^ (α - 2) := by
    intro z hz
    have hd1 : deriv (fun w : ℝ => w ^ α) =ᶠ[𝓝 z] fun w => α * w ^ (α - 1) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hw))).deriv
    rw [hd1.deriv_eq]
    have hd2 : HasDerivAt (fun w : ℝ => α * w ^ (α - 1))
        (α * ((α - 1) * z ^ ((α - 1) - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).const_mul α
    rw [hd2.deriv]
    have hexp : (α - 1) - 1 = α - 2 := by ring
    rw [hexp]
    ring
  obtain ⟨hF_cd, heq⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ_cd hpde
  let F : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, s)) ^ α
  let B : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, s)‖ ^ 2 * (m (x, s)) ^ α
  let G : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d, ‖gradient (fun y => (m (y, s)) ^ (α / 2)) x‖ ^ 2
  have hF'_cont : ContinuousOn (derivWithin F (Icc 0 T)) (Icc 0 T) :=
    hF_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hm_rpow_joint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (m p) ^ α)
      (Set.univ ×ˢ Icc 0 T) :=
    hm.continuousOn.rpow_const fun p hp => Or.inl (ne_of_gt (hm_pos p.1 p.2 hp.2))
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    continuousOn_cell_integral ((hb.continuousOn.norm.pow 2).mul hm_rpow_joint)
  have hgrad_sq_joint : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (fun y => m (y, p.2)) p.1‖ ^ 2)
      (Set.univ ×ˢ Icc 0 T) := by
    have hsum_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => m (y, p.2)) p.1) ^ 2)
        (Set.univ ×ˢ Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        (continuousOn_partialDeriv_slice_x hT hm i).pow 2
    exact hsum_cont.congr fun p _ => norm_sq_gradient_eq_sum_partialDeriv _ _
  have hG_integrand_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradient (fun y => (m (y, p.2)) ^ (α / 2)) p.1‖ ^ 2)
      (Set.univ ×ˢ Icc 0 T) := by
    have hcont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (α ^ 2 / 4) * (m p) ^ (α - 2) * ‖gradient (fun y => m (y, p.2)) p.1‖ ^ 2)
        (Set.univ ×ˢ Icc 0 T) :=
      (continuousOn_const.mul
        (hm.continuousOn.rpow_const fun p hp => Or.inl (ne_of_gt (hm_pos p.1 p.2 hp.2)))).mul
        hgrad_sq_joint
    refine hcont.congr fun p hp => ?_
    have hmx_diff : Differentiable ℝ (fun y => m (y, p.2)) :=
      ((hmx p.2 hp.2).of_le (m := 1) (by decide)).differentiable (by decide)
    exact norm_sq_gradient_rpow_eq hmx_diff (hm_pos p.1 p.2 hp.2)
  have hG_cont : ContinuousOn G (Icc 0 T) := continuousOn_cell_integral hG_integrand_cont
  have hF'_int : IntervalIntegrable (derivWithin F (Icc 0 T)) volume 0 T :=
    hF'_cont.intervalIntegrable_of_Icc hT.le
  have hB_int : IntervalIntegrable B volume 0 T := hB_cont.intervalIntegrable_of_Icc hT.le
  have hG_int : IntervalIntegrable G volume 0 T := hG_cont.intervalIntegrable_of_Icc hT.le
  have hpt_t : ∀ t ∈ Icc (0 : ℝ) T, G t ≤ c₁ * derivWithin F (Icc 0 T) t + c₂ * B t := by
    intro t ht
    have h46 := (heq t ht).2
    let mx : EuclideanSpace ℝ (Fin d) → ℝ := fun x => m (x, t)
    let bx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => b (x, t)
    have hmx_cd1 : ContDiff ℝ 1 mx := (hmx t ht).of_le (m := 1) (by decide)
    have hmx_diff : Differentiable ℝ mx := hmx_cd1.differentiable (by decide)
    have hmx_cont : Continuous mx := hmx_cd1.continuous
    have hbx_cont : Continuous bx := (contDiff_slice_x hb ht).continuous
    have hmx_pos : ∀ x, 0 < mx x := fun x => hm_pos x t ht
    have hgrad_sq_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2) := by
      have hsum_eq : (fun x => ‖gradient mx x‖ ^ 2) =
          fun x => ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i mx x) ^ 2 :=
        funext (norm_sq_gradient_eq_sum_partialDeriv mx)
      rw [hsum_eq]
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (((hmx t ht).fderiv_right (m := 1) (by decide)).clm_apply
        contDiff_const).continuous.pow 2
    have hinner_cont : Continuous (fun x => inner ℝ (gradient mx x) (bx x)) := by
      have heq_in : (fun x => inner ℝ (gradient mx x) (bx x)) =
          fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i mx x * bx x i :=
        funext fun x => inner_gradient_eq_sum_partialDeriv mx x (bx x)
      rw [heq_in]
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (((hmx t ht).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hbx_cont)
    have hψ_cont : Continuous (fun x => α * (α - 1) * (mx x) ^ (α - 2)) :=
      continuous_const.mul (hmx_cont.rpow_const fun x => Or.inl (ne_of_gt (hmx_pos x)))
    have hterm1 :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          mx x * deriv (deriv (fun w : ℝ => w ^ α)) (mx x) * inner ℝ (gradient mx x) (bx x)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hφ_d2 (hmx_pos x)])
    have hterm2 :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          deriv (deriv (fun w : ℝ => w ^ α)) (mx x) * ‖gradient mx x‖ ^ 2) =
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hφ_d2 (hmx_pos x)])
    have hF'_eq : derivWithin F (Icc 0 T) t =
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x) -
            (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2) := by
      dsimp only [F, mx, bx] at h46 hterm1 hterm2 ⊢
      rw [hterm1, hterm2] at h46
      rw [integral_cell_sub
        (f := fun x => mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x))
        (g := fun x => (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2)
        ((hmx_cont.mul hψ_cont).mul hinner_cont) (hψ_cont.mul hgrad_sq_cont)]
      linarith
    have hG_eq : G t = ∫ x in AnalysisBase.Domains.euclideanCell d,
        (α ^ 2 / 4) * (mx x) ^ (α - 2) * ‖gradient mx x‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun x =>
        norm_sq_gradient_rpow_eq hmx_diff (hmx_pos x))
    have hG_integrand_cont : Continuous (fun x =>
        (α ^ 2 / 4) * (mx x) ^ (α - 2) * ‖gradient mx x‖ ^ 2) :=
      (continuous_const.mul
        (hmx_cont.rpow_const fun x => Or.inl (ne_of_gt (hmx_pos x)))).mul hgrad_sq_cont
    have hB_integrand_cont : Continuous (fun x => ‖bx x‖ ^ 2 * (mx x) ^ α) :=
      (hbx_cont.norm.pow 2).mul (hmx_cont.rpow_const fun x => Or.inl (ne_of_gt (hmx_pos x)))
    have hrhs_cont : Continuous (fun x =>
        c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x) -
            (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2) +
          c₂ * (‖bx x‖ ^ 2 * (mx x) ^ α)) :=
      (continuous_const.mul
        (((hmx_cont.mul hψ_cont).mul hinner_cont).sub (hψ_cont.mul hgrad_sq_cont))).add
        (continuous_const.mul hB_integrand_cont)
    have hmono :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (α ^ 2 / 4) * (mx x) ^ (α - 2) * ‖gradient mx x‖ ^ 2) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x) -
              (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2) +
            c₂ * (‖bx x‖ ^ 2 * (mx x) ^ α)) := by
      refine integral_cell_mono hG_integrand_cont hrhs_cont fun x => ?_
      have hm0 : 0 < mx x := hmx_pos x
      have hcs : inner ℝ (gradient mx x) (bx x) ≤ ‖gradient mx x‖ * ‖bx x‖ :=
        real_inner_le_norm _ _
      have hrpow_a : (mx x) ^ α = (mx x) ^ (α - 2) * (mx x) ^ 2 := by
        rw [← Real.rpow_natCast (mx x) 2, ← Real.rpow_add hm0]
        congr 1
        ring
      have hcoeff_neg : c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2))) ≤ 0 := by
        have hneg : α * (α - 1) ≤ 0 := by nlinarith
        have hpos3 : 0 ≤ (mx x) ^ (α - 2) := (Real.rpow_pos_of_pos hm0 _).le
        have hprod_nonneg : 0 ≤ c₁ * mx x * (mx x) ^ (α - 2) := by positivity
        have heq_c : c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2))) =
            (c₁ * mx x * (mx x) ^ (α - 2)) * (α * (α - 1)) := by ring
        rw [heq_c]
        exact mul_nonpos_of_nonneg_of_nonpos hprod_nonneg hneg
      have hinner_bd :
          c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * (‖gradient mx x‖ * ‖bx x‖)) ≤
          c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x)) := by
        have hmul := mul_le_mul_of_nonpos_left hcs hcoeff_neg
        have hL : c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * (‖gradient mx x‖ * ‖bx x‖)) =
            (c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)))) * (‖gradient mx x‖ * ‖bx x‖) := by
          ring
        have hR : c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * inner ℝ (gradient mx x) (bx x)) =
            (c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)))) * inner ℝ (gradient mx x) (bx x) := by
          ring
        linarith
      have hsq : 0 ≤ (α ^ 2 / 4) * (mx x) ^ (α - 2) *
          (‖gradient mx x‖ - mx x * ‖bx x‖) ^ 2 := by
        have := Real.rpow_pos_of_pos hm0 (α - 2)
        positivity
      have hid :
          (c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) * (‖gradient mx x‖ * ‖bx x‖) -
              (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2) +
            c₂ * (‖bx x‖ ^ 2 * ((mx x) ^ (α - 2) * (mx x) ^ 2))) -
          (α ^ 2 / 4) * (mx x) ^ (α - 2) * ‖gradient mx x‖ ^ 2 =
          (α ^ 2 / 4) * (mx x) ^ (α - 2) * (‖gradient mx x‖ - mx x * ‖bx x‖) ^ 2 := by
        dsimp only [c₁, c₂]
        field_simp [ne_of_gt h1α]
        ring
      rw [hrpow_a]
      linarith
    rw [← hG_eq,
      integral_cell_add
        (f := fun x => c₁ * (mx x * (α * (α - 1) * (mx x) ^ (α - 2)) *
            inner ℝ (gradient mx x) (bx x) -
          (α * (α - 1) * (mx x) ^ (α - 2)) * ‖gradient mx x‖ ^ 2))
        (g := fun x => c₂ * (‖bx x‖ ^ 2 * (mx x) ^ α))
        (continuous_const.mul
          (((hmx_cont.mul hψ_cont).mul hinner_cont).sub (hψ_cont.mul hgrad_sq_cont)))
        (continuous_const.mul hB_integrand_cont),
      integral_const_mul, integral_const_mul, ← hF'_eq] at hmono
    exact hmono
  have hF_deriv_oo : ∀ s ∈ Ioo 0 T, HasDerivAt F (derivWithin F (Icc 0 T) s) s := fun s hs =>
    (hF_cd.differentiableOn (by decide) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hftc_F : (∫ t in (0 : ℝ)..T, derivWithin F (Icc 0 T) t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cd.continuousOn hF_deriv_oo
      hF'_int
  have hint_le :
      (∫ t in (0 : ℝ)..T, G t) ≤
        ∫ t in (0 : ℝ)..T, (c₁ * derivWithin F (Icc 0 T) t + c₂ * B t) :=
    intervalIntegral.integral_mono_on hT.le hG_int
      ((hF'_int.const_mul c₁).add (hB_int.const_mul c₂)) hpt_t
  rw [intervalIntegral.integral_add (hF'_int.const_mul c₁) (hB_int.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc_F] at hint_le
  -- Mass conservation at `t = T` via Proposition 4.4 with `φ(z) = z`.
  obtain ⟨hmass_cd, hmass_eq⟩ := fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb
    hb_per (φ := fun z : ℝ => z) contDiffOn_id hpde
  have hmass_T : (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, T)) = 1 := by
    let M : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s)
    have hM_deriv0 : ∀ s ∈ Ioo 0 T, HasDerivAt M 0 s := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have h46 := (hmass_eq s hs_Icc).2
      have hd2_id : deriv (deriv (fun z : ℝ => z)) = fun _ => 0 := by
        rw [deriv_id'', deriv_const']
      simp only [hd2_id, zero_mul, mul_zero, integral_zero, sub_zero, neg_zero] at h46
      have hd := (hmass_cd.differentiableOn (by decide) s hs_Icc).hasDerivWithinAt
      change HasDerivWithinAt M (derivWithin M (Icc 0 T) s) (Icc 0 T) s at hd
      rw [h46] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hmass_cd.continuousOn
      hM_deriv0 intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, hmass0] at hI
    linarith
  have hT_Icc : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hFT_le : F T ≤ 1 := by
    have hmT_cont : Continuous (fun x => m (x, T)) := (contDiff_slice_x hm hT_Icc).continuous
    have hmT_rpow_cont : Continuous (fun x => (m (x, T)) ^ α) :=
      hmT_cont.rpow_const fun x => Or.inl (ne_of_gt (hm_pos x T hT_Icc))
    have hle := integral_cell_mono
      (f := fun x => (m (x, T)) ^ α) (g := fun x => α * m (x, T) + (1 - α))
      hmT_rpow_cont ((continuous_const.mul hmT_cont).add continuous_const)
      fun x => rpow_le_linear_of_unit_interval (hm_pos x T hT_Icc) hα0 hα1
    rw [integral_cell_add (f := fun x => α * m (x, T)) (g := fun _ => (1 - α))
        (continuous_const.mul hmT_cont) continuous_const,
      integral_const_mul, hmass_T, integral_const_euclideanCell] at hle
    dsimp only [F]
    linarith
  have hF0_nonneg : 0 ≤ F 0 :=
    integral_nonneg fun x => (Real.rpow_pos_of_pos (hm_pos x 0 h0_Icc) α).le
  have hB_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, B t := by
    refine intervalIntegral.integral_nonneg hT.le fun t ht => ?_
    exact integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (hm_pos x t ht) α).le
  have hc1_le : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
  have hc2_le : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
  have h1 : c₁ * (F T - F 0) ≤ max c₁ c₂ := by
    calc c₁ * (F T - F 0) ≤ c₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hc₁.le
      _ = c₁ := mul_one c₁
      _ ≤ max c₁ c₂ := hc1_le
  have h2 : c₂ * (∫ t in (0 : ℝ)..T, B t) ≤ max c₁ c₂ * (∫ t in (0 : ℝ)..T, B t) :=
    mul_le_mul_of_nonneg_right hc2_le hB_nonneg
  dsimp only [G, B] at hint_le h2
  linarith

/-! ### Proposition 4.10: Sub-quadratic power Sobolev inequality on the torus -/

private theorem eLpNorm_two_le_rpow_mul_rpow {d : ℕ} {r q : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) (h2q : 2 < q)
    {f : UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (AnalysisBase.Domains.torusMeasure d)) :
    eLpNorm f 2 (AnalysisBase.Domains.torusMeasure d) ≤
      (eLpNorm f (ENNReal.ofReal r) (AnalysisBase.Domains.torusMeasure d)) ^
          ((q - 2) * r / (2 * (q - r))) *
        (eLpNorm f (ENNReal.ofReal q) (AnalysisBase.Domains.torusMeasure d)) ^
          ((2 - r) * q / (2 * (q - r))) := by
  let θ : ℝ := (q - 2) * r / (2 * (q - r))
  let θ' : ℝ := (2 - r) * q / (2 * (q - r))
  have hqr : 0 < q - r := by linarith
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have hq2 : 0 < q - 2 := by linarith
    positivity
  have hθ'_pos : 0 < θ' := by
    dsimp only [θ']
    have h2r : 0 < 2 - r := by linarith
    have hq0 : 0 < q := by linarith
    positivity
  have hθ_sum : θ + θ' = 1 := by
    dsimp only [θ, θ']
    field_simp [hqr.ne']
    ring
  let p₁ : ℝ := r / (2 * θ)
  let p₂ : ℝ := q / (2 * θ')
  have hp₁_gt : 1 < p₁ := by
    dsimp only [p₁, θ]
    have hq2 : 0 < q - 2 := by linarith
    rw [one_lt_div (by positivity)]
    have hsimp : 2 * ((q - 2) * r / (2 * (q - r))) = (q - 2) * r / (q - r) := by
      field_simp [hqr.ne']
    rw [hsimp, div_lt_iff₀ hqr]
    nlinarith
  have hp₂_gt : 1 < p₂ := by
    dsimp only [p₂, θ']
    have h2r : 0 < 2 - r := by linarith
    have hq0 : 0 < q := by linarith
    rw [one_lt_div (by positivity)]
    have hsimp : 2 * ((2 - r) * q / (2 * (q - r))) = (2 - r) * q / (q - r) := by
      field_simp [hqr.ne']
    rw [hsimp, div_lt_iff₀ hqr]
    nlinarith
  have hconj : Real.HolderConjugate p₁ p₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp₁_gt, ?_⟩
    dsimp only [p₁, p₂, θ, θ']
    have hq0 : 0 < q := by linarith
    have hq2 : 0 < q - 2 := by linarith
    have h2r : 0 < 2 - r := by linarith
    field_simp [hr0.ne', hq0.ne', hqr.ne', hq2.ne', h2r.ne']
    ring
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf,
    eLpNorm_eq_eLpNorm' hr_ne0 ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_eLpNorm' hq_ne0 ENNReal.ofReal_ne_top hf]
  simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hq0.le]
  have hsplit : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) =
      fun x => ‖f x‖ₑ ^ (2 * θ) * ‖f x‖ₑ ^ (2 * θ') := by
    funext x
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (2 * θ) (2 * θ')
      (by positivity) (by positivity)]
    congr 1
    linarith [hθ_sum]
  rw [hsplit]
  have hg_meas : AEMeasurable (fun x => ‖f x‖ₑ ^ (2 * θ)) (AnalysisBase.Domains.torusMeasure d) :=
    hf.enorm.pow_const _
  have hh_meas : AEMeasurable (fun x => ‖f x‖ₑ ^ (2 * θ')) (AnalysisBase.Domains.torusMeasure d) :=
    hf.enorm.pow_const _
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (AnalysisBase.Domains.torusMeasure d) hconj
    hg_meas hh_meas
  have hpow1 : (fun x => (‖f x‖ₑ ^ (2 * θ)) ^ p₁) = fun x => ‖f x‖ₑ ^ r := by
    funext x
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp only [p₁]
    field_simp [hθ_pos.ne']
  have hpow2 : (fun x => (‖f x‖ₑ ^ (2 * θ')) ^ p₂) = fun x => ‖f x‖ₑ ^ q := by
    funext x
    rw [← ENNReal.rpow_mul]
    congr 1
    dsimp only [p₂]
    field_simp [hθ'_pos.ne']
  rw [hpow1, hpow2] at hholder
  have hmono := ENNReal.rpow_le_rpow hholder (by positivity : (0 : ℝ) ≤ 1 / 2)
  dsimp only [Pi.mul_apply] at hmono
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hmono
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hmono
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have he1 : 1 / p₁ * (1 / 2) = 1 / r * θ := by
    dsimp only [p₁]
    field_simp [hr0.ne', hθ_pos.ne']
  have he2 : 1 / p₂ * (1 / 2) = 1 / q * θ' := by
    dsimp only [p₂]
    field_simp [hq0.ne', hθ'_pos.ne']
  rw [he1, he2] at hmono
  exact hmono

/-- **Sub-quadratic power Sobolev inequality on the torus** (GPV, Chapter 4, §4.2, Proposition 4.10,
printed pp. 38–39): for `d ≥ 3` (with critical exponent `2* = 2d / (d - 2)`) and any `0 < r < 2`,
there exists `C > 0` (depending on `d` and `r`) such that every `u ∈ W^{1,2}(𝕋^d)` satisfies
`‖u‖_{L^{2*}(𝕋^d)} ≤ C (‖Du‖_{L²(𝕋^d)} + ‖u‖_{L^r(𝕋^d)})`. -/
theorem torus_sobolev_subquadratic_power_bound {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : AnalysisBase.Sobolev.Torus.W1p d 2,
        eLpNorm (AnalysisBase.Sobolev.Torus.value u)
            (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2)))
            (AnalysisBase.Domains.torusMeasure d) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal
                (Real.sqrt (∑ i : Fin d, ‖AnalysisBase.Sobolev.Torus.gradient i u‖ ^ 2)) +
              eLpNorm (AnalysisBase.Sobolev.Torus.value u) (ENNReal.ofReal r)
                (AnalysisBase.Domains.torusMeasure d)) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  let q : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have h2q : 2 < q := by
    dsimp only [q]
    rw [lt_div_iff₀ hd2_pos]
    linarith
  have hq0 : 0 < q := by linarith
  have h2d : (2 : ℝ≥0∞) < (d : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num]
    exact_mod_cast (by omega : 2 < d)
  obtain ⟨Cs, hCs_pos, h_emb⟩ :=
    AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical (d := d) (p := 2) h2d
  have hq_eq : (d : ℝ≥0∞) * 2 / ((d : ℝ≥0∞) - 2) = ENNReal.ofReal q := by
    have hnum : (d : ℝ≥0∞) * 2 = ENNReal.ofReal (2 * (d : ℝ)) := by
      rw [mul_comm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    have hden : (d : ℝ≥0∞) - 2 = ENNReal.ofReal ((d : ℝ) - 2) := by
      rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hd2_pos]
  let θ : ℝ := (q - 2) * r / (2 * (q - r))
  let θ' : ℝ := (2 - r) * q / (2 * (q - r))
  have hqr : 0 < q - r := by linarith
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have hq2 : 0 < q - 2 := by linarith
    positivity
  have hθ'_pos : 0 < θ' := by
    dsimp only [θ']
    have h2r : 0 < 2 - r := by linarith
    positivity
  have hθ_sum : θ + θ' = 1 := by
    dsimp only [θ, θ']
    field_simp [hqr.ne']
    ring
  let C : ℝ := max (2 * Cs) ((2 * Cs) ^ (1 / θ))
  have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C, hC_pos, fun u => ?_⟩
  obtain ⟨hmem_q, hnorm_q⟩ := h_emb u
  rw [hq_eq] at hmem_q hnorm_q
  let μ := AnalysisBase.Domains.torusMeasure d
  let f : UnitAddTorus (Fin d) → ℝ := AnalysisBase.Sobolev.Torus.value u
  have hf_meas : AEStronglyMeasurable f μ :=
    Lp.aestronglyMeasurable (AnalysisBase.Sobolev.Torus.value u)
  let A : ℝ := (eLpNorm f (ENNReal.ofReal q) μ).toReal
  let B : ℝ := (eLpNorm f (ENNReal.ofReal r) μ).toReal
  let G : ℝ := Real.sqrt (∑ i : Fin d, ‖AnalysisBase.Sobolev.Torus.gradient i u‖ ^ 2)
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
  have hG_nonneg : 0 ≤ G := Real.sqrt_nonneg _
  have hA_ne_top : eLpNorm f (ENNReal.ofReal q) μ ≠ ⊤ := hmem_q.eLpNorm_ne_top
  have hB_ne_top : eLpNorm f (ENNReal.ofReal r) μ ≠ ⊤ := by
    have hr_le : ENNReal.ofReal r ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hr2.le
    exact ne_top_of_le_ne_top (Lp.memLp (AnalysisBase.Sobolev.Torus.value u)).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hr_le)
  have hA_le_emb : A ≤ Cs * ‖u‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hnorm_q
    rwa [← ENNReal.ofReal_mul hCs_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg hCs_pos.le (norm_nonneg _))] at h
  have hu_le : ‖u‖ ≤ ‖AnalysisBase.Sobolev.Torus.value u‖ + G := by
    rw [AnalysisBase.Sobolev.Torus.norm_eq]
    refine max_le (le_add_of_nonneg_right hG_nonneg) ?_
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hG_nonneg)).mpr fun i => ?_
    have hi_le : ‖AnalysisBase.Sobolev.Torus.gradient i u‖ ≤ G := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum
        (f := fun j : Fin d => ‖AnalysisBase.Sobolev.Torus.gradient j u‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [norm_nonneg (AnalysisBase.Sobolev.Torus.value u)]
  have hL2_interp : ‖AnalysisBase.Sobolev.Torus.value u‖ ≤ B ^ θ * A ^ θ' := by
    have h_en := eLpNorm_two_le_rpow_mul_rpow hr0 hr2 h2q hf_meas
    have hrhs_ne_top :
        (eLpNorm f (ENNReal.ofReal r) μ) ^ θ * (eLpNorm f (ENNReal.ofReal q) μ) ^ θ' ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ_pos.le hB_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hθ'_pos.le hA_ne_top)
    have h_tr := ENNReal.toReal_mono hrhs_ne_top h_en
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h_tr
    rw [Lp.norm_def]
    exact h_tr
  have hyoung : Cs * (B ^ θ * A ^ θ') ≤ (1 / 2) * (2 * Cs) ^ (1 / θ) * B + (1 / 2) * A := by
    have h2Cs_pos : 0 < 2 * Cs := by positivity
    have hw := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le hθ'_pos.le
      (mul_nonneg (Real.rpow_nonneg h2Cs_pos.le (1 / θ)) hB_nonneg) hA_nonneg hθ_sum
    have hprod : ((2 * Cs) ^ (1 / θ) * B) ^ θ * A ^ θ' = (2 * Cs) * (B ^ θ * A ^ θ') := by
      rw [Real.mul_rpow (Real.rpow_nonneg h2Cs_pos.le _) hB_nonneg,
        ← Real.rpow_mul h2Cs_pos.le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one, mul_assoc]
    rw [hprod] at hw
    have hθ_le1 : θ ≤ 1 := by linarith
    have hθ'_le1 : θ' ≤ 1 := by linarith
    have hterm1 : θ * ((2 * Cs) ^ (1 / θ) * B) ≤ (2 * Cs) ^ (1 / θ) * B :=
      mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg h2Cs_pos.le _) hB_nonneg) hθ_le1
    have hterm2 : θ' * A ≤ A := mul_le_of_le_one_left hA_nonneg hθ'_le1
    linarith
  have hA_bound : A ≤ C * (G + B) := by
    have hstep1 : A ≤ Cs * (B ^ θ * A ^ θ' + G) :=
      hA_le_emb.trans (mul_le_mul_of_nonneg_left (hu_le.trans (add_le_add hL2_interp le_rfl))
        hCs_pos.le)
    have hstep2 : (1 / 2) * A ≤ Cs * G + (1 / 2) * (2 * Cs) ^ (1 / θ) * B := by
      linarith
    have hstep3 : A ≤ (2 * Cs) * G + (2 * Cs) ^ (1 / θ) * B := by linarith
    have hC1 : 2 * Cs ≤ C := le_max_left _ _
    have hC2 : (2 * Cs) ^ (1 / θ) ≤ C := le_max_right _ _
    nlinarith
  rw [← ENNReal.ofReal_toReal hA_ne_top, ← ENNReal.ofReal_toReal hB_ne_top,
    ← ENNReal.ofReal_add hG_nonneg hB_nonneg, ← ENNReal.ofReal_mul hC_pos.le]
  exact ENNReal.ofReal_le_ofReal hA_bound

end PDEBase.FokkerPlanck
