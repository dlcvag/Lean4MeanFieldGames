/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.TimeDependentExistence.FirstOrderEnergy
import MFG.TimeDependentExistence.FirstOrderComplements
import MFG.TimeDependentExistence.SecondOrderEnergy
import PDEBase.FokkerPlanck.ClassicalBasics
import AnalysisBase.Sobolev.TorusSobolevEmbedding
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Torus helpers and the `L¹` bound on `D(m Du)`

First part of `MFG.TimeDependentExistence.SecondOrderComplements`: the torus calculus and measure
helpers (those used by the second part are public) and Proposition 6.12, the uniform space-time
`L¹` bound on `D(m Du)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset AnalysisBase.Domains AnalysisBase.Sobolev
open scoped ENNReal ContDiff Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell measurableSet_euclideanCell)

namespace MFG.TimeDependentExistence

/-! ### Private torus calculus and measure helpers -/

/-- The fundamental cell `euclideanCell d` has volume one. -/
theorem volume_real_euclideanCell (d : ℕ) : volume.real (euclideanCell d) = 1 := by
  have hlift := integral_lift d (fun _ : UnitAddTorus (Fin d) => (1 : ℝ))
  simp [torusMeasure, Measure.real] at hlift
  exact hlift.symm

private theorem continuousOn_cell_integral {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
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

private theorem integrableOn_cell_slice {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun x => g (x, t)) (euclideanCell d) :=
  integrableOn_euclideanCell (continuousOn_univ.mp
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, ht⟩))

private theorem contDiff_partialDeriv_slice {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => partialDeriv i (f p.2) p.1) := by
  have hf' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f p.2 p.1) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) p
        (EuclideanSpace.single i 1, 0)) :=
    (hf'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) p
        (EuclideanSpace.single i 1, 0)) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ => partialDeriv i (f p.2) p.1 := by
    funext p
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hcomp := (hf'.differentiable (by simp) p).hasFDerivAt.comp p.1 hinl
    have hfun : (fun y => f p.2 y) =
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ => f q.2 q.1) ∘ fun y => (y, p.2) := rfl
    change _ = fderiv ℝ (fun y => f p.2 y) p.1 (EuclideanSpace.single i 1)
    rw [hfun, hcomp.fderiv]
    rfl
  rwa [heq] at hfd

/-- Partial derivatives of a smooth function are smooth. -/
theorem contDiff_partialDeriv_smooth {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Partial derivatives of a smooth function commute. -/
theorem partialDeriv_comm_smooth {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hsym := (hf.of_le (m := 2) (by decide)).contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by decide)) x
  have h1 : partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    unfold partialDeriv
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      hd.hasFDerivAt
    exact congrArg (fun A => A (EuclideanSpace.single i 1)) hclm.fderiv
  have h2 : partialDeriv j (partialDeriv i f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    unfold partialDeriv
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hd.hasFDerivAt
    exact congrArg (fun A => A (EuclideanSpace.single j 1)) hclm.fderiv
  rw [h1, h2]
  exact hsym.eq _ _

/-- The Leibniz rule for partial derivatives of a product of smooth functions. -/
theorem partialDeriv_mul_smooth {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The squared norm of the gradient is the sum of the squared partial derivatives. -/
theorem norm_sq_gradient_eq_sum_partialDeriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 = ∑ i : Fin d, (partialDeriv i f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : gradient f x i = partialDeriv i f x := by
    have h1 : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]; simp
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
    unfold gradient; rw [hcomp.fderiv, map_smul]
  rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsq : (1 / (2 * Real.sqrt (f x))) ^ 2 = 1 / (4 * f x) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hx.le]; ring
  rw [hsq]; ring

/-- The lower bound `-1 ≤ z log z` for `z > 0`. -/
theorem neg_one_le_mul_log {z : ℝ} (hz : 0 < z) : -1 ≤ z * Real.log z := by
  have h1 : Real.log (1 / z) ≤ 1 / z - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)
  rw [one_div, Real.log_inv] at h1
  have h2 : z * (-Real.log z) ≤ z * (z⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hz.le
  have h3 : z * (z⁻¹ - 1) = 1 - z := by field_simp [hz.ne']
  linarith

/-- A continuous periodic function on `ℝᵈ` is bounded. -/
theorem periodic_sup_abs_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  have hK_ne : ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1}).Nonempty :=
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hmax⟩ := (isCompact_closedCell d).exists_isMaxOn hK_ne hf_cont.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
  let k : Fin d → ℤ := fun i => -⌊x i⌋
  let y : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
  have hyK : y ∈ {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
    intro i
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  have hfy : f y = f x := hf_per k x
  simpa [hfy] using hmax hyK

/-! ### Proposition 6.12: Uniform space-time `L¹` bound on `D(m Du)` -/

/-- **Uniform space-time `L¹` bound on `D(m Du)`** (GPV, Chapter 6, §6.5, Proposition 6.12,
printed p. 65).

For classical smooth periodic solutions `(u, m)` of the parabolic mean-field game `(6.2)`–`(6.3)`
with viscosity `ε = 1` and power coupling `F(m) = m^α` (`α > 0`) on `ℝ^d × [0, T]` (`0 < T`),
there exists a constant `C > 0` depending only on `(V, uT, m0, α, T)` such that for every pair
of coordinate directions `i, j : Fin d`,
$$\int_0^T \int_{\mathbb{T}^d} \bigl|D_{x_i}\bigl(m(t, x)\,D_{x_j} u(t, x)\bigr)\bigr|\,dx\,dt
  \le C.$$ -/
theorem timeDependent_mfg_div_flux_l1_bound {d : ℕ}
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
      ∀ i j : Fin d,
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          |partialDeriv i (fun y => m t y * partialDeriv j (u t) y) x|) ≤ C := by
  let F : ℝ → ℝ := fun z => z ^ α
  have hF_smooth : ContDiffOn ℝ ∞ F (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hz => ne_of_gt hz
  have hF_cont : ContinuousOn F (Ioi 0) := hF_smooth.continuousOn
  have hF_lower : ∀ z > 0, -(0 : ℝ) ≤ z * F z := fun z hz => by
    simp only [neg_zero]
    exact mul_nonneg hz.le (Real.rpow_nonneg hz.le α)
  have hF_pt : ∀ z > 0, F z ≤ (2 : ℝ) ^ α + (1 / 2 : ℝ) * (z * F z) := by
    intro z hz
    rcases le_total z 2 with hle | hge
    · have h1 : z ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hz.le hle hα.le
      have h2 : 0 ≤ (1 / 2 : ℝ) * (z * z ^ α) :=
        mul_nonneg (by norm_num) (mul_nonneg hz.le (Real.rpow_nonneg hz.le α))
      dsimp only [F]; linarith
    · have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
      have h2 : z ^ α ≤ (1 / 2 : ℝ) * (z * z ^ α) := by
        have hza : 0 ≤ z ^ α := Real.rpow_nonneg hz.le α
        nlinarith
      dsimp only [F]; linarith
  have hF_cond : ∀ ρ : SmoothPeriodic d, (∀ x, 0 < ρ x) →
      (∫ x in euclideanCell d, ρ x) = 1 →
      (∫ x in euclideanCell d, F (ρ x)) ≤
        (2 : ℝ) ^ α + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x) := by
    intro ρ hρ_pos _
    have hFρ_cont : Continuous (fun x => F (ρ x)) :=
      hF_cont.comp_continuous ρ.smooth.continuous hρ_pos
    have hρF_cont : Continuous (fun x => ρ x * F (ρ x)) := ρ.smooth.continuous.mul hFρ_cont
    have hrhs_eq : (2 : ℝ) ^ α + (1 / 2 : ℝ) * ∫ x in euclideanCell d, ρ x * F (ρ x) =
        ∫ x in euclideanCell d, ((2 : ℝ) ^ α + (1 / 2 : ℝ) * (ρ x * F (ρ x))) := by
      rw [integral_add (integrableOn_euclideanCell continuous_const)
        ((integrableOn_euclideanCell hρF_cont).const_mul _),
        integral_const_mul, setIntegral_const, volume_real_euclideanCell d, smul_eq_mul, one_mul]
    rw [hrhs_eq]
    exact setIntegral_mono_on (integrableOn_euclideanCell hFρ_cont)
      ((integrableOn_euclideanCell continuous_const).add
        ((integrableOn_euclideanCell hρF_cont).const_mul _))
      (measurableSet_euclideanCell d) fun x _ => hF_pt (ρ x) (hρ_pos x)
  obtain ⟨C₁, hC₁_pos, hE₁⟩ := timeDependent_first_order_energy_bound V uT m0 F ((2 : ℝ) ^ α) 1 T
    zero_le_one hT hm0_pos hm0_mass hF_cont hF_cond
  obtain ⟨C₂, hC₂_pos, hE₂⟩ := timeDependent_mfg_grad_log_sqrt_bound V uT m0 F ((2 : ℝ) ^ α) 0 T
    hT hm0_pos hm0_mass hF_cont hF_lower hF_cond
  obtain ⟨C₃, hC₃_pos, hE₃⟩ := timeDependent_second_order_energy_bound hT V uT m0 hm0_mass
  -- Uniform lower and upper constants for `∫ |u(0, x)| dx` (Remark 6.11).
  let MuT : ℝ := sSup (Set.range fun y => |uT y|)
  let MV : ℝ := sSup (Set.range fun y => |V y|)
  have hMuT_nn : 0 ≤ MuT := by
    obtain ⟨M, _, hM⟩ := periodic_sup_abs_bound uT.smooth.continuous uT.periodic
    exact (abs_nonneg (uT 0)).trans (le_csSup ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ ⟨0, rfl⟩)
  have hMV_nn : 0 ≤ MV := by
    obtain ⟨M, _, hM⟩ := periodic_sup_abs_bound V.smooth.continuous V.periodic
    exact (abs_nonneg (V 0)).trans (le_csSup ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ ⟨0, rfl⟩)
  have hV_le_MV : ∀ y, |V y| ≤ MV := by
    obtain ⟨M, _, hM⟩ := periodic_sup_abs_bound V.smooth.continuous V.periodic
    exact fun y => le_csSup ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩ ⟨y, rfl⟩
  let L : ℝ := MuT + T * MV
  let U : ℝ := (∫ x in euclideanCell d, uT x) + T * MV + T * (2 : ℝ) ^ α + (1 / 2 : ℝ) * C₁
  let Cu0 : ℝ := max (U + 2 * L) 0
  let C_tot : ℝ := 2 * C₂ + C₁ + T / 2 + (C₃ + C₃ * Cu0) / 2
  have hC_tot_pos : 0 < C_tot := by
    have hCu0 : 0 ≤ Cu0 := le_max_right _ _
    have h1 : 0 ≤ C₃ * Cu0 := mul_nonneg hC₃_pos.le hCu0
    dsimp only [C_tot]
    linarith
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0 hhj hfp i j
  have hE1_u := hE₁ u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0
    (fun t ht x => by simpa [F] using hhj t ht x) (fun t ht x => by simpa using hfp t ht x)
  have hE2_u := hE₂ u m hu_sm hm_sm hu_per hm_per hm_pos huT hm0 hhj hfp
  have hE3_u := hE₃ 1 F u m hF_smooth hu_sm hm_sm hu_per hm_per hm_pos
    (fun t ht x => by simpa [F] using hhj t ht x)
    (fun t ht x => by simpa using hfp t ht x) huT hm0
  -- Mass conservation: `∫ m(t, x) dx = 1` for all `t ∈ [0, T]`.
  have hmass : ∀ t ∈ Icc 0 T, (∫ x in euclideanCell d, m t x) = 1 := by
    let m' : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => m p.2 p.1
    let b' : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
      fun p => WithLp.toLp 2 (fun k => -partialDeriv k (u p.2) p.1)
    have hm'_sm : ContDiff ℝ ∞ m' := hm_sm.comp (contDiff_snd.prodMk contDiff_fst)
    have hb'_sm : ContDiff ℝ ∞ b' :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun k => (contDiff_partialDeriv_slice hu_sm k).neg)
    have hmc := PDEBase.FokkerPlanck.fokker_planck_mass_conservation hT
      ((hm'_sm.of_le (m := 1) (by decide)).contDiffOn)
      (fun t _ => (hm'_sm.comp (contDiff_id.prodMk contDiff_const)).of_le (m := 2) (by decide))
      hm_per ((hb'_sm.of_le (m := 1) (by decide)).contDiffOn)
      (fun t ht k x => by
        ext l
        change -partialDeriv l (u t) (x + WithLp.toLp 2 (fun r => (k r : ℝ))) =
          -partialDeriv l (u t) x
        rw [(hu_per t ht).partialDeriv l k x])
      (fun x t ht => by
        have hmt_diff : DifferentiableAt ℝ (fun s => m s x) t :=
          (hm_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
        have hdw : derivWithin (fun s => m' (x, s)) (Icc 0 T) t = deriv (fun s => m s x) t :=
          hmt_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
        have hdiv : ∀ k : Fin d,
            partialDeriv k (fun y => b' (y, t) k * m' (y, t)) x =
              -partialDeriv k (fun y => m t y * partialDeriv k (u t) y) x := by
          intro k
          have hfun : (fun y => b' (y, t) k * m' (y, t)) =
              fun y => -(m t y * partialDeriv k (u t) y) := by
            funext y; dsimp only [b', m']; ring
          rw [hfun]; unfold partialDeriv; rw [fderiv_fun_neg]; simp
        rw [hdw]; simp_rw [hdiv]; rw [Finset.sum_neg_distrib]
        linarith [hfp t ht x])
      hm0
    intro t ht
    rw [hmc t ht, hm0_mass]
  -- Bound `∫ |u(0, x)| dx ≤ Cu0` via `valueFunction_lower_bound` and integrating the HJ equation.
  have hu0_l1 : (∫ x in euclideanCell d, |u 0 x|) ≤ Cu0 := by
    have hu0_lower : ∀ x, -L ≤ u 0 x := by
      intro x
      have hlb := valueFunction_lower_bound u m V uT F 1 T zero_le_one hu_sm hu_per hm_pos
        (fun s hs => Real.rpow_nonneg hs.le α) huT
        (fun t ht y => by simpa [F] using hhj t ht y) ⟨le_rfl, hT.le⟩ x
      dsimp only [L, MuT, MV]
      linarith
    have hu0_upper : (∫ x in euclideanCell d, u 0 x) ≤ U := by
      -- Integrate `-u_t` over `[0, T] × euclideanCell d` via FTC + Fubini.
      have hut_sm : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          deriv (fun s => u s p.1) p.2) := by
        have hu' : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => u p.2 p.1) :=
          hu_sm.comp (contDiff_snd.prodMk contDiff_fst)
        have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => u q.2 q.1) p (0, 1)) :=
          (hu'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × ℝ => u q.2 q.1) p (0, 1)) =
            fun p : EuclideanSpace ℝ (Fin d) × ℝ => deriv (fun s => u s p.1) p.2 := by
          funext p
          have hpath : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
            (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
          exact ((hu'.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv.symm
        rwa [heq] at hfd
      have hftc_u : (∫ x in euclideanCell d, u 0 x) - (∫ x in euclideanCell d, uT x) =
          ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (-deriv (fun s => u s x) t) := by
        have hpt : ∀ x, u 0 x - uT x = ∫ t in Ioc 0 T, (-deriv (fun s => u s x) t) := by
          intro x
          have hu_slice : ContDiff ℝ ∞ (fun s => u s x) :=
            hu_sm.comp (contDiff_id.prodMk contDiff_const)
          have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
            hu_slice.continuous.continuousOn
            (fun t _ => (hu_slice.differentiable (by simp) t).hasDerivAt)
            ((hu_slice.continuous_deriv (by simp)).intervalIntegrable 0 T)
          rw [intervalIntegral.integral_of_le hT.le, huT x] at hI
          rw [integral_neg, hI]
          ring
        have hu0_int : IntegrableOn (fun x => u 0 x) (euclideanCell d) :=
          integrableOn_euclideanCell (hu_sm.comp (contDiff_const.prodMk contDiff_id)).continuous
        have huT_int : IntegrableOn (fun x => uT x) (euclideanCell d) :=
          integrableOn_euclideanCell uT.smooth.continuous
        have hdiff : (∫ x in euclideanCell d, u 0 x) - (∫ x in euclideanCell d, uT x) =
            ∫ x in euclideanCell d, ∫ t in Ioc 0 T, (-deriv (fun s => u s x) t) := by
          rw [← integral_sub hu0_int huT_int]
          exact integral_congr_ae (Filter.Eventually.of_forall hpt)
        let K := {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
        have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => -deriv (fun s => u s p.1)
            p.2)
            ((volume.restrict (euclideanCell d)).prod (volume.restrict (Ioc 0 T))) := by
          rw [Measure.prod_restrict]
          exact (hut_sm.continuous.neg.continuousOn.integrableOn_compact
            ((isCompact_closedCell d).prod isCompact_Icc)).mono_set
            fun p hp => ⟨fun k => Ioc_subset_Icc_self (hp.1 k), Ioc_subset_Icc_self hp.2⟩
        rw [hdiff, (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod),
          intervalIntegral.integral_of_le hT.le]
      -- Bound `∫ (-u_t) dx ≤ MV + 2^α + (1/2) ∫ m F(m) dx` at each `t ∈ [0, T]`.
      have hslice_le : ∀ t ∈ Icc 0 T,
          (∫ x in euclideanCell d, (-deriv (fun s => u s x) t)) ≤
            MV + (2 : ℝ) ^ α + (1 / 2 : ℝ) *
              ∫ x in euclideanCell d,
                ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                  m t x * F (m t x)) := by
        intro t ht
        have hut_sm_x : ContDiff ℝ ∞ (u t) := hu_sm.comp (contDiff_const.prodMk contDiff_id)
        have hlap0 : (∫ x in euclideanCell d,
            ∑ k : Fin d, partialDeriv k (partialDeriv k (u t)) x) = 0 := by
          rw [integral_finsetSum Finset.univ fun k _ =>
            integrableOn_euclideanCell
              (contDiff_partialDeriv_smooth (contDiff_partialDeriv_smooth hut_sm_x k) k).continuous]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hper_k := (hu_per t ht).partialDeriv k
          let φk : SmoothPeriodic d :=
            ⟨partialDeriv k (u t), contDiff_partialDeriv_smooth hut_sm_x k, hper_k⟩
          let h1 : SmoothPeriodic d := ⟨fun _ => 1, contDiff_const, fun _ _ => rfl⟩
          have hibp := periodic_cell_integration_by_parts φk.smooth h1.smooth φk.periodic
            h1.periodic k
          simp only [h1, mul_one, partialDeriv, fderiv_const_apply,
            ContinuousLinearMap.zero_apply, mul_zero, integral_zero, neg_zero] at hibp
          exact hibp
        have hpt_ut : ∀ x, -deriv (fun s => u s x) t =
            (∑ k : Fin d, partialDeriv k (partialDeriv k (u t)) x) +
              (F (m t x) - (∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2 - V x) := by
          intro x; dsimp only [F]; linarith [hhj t ht x]
        have hcont_rem : Continuous (fun x =>
            F (m t x) - (∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2 - V x) :=
          ((hF_cont.comp_continuous (hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous
            (hm_pos t ht)).sub
            ((continuous_finsetSum Finset.univ fun k _ =>
              (contDiff_partialDeriv_smooth hut_sm_x k).continuous.pow 2).div_const 2)).sub
            V.smooth.continuous
        have hcont_lap : Continuous (fun x =>
            ∑ k : Fin d, partialDeriv k (partialDeriv k (u t)) x) :=
          continuous_finsetSum Finset.univ fun k _ =>
            (contDiff_partialDeriv_smooth (contDiff_partialDeriv_smooth hut_sm_x k) k).continuous
        have heq_rem : (∫ x in euclideanCell d, (-deriv (fun s => u s x) t)) =
            ∫ x in euclideanCell d,
              (F (m t x) - (∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2 - V x) := by
          simp_rw [hpt_ut]
          rw [integral_add (integrableOn_euclideanCell hcont_lap)
            (integrableOn_euclideanCell hcont_rem), hlap0, zero_add]
        rw [heq_rem]
        have hcont_rhs : Continuous (fun x =>
            MV + (2 : ℝ) ^ α + (1 / 2 : ℝ) *
              ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                m t x * F (m t x))) :=
          continuous_const.add (continuous_const.mul
            ((((hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous.add
                m0.smooth.continuous).mul
              ((continuous_finsetSum Finset.univ fun k _ =>
                (contDiff_partialDeriv_smooth hut_sm_x k).continuous.pow 2).div_const 2)).add
              ((hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous.mul
                (hF_cont.comp_continuous
                  (hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous (hm_pos t ht)))))
        have hrhs_eq : MV + (2 : ℝ) ^ α + (1 / 2 : ℝ) *
            ∫ x in euclideanCell d,
              ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                m t x * F (m t x)) =
            ∫ x in euclideanCell d, (MV + (2 : ℝ) ^ α + (1 / 2 : ℝ) *
              ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                m t x * F (m t x))) := by
          have hint_en : IntegrableOn (fun x =>
              (m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                m t x * F (m t x)) (euclideanCell d) :=
            integrableOn_euclideanCell
              ((((hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous.add
                  m0.smooth.continuous).mul
                ((continuous_finsetSum Finset.univ fun k _ =>
                  (contDiff_partialDeriv_smooth hut_sm_x k).continuous.pow 2).div_const 2)).add
                ((hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous.mul
                  (hF_cont.comp_continuous
                    (hm_sm.comp (contDiff_const.prodMk contDiff_id)).continuous (hm_pos t ht))))
          rw [integral_add (integrableOn_euclideanCell continuous_const) (hint_en.const_mul _),
            integral_const_mul, setIntegral_const, volume_real_euclideanCell d, smul_eq_mul,
                one_mul]
        rw [hrhs_eq]
        refine setIntegral_mono_on (integrableOn_euclideanCell hcont_rem)
          (integrableOn_euclideanCell hcont_rhs) (measurableSet_euclideanCell d) fun x _ => ?_
        have hF_le := hF_pt (m t x) (hm_pos t ht x)
        have hdu_nn : 0 ≤ (∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2 :=
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        have hm_nn : 0 ≤ m t x + m0 x := add_nonneg (hm_pos t ht x).le (hm0_pos x).le
        have hVx : -MV ≤ V x := by linarith [(abs_le.mp (hV_le_MV x)).1]
        nlinarith
      -- Integrate `hslice_le` over `0..T`.
      have hen_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (m p.2 p.1 + m0 p.1) * ((∑ k : Fin d, (partialDeriv k (u p.2) p.1) ^ 2) / 2) +
            m p.2 p.1 * F (m p.2 p.1)) (Set.univ ×ˢ Icc 0 T) :=
        (((hm_sm.comp (contDiff_snd.prodMk contDiff_fst)).continuous.add
            (m0.smooth.continuous.comp continuous_fst)).mul
          ((continuous_finsetSum Finset.univ fun k _ =>
            (contDiff_partialDeriv_slice hu_sm k).continuous.pow 2).div_const 2)).continuousOn.add
          ((hm_sm.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousOn.mul
            (hF_cont.comp (hm_sm.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousOn
              fun p hp => hm_pos p.2 hp.2 p.1))
      have hint_t : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, (-deriv (fun s => u s x) t)) ≤
          T * MV + T * (2 : ℝ) ^ α + (1 / 2 : ℝ) * C₁ := by
        have hint_u : IntervalIntegrable
            (fun t => ∫ x in euclideanCell d, (-deriv (fun s => u s x) t)) volume 0 T :=
          intervalIntegrable_cell_integral hT hut_sm.continuous.neg.continuousOn
        have hint_en : IntervalIntegrable (fun t => ∫ x in euclideanCell d,
            ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
              m t x * F (m t x))) volume 0 T :=
          intervalIntegrable_cell_integral hT hen_cont
        have hint_rhs : IntervalIntegrable (fun t => MV + (2 : ℝ) ^ α + (1 / 2 : ℝ) *
            ∫ x in euclideanCell d,
              ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
                m t x * F (m t x))) volume 0 T :=
          intervalIntegrable_const.add (hint_en.const_mul _)
        have h1 := intervalIntegral.integral_mono_on hT.le hint_u hint_rhs hslice_le
        rw [intervalIntegral.integral_add intervalIntegrable_const (hint_en.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
          sub_zero] at h1
        have hmul : T * (MV + (2 : ℝ) ^ α) = T * MV + T * (2 : ℝ) ^ α := by ring
        linarith [h1, hmul, hE1_u]
      dsimp only [U]
      linarith
    have hu0_abs_le : (∫ x in euclideanCell d, |u 0 x|) ≤ (∫ x in euclideanCell d, u 0 x) + 2 * L :=
        by
      have hu0_cont : Continuous (fun x => u 0 x) :=
        (hu_sm.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hrhs_eq : (∫ x in euclideanCell d, u 0 x) + 2 * L =
          ∫ x in euclideanCell d, (u 0 x + 2 * L) := by
        rw [integral_add (integrableOn_euclideanCell hu0_cont)
          (integrableOn_euclideanCell continuous_const),
          setIntegral_const, volume_real_euclideanCell d, smul_eq_mul, one_mul]
      rw [hrhs_eq]
      refine setIntegral_mono_on (integrableOn_euclideanCell hu0_cont.abs)
        (integrableOn_euclideanCell (hu0_cont.add continuous_const))
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
      rw [abs_le]
      constructor <;> linarith [hu0_lower x]
    have hle : U + 2 * L ≤ Cu0 := le_max_left _ _
    linarith
  -- Now bound `|∂_i (m ∂_j u)|` pointwise by `|Dm|²/(2m) + m|Du|²/2 + m/2 + m|D²u|²/2`.
  have hflux_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      |partialDeriv i (fun y => m p.2 y * partialDeriv j (u p.2) y) p.1|) (Set.univ ×ˢ Icc 0 T) :=
          by
    have hprod_sm : ContDiff ℝ ∞
        (Function.uncurry fun t y => m t y * partialDeriv j (u t) y) :=
      hm_sm.mul ((contDiff_partialDeriv_slice hu_sm j).comp (contDiff_snd.prodMk contDiff_fst))
    exact (contDiff_partialDeriv_slice hprod_sm i).continuous.abs.continuousOn
  have hm'_sm : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => m p.2 p.1) :=
    hm_sm.comp (contDiff_snd.prodMk contDiff_fst)
  have hgrad_m_sq : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ‖gradient (m p.2) p.1‖ ^
      2) :=
    (continuous_finsetSum Finset.univ fun k _ =>
      (contDiff_partialDeriv_slice hm_sm k).continuous.pow 2).congr fun p =>
      (norm_sq_gradient_eq_sum_partialDeriv p.1).symm
  have hfish_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ‖gradient (m p.2) p.1‖ ^ 2 / (2 * m p.2 p.1)) (Set.univ ×ˢ Icc 0 T) :=
    hgrad_m_sq.continuousOn.div (continuous_const.mul hm'_sm.continuous).continuousOn
      (fun p hp => mul_ne_zero (by norm_num) (hm_pos p.2 hp.2 p.1).ne')
  have hmdu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      m p.2 p.1 * ((∑ k : Fin d, (partialDeriv k (u p.2) p.1) ^ 2) / 2)) (Set.univ ×ˢ Icc 0 T) :=
    (hm'_sm.continuous.mul ((continuous_finsetSum Finset.univ fun k _ =>
      (contDiff_partialDeriv_slice hu_sm k).continuous.pow 2).div_const 2)).continuousOn
  have hm_half_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => m p.2 p.1 / 2)
      (Set.univ ×ˢ Icc 0 T) := (hm'_sm.continuous.div_const 2).continuousOn
  have hhess_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u p.2)) p.1 ^ 2) *
        m p.2 p.1) / 2) (Set.univ ×ˢ Icc 0 T) := by
    have h2 : ∀ k l : Fin d, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        partialDeriv k (partialDeriv l (u p.2)) p.1) := fun k l =>
      contDiff_partialDeriv_slice (f := fun t y => partialDeriv l (u t) y)
        ((contDiff_partialDeriv_slice hu_sm l).comp (contDiff_snd.prodMk contDiff_fst)) k
    exact (((continuous_finsetSum Finset.univ fun k _ =>
      continuous_finsetSum Finset.univ fun l _ => (h2 k l).continuous.pow 2).mul
      hm'_sm.continuous).div_const 2).continuousOn
  have hpt_flux : ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      |partialDeriv i (fun y => m t y * partialDeriv j (u t) y) x| ≤
        ‖gradient (m t) x‖ ^ 2 / (2 * m t x) +
        m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
        (m t x / 2 +
          ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2) :=
              by
    intro t ht x
    have hmt_sm : ContDiff ℝ ∞ (m t) := hm_sm.comp (contDiff_const.prodMk contDiff_id)
    have hut_sm : ContDiff ℝ ∞ (u t) := hu_sm.comp (contDiff_const.prodMk contDiff_id)
    have hmx := hm_pos t ht x
    rw [partialDeriv_mul_smooth hmt_sm (contDiff_partialDeriv_smooth hut_sm j) i x]
    have htri : |partialDeriv i (m t) x * partialDeriv j (u t) x +
        m t x * partialDeriv i (partialDeriv j (u t)) x| ≤
        |partialDeriv i (m t) x * partialDeriv j (u t) x| +
        |m t x * partialDeriv i (partialDeriv j (u t)) x| := abs_add_le _ _
    have h1 : |partialDeriv i (m t) x * partialDeriv j (u t) x| ≤
        (partialDeriv i (m t) x) ^ 2 / (2 * m t x) + m t x * ((partialDeriv j (u t) x) ^ 2 / 2) :=
            by
      have hsq : 0 ≤ (|partialDeriv i (m t) x| / Real.sqrt (m t x) -
          Real.sqrt (m t x) * |partialDeriv j (u t) x|) ^ 2 := sq_nonneg _
      have hsne : Real.sqrt (m t x) ≠ 0 := (Real.sqrt_pos.mpr hmx).ne'
      have hexp : (|partialDeriv i (m t) x| / Real.sqrt (m t x) -
          Real.sqrt (m t x) * |partialDeriv j (u t) x|) ^ 2 =
          (partialDeriv i (m t) x) ^ 2 / m t x -
            2 * |partialDeriv i (m t) x * partialDeriv j (u t) x| +
            m t x * (partialDeriv j (u t) x) ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hmx.le, sq_abs, sq_abs, abs_mul]
        field_simp [hsne, hmx.ne']
      rw [hexp] at hsq
      have hdiv : (partialDeriv i (m t) x) ^ 2 / (2 * m t x) =
          ((partialDeriv i (m t) x) ^ 2 / m t x) / 2 := by ring
      linarith
    have h1_sum : (partialDeriv i (m t) x) ^ 2 / (2 * m t x) +
        m t x * ((partialDeriv j (u t) x) ^ 2 / 2) ≤
        ‖gradient (m t) x‖ ^ 2 / (2 * m t x) +
        m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) := by
      rw [norm_sq_gradient_eq_sum_partialDeriv]
      have ha : (partialDeriv i (m t) x) ^ 2 ≤ ∑ k : Fin d, (partialDeriv k (m t) x) ^ 2 :=
        Finset.single_le_sum (f := fun k => (partialDeriv k (m t) x) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hb : (partialDeriv j (u t) x) ^ 2 ≤ ∑ k : Fin d, (partialDeriv k (u t) x) ^ 2 :=
        Finset.single_le_sum (f := fun k => (partialDeriv k (u t) x) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have ha' := div_le_div_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 2 * m t x)
      have hb' : m t x * ((partialDeriv j (u t) x) ^ 2 / 2) ≤
          m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num)) hmx.le
      linarith
    have h2 : |m t x * partialDeriv i (partialDeriv j (u t)) x| ≤
        m t x / 2 + ((∑ k : Fin d, ∑ l : Fin d,
          partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2 := by
      have hsq : 0 ≤ (1 - |partialDeriv i (partialDeriv j (u t)) x|) ^ 2 := sq_nonneg _
      have hsq2 : |partialDeriv i (partialDeriv j (u t)) x| ≤
          1 / 2 + (partialDeriv i (partialDeriv j (u t)) x) ^ 2 / 2 := by
        rw [sub_sq, sq_abs] at hsq; linarith
      rw [abs_mul, abs_of_pos hmx]
      have hle_sum : (partialDeriv i (partialDeriv j (u t)) x) ^ 2 ≤
          ∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2 :=
        (Finset.single_le_sum (f := fun l => partialDeriv i (partialDeriv l (u t)) x ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun k => ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      nlinarith
    linarith
  -- Integrate `hpt_flux` over `euclideanCell d × [0, T]`.
  have hmain : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      |partialDeriv i (fun y => m t y * partialDeriv j (u t) y) x|) ≤
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / (2 * m t x)) +
      (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2)) +
      ((∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x / 2) +
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2)) :=
              by
    have h12 := hfish_cont.add hmdu_cont
    have h34 := hm_half_cont.add hhess_cont
    have h1234 := h12.add h34
    have hsplit : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        (‖gradient (m t) x‖ ^ 2 / (2 * m t x) +
          m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
          (m t x / 2 +
            ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2)))
                =
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / (2 * m t x)) +
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2)) +
        ((∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x / 2) +
          (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
            ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) /
                2)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_cell_integral hT hfish_cont)
            (intervalIntegrable_cell_integral hT hmdu_cont),
          ← intervalIntegral.integral_add (intervalIntegrable_cell_integral hT hm_half_cont)
            (intervalIntegrable_cell_integral hT hhess_cont),
          ← intervalIntegral.integral_add
            ((intervalIntegrable_cell_integral hT hfish_cont).add
              (intervalIntegrable_cell_integral hT hmdu_cont))
            ((intervalIntegrable_cell_integral hT hm_half_cont).add
              (intervalIntegrable_cell_integral hT hhess_cont))]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
      have h12_i : IntegrableOn (fun x =>
          ‖gradient (m t) x‖ ^ 2 / (2 * m t x) +
            m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2)) (euclideanCell d) :=
        (integrableOn_cell_slice hfish_cont htT).add (integrableOn_cell_slice hmdu_cont htT)
      have h34_i : IntegrableOn (fun x =>
          m t x / 2 +
            ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2)
          (euclideanCell d) :=
        (integrableOn_cell_slice hm_half_cont htT).add (integrableOn_cell_slice hhess_cont htT)
      rw [← integral_add (integrableOn_cell_slice hfish_cont htT)
            (integrableOn_cell_slice hmdu_cont htT),
          ← integral_add (integrableOn_cell_slice hm_half_cont htT)
            (integrableOn_cell_slice hhess_cont htT),
          ← integral_add h12_i h34_i]
    rw [← hsplit]
    refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT hflux_cont)
      (intervalIntegrable_cell_integral hT h1234) fun t ht => ?_
    exact setIntegral_mono_on (integrableOn_cell_slice hflux_cont ht)
      (integrableOn_cell_slice h1234 ht) (measurableSet_euclideanCell d) fun x _ => hpt_flux t ht x
  -- Bound each of the four pieces.
  have hp1 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ‖gradient (m t) x‖ ^ 2 / (2 * m t x)) ≤ 2 * C₂ := by
    have htot_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradient (fun y => Real.log (m p.2 y)) p.1‖ ^ 2 +
          ‖gradient (fun y => Real.sqrt (m p.2 y)) p.1‖ ^ 2) (Set.univ ×ˢ Icc 0 T) := by
      have hd1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ‖gradient (m p.2) p.1‖ ^ 2 / (m p.2 p.1) ^ 2) (Set.univ ×ˢ Icc 0 T) :=
        hgrad_m_sq.continuousOn.div (hm'_sm.continuous.pow 2).continuousOn
          (fun p hp => pow_ne_zero 2 (hm_pos p.2 hp.2 p.1).ne')
      have hd2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          ‖gradient (m p.2) p.1‖ ^ 2 / (4 * m p.2 p.1)) (Set.univ ×ˢ Icc 0 T) :=
        hgrad_m_sq.continuousOn.div (continuous_const.mul hm'_sm.continuous).continuousOn
          (fun p hp => mul_ne_zero (by norm_num) (hm_pos p.2 hp.2 p.1).ne')
      exact (hd1.add hd2).congr fun p hp => by
        have hm_diff : Differentiable ℝ (m p.2) :=
          (hm_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        have hcomp : HasFDerivAt (fun y => Real.log (m p.2 y))
            ((m p.2 p.1)⁻¹ • fderiv ℝ (m p.2) p.1) p.1 :=
          (Real.hasDerivAt_log (hm_pos p.2 hp.2 p.1).ne').comp_hasFDerivAt p.1
            (hm_diff p.1).hasFDerivAt
        have hgl : ‖gradient (fun y => Real.log (m p.2 y)) p.1‖ ^ 2 =
            ‖gradient (m p.2) p.1‖ ^ 2 / (m p.2 p.1) ^ 2 := by
          have : gradient (fun y => Real.log (m p.2 y)) p.1 = (m p.2 p.1)⁻¹ • gradient (m p.2)
              p.1 := by
            unfold gradient; rw [hcomp.fderiv, map_smul]
          rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_eq_div]
        rw [hgl, gradient_sqrt_norm_sq hm_diff (hm_pos p.2 hp.2 p.1)]
        rfl
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, ‖gradient (m t) x‖ ^ 2 / (2 * m t x)) ≤
        2 * (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          (‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 +
            ‖gradient (fun y => Real.sqrt (m t y)) x‖ ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT
          hfish_cont)
        ((intervalIntegrable_cell_integral hT htot_cont).const_mul 2) fun t ht => ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_cell_slice hfish_cont ht)
        ((integrableOn_cell_slice htot_cont ht).const_mul 2)
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hm_diff : Differentiable ℝ (m t) :=
        (hm_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      rw [gradient_sqrt_norm_sq hm_diff (hm_pos t ht x)]
      have h1 : 0 ≤ ‖gradient (fun y => Real.log (m t y)) x‖ ^ 2 := sq_nonneg _
      have h2 : 2 * (‖gradient (m t) x‖ ^ 2 / (4 * m t x)) = ‖gradient (m t) x‖ ^ 2 / (2 * m t x) :=
          by
        field_simp [(hm_pos t ht x).ne']; ring
      linarith
    linarith
  have hp2 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2)) ≤ C₁ := by
    have hrhs_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (m p.2 p.1 + m0 p.1) * ((∑ k : Fin d, (partialDeriv k (u p.2) p.1) ^ 2) / 2) +
          m p.2 p.1 * F (m p.2 p.1)) (Set.univ ×ˢ Icc 0 T) :=
      ((hm'_sm.continuous.add (m0.smooth.continuous.comp continuous_fst)).mul
        ((continuous_finsetSum Finset.univ fun k _ =>
          (contDiff_partialDeriv_slice hu_sm k).continuous.pow 2).div_const 2)).continuousOn.add
        (hm'_sm.continuous.continuousOn.mul
          (hF_cont.comp hm'_sm.continuous.continuousOn fun p hp => hm_pos p.2 hp.2 p.1))
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        m t x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2)) ≤
        ∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((m t x + m0 x) * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) +
            m t x * F (m t x)) := by
      refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT hmdu_cont)
        (intervalIntegrable_cell_integral hT hrhs_cont) fun t ht => ?_
      refine setIntegral_mono_on (integrableOn_cell_slice hmdu_cont ht)
        (integrableOn_cell_slice hrhs_cont ht) (measurableSet_euclideanCell d) fun x _ => ?_
      have h1 : 0 ≤ m0 x * ((∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) / 2) :=
        mul_nonneg (hm0_pos x).le (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by
            norm_num))
      have h2 : 0 ≤ m t x * F (m t x) :=
        mul_nonneg (hm_pos t ht x).le (Real.rpow_nonneg (hm_pos t ht x).le α)
      linarith
    linarith
  have hp3 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d, m t x / 2) = T / 2 := by
    have hcongr : ∀ t ∈ Set.uIcc 0 T, (∫ x in euclideanCell d, m t x / 2) = 1 / 2 := by
      intro t ht
      have htT : t ∈ Icc 0 T := by simpa [uIcc_of_le hT.le] using ht
      rw [integral_div, hmass t htT]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring
  have hp4 : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
      ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2) ≤
      (C₃ + C₃ * Cu0) / 2 := by
    have hF'_nn : ∀ z > 0, 0 ≤ deriv F z := by
      intro z hz
      have hd : HasDerivAt F (α * z ^ (α - 1)) z := by
        simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hz.ne')
      rw [hd.deriv]
      exact mul_nonneg hα.le (Real.rpow_nonneg hz.le _)
    have hhess_full_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        (∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u p.2)) p.1 ^ 2) * m p.2 p.1 +
          deriv F (m p.2 p.1) * (∑ k : Fin d, partialDeriv k (m p.2) p.1 ^ 2))
        (Set.univ ×ˢ Icc 0 T) := by
      have hF'_cont : ContinuousOn (deriv F) (Ioi 0) :=
        (hF_smooth.deriv_of_isOpen isOpen_Ioi (m := 1) (by decide)).continuousOn
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u p.2)) p.1 ^ 2) * m p.2 p.1)
          (Set.univ ×ˢ Icc 0 T) := by
        have h2 := hhess_cont.const_mul 2
        exact h2.congr fun p _ => by dsimp only; ring
      have hF'm : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => deriv F (m p.2 p.1))
          (Set.univ ×ˢ Icc 0 T) :=
        hF'_cont.comp hm'_sm.continuous.continuousOn (fun p hp => hm_pos p.2 hp.2 p.1)
      exact h1.add (hF'm.mul
        (continuous_finsetSum Finset.univ fun k _ =>
          (contDiff_partialDeriv_slice hm_sm k).continuous.pow 2).continuousOn)
    have hle : (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
        ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x) / 2) ≤
        (∫ t in (0 : ℝ)..T, ∫ x in euclideanCell d,
          ((∑ k : Fin d, ∑ l : Fin d, partialDeriv k (partialDeriv l (u t)) x ^ 2) * m t x +
            deriv F (m t x) * (∑ k : Fin d, partialDeriv k (m t) x ^ 2))) / 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_mono_on hT.le (intervalIntegrable_cell_integral hT
          hhess_cont)
        ((intervalIntegrable_cell_integral hT hhess_full_cont).div_const 2) fun t ht => ?_
      rw [← integral_div]
      refine setIntegral_mono_on (integrableOn_cell_slice hhess_cont ht)
        ((integrableOn_cell_slice hhess_full_cont ht).div_const 2)
        (measurableSet_euclideanCell d) fun x _ => ?_
      have hnn : 0 ≤ deriv F (m t x) * (∑ k : Fin d, partialDeriv k (m t) x ^ 2) :=
        mul_nonneg (hF'_nn (m t x) (hm_pos t ht x)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have hC3_le : C₃ + C₃ * ∫ x in euclideanCell d, |u 0 x| ≤ C₃ + C₃ * Cu0 := by
      linarith [mul_le_mul_of_nonneg_left hu0_l1 hC₃_pos.le]
    linarith
  dsimp only [C_tot]
  linarith

end MFG.TimeDependentExistence
