/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace
import AnalysisBase.Holder.ParabolicInterpolation
import PDEBase.Parabolic.WholeSpaceOneSidedBound

/-! # Maximum principle supremum bound in `ParabolicC2HolderSpace`

Transfers the whole-space two-sided parabolic supremum bound `whole_space_parabolic_two_sided_bound`
from `PDEBase.Parabolic.WholeSpaceOneSidedBound` to elements of
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ` (`α ≤ 1`, `t₀ ≤ t₁`), without
requiring symmetry of the diffusion matrix `a` (`parabolicOp_symmetrize`).

Sources: O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear
Equations of Parabolic Type* (`Lad`), Chapter I–II (no local PDF in `literature/`); L. C. Evans,
*Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §7.1.4,
Theorems 8–9 (pp. 389–391). -/

open MeasureTheory Real Set Filter Topology Metric

open AnalysisBase.Holder

open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable section

namespace PDEBase.Parabolic

/-- Symmetrizing the diffusion coefficients `a i j` to `(1 / 2) • (a i j + a j i)` leaves
`ParabolicC2HolderSpace.parabolicOp` unchanged on `ParabolicC2HolderSpace`, since `u.hess` is
symmetric (`ParabolicC2HolderSpace.hess_symm`). -/
theorem parabolicOp_symmetrize {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    ParabolicC2HolderSpace.parabolicOp hα (fun i j => (1 / 2 : ℝ) • (a i j + a j i)) b c u =
      ParabolicC2HolderSpace.parabolicOp hα a b c u := by
  refine holderSpace_ext fun p => ?_
  simp only [ParabolicC2HolderSpace.parabolicOp_apply]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
        (((1 / 2 : ℝ) • (a i j + a j i)) p *
          u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j p * u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hterm : ∀ i j : Fin n,
        (((1 / 2 : ℝ) • (a i j + a j i)) p *
          u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (1 / 2 : ℝ) * (a i j p *
          u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (1 / 2 : ℝ) * (a j i p *
          u.hess p (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := fun i j => by
      have happ : ((1 / 2 : ℝ) • (a i j + a j i)) p = (1 / 2 : ℝ) * (a i j p + a j i p) := rfl
      rw [happ, u.hess_symm p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => a j i p *
        u.hess p (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))]
    ring
  rw [hsum]

/-- Supremum bound in `ParabolicC2HolderSpace` (`α ≤ 1`, `t₀ ≤ t₁`) for degenerate parabolic
operators with positive semidefinite diffusion `a` and `‖a i j‖, ‖b i‖, ‖c‖ ≤ K`:
`‖u.val‖ ≤ exp (K * (t₁ - t₀)) * (‖traceAt t₀ u‖ + (t₁ - t₀) * ‖parabolicOp hα a b c u‖)`
(`Lad`, Ch. I–II; `evansPartialDifferentialEquations2010`, §7.1.4). -/
theorem parabolicC2Holder_sup_bound {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {K : ℝ}
    {a : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {b : Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    {c : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    (hpsd : ∀ (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁)
      (ξ : EuclideanSpace ℝ (Fin n)),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j p * ξ i * ξ j)
    (ha : ∀ i j, ‖a i j‖ ≤ K) (hb : ∀ i, ‖b i‖ ≤ K) (hc : ‖c‖ ≤ K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    ‖u.val‖ ≤ Real.exp (K * (t₁ - t₀)) *
      (‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht⟩ u‖ +
        (t₁ - t₀) * ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖) := by
  have hK : 0 ≤ K := (norm_nonneg c).trans hc
  let aSym : Fin n → Fin n → ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ :=
    fun i j => (1 / 2 : ℝ) • (a i j + a j i)
  have hop_eq : ParabolicC2HolderSpace.parabolicOp hα aSym b c u =
      ParabolicC2HolderSpace.parabolicOp hα a b c u :=
    parabolicOp_symmetrize hα a b c u
  have haSym_norm : ∀ i j, ‖aSym i j‖ ≤ K := fun i j => by
    dsimp only [aSym]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hadd : ‖a i j + a j i‖ ≤ K + K := (norm_add_le _ _).trans (add_le_add (ha i j) (ha j i))
    linarith
  let clamp : ℝ → ℝ := fun s => max t₀ (min s t₁)
  have hclamp_mem : ∀ s, clamp s ∈ Icc t₀ t₁ := fun s =>
    ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hclamp_eq : ∀ {s}, s ∈ Icc t₀ t₁ → clamp s = s := fun {s} hs => by
    dsimp only [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  let mkSlab : EuclideanSpace ℝ (Fin n) × ℝ → ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ :=
    fun q => ⟨q.1, ⟨clamp q.2, hclamp_mem q.2⟩⟩
  have hmkSlab_cont : Continuous mkSlab :=
    ParabolicSlab.continuous_mk.comp
      (continuous_fst.prodMk ((hclamp_cont.comp continuous_snd).subtype_mk _))
  let U : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => u.val (mkSlab q)
  let aext : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ := fun q i j => aSym i j (mkSlab q)
  let bext : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ := fun q i => b i (mkSlab q)
  let cext : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => c (mkSlab q)
  have hpt_Icc : ∀ (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc t₀ t₁),
      mkSlab (x, s) = ⟨x, ⟨s, hs⟩⟩ := fun x s hs =>
    congrArg (ParabolicSlab.mk x) (Subtype.ext (hclamp_eq hs))
  have hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => U (x, t)) := fun t ht_mem => by
    let τ : Icc t₀ t₁ := ⟨t, Ioc_subset_Icc_self ht_mem⟩
    have hfun : (fun x => U (x, t)) = fun x => u.val ⟨x, τ⟩ :=
      funext fun x => congrArg u.val (hpt_Icc x (Ioc_subset_Icc_self ht_mem))
    rw [hfun, show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (u.hasFDeriv_val τ x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (fun y => u.val ⟨y, τ⟩) = fun y => u.grad ⟨y, τ⟩ from
      funext fun y => (u.hasFDeriv_val τ y).fderiv]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => u.hess ⟨x, τ⟩,
      ((holderSpace_continuous u.hess).comp (ParabolicSlab.isometry_mk_space τ).continuous),
      fun x => u.hasFDeriv_grad τ x⟩
  have hut_deriv : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht_mem : t ∈ Ioc t₀ t₁),
      HasDerivWithinAt (fun s => U (x, s))
        (u.dt ⟨x, ⟨t, Ioc_subset_Icc_self ht_mem⟩⟩) (Ioc t₀ t₁) t :=
    fun x t ht_mem => by
      let τ : Icc t₀ t₁ := ⟨t, Ioc_subset_Icc_self ht_mem⟩
      refine ((u.hasDeriv_time x τ).mono Ioc_subset_Icc_self).congr (fun s hs => ?_) ?_
      · change U (x, s) =
          if hr : s ∈ Icc t₀ t₁ then u.val ⟨x, ⟨s, hr⟩⟩ else 0
        rw [dite_eq_left (Ioc_subset_Icc_self hs)]
        exact congrArg u.val (hpt_Icc x (Ioc_subset_Icc_self hs))
      · change U (x, t) =
          if hr : t ∈ Icc t₀ t₁ then u.val ⟨x, ⟨t, hr⟩⟩ else 0
        rw [dite_eq_left (Ioc_subset_Icc_self ht_mem)]
        exact congrArg u.val (hpt_Icc x (Ioc_subset_Icc_self ht_mem))
  have hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => U (x, s)) (Ioc t₀ t₁) :=
    fun x t ht_mem => (hut_deriv x t ht_mem).differentiableWithinAt
  have hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, aext p i j = aext p j i :=
    fun p _ i j => by
      have happ1 : aSym i j (mkSlab p) = (1 / 2 : ℝ) * (a i j (mkSlab p) + a j i (mkSlab p)) := rfl
      have happ2 : aSym j i (mkSlab p) = (1 / 2 : ℝ) * (a j i (mkSlab p) + a i j (mkSlab p)) := rfl
      dsimp only [aext]
      rw [happ1, happ2, add_comm]
  have hpsd_ext : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, aext p i j * ξ i * ξ j := fun p _ ξ => by
    let xξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
    have hxξ : ∀ i, xξ i = ξ i := fun _ => rfl
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j (mkSlab p) * ξ i * ξ j := by
      simpa only [hxξ] using hpsd (mkSlab p) xξ
    have hswap : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a j i (mkSlab p) * ξ i * ξ j := by
      rw [Finset.sum_comm]
      exact hnonneg.trans_eq
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have hsum : ∑ i : Fin n, ∑ j : Fin n, aext p i j * ξ i * ξ j =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a i j (mkSlab p) * ξ i * ξ j) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a j i (mkSlab p) * ξ i * ξ j) := by
      have hterm : ∀ i j : Fin n, aext p i j * ξ i * ξ j =
          (1 / 2 : ℝ) * (a i j (mkSlab p) * ξ i * ξ j) +
            (1 / 2 : ℝ) * (a j i (mkSlab p) * ξ i * ξ j) := fun i j => by
        have happ : aSym i j (mkSlab p) = (1 / 2 : ℝ) * (a i j (mkSlab p) + a j i (mkSlab p)) := rfl
        dsimp only [aext]
        rw [happ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    linarith
  have ha_ext : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |aext p i j| ≤ K :=
    fun p _ i j => by
      simpa only [Real.norm_eq_abs] using
        (holderSpace_norm_apply_le (aSym i j) (mkSlab p)).trans (haSym_norm i j)
  have hb_ext : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |bext p i| ≤ K := fun p _ i => by
    simpa only [Real.norm_eq_abs] using
      (holderSpace_norm_apply_le (b i) (mkSlab p)).trans (hb i)
  have hc_ext : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, cext p ≤ K := fun p _ =>
    (le_abs_self (c (mkSlab p))).trans
      (by simpa only [Real.norm_eq_abs] using (holderSpace_norm_apply_le c (mkSlab p)).trans hc)
  have hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      |derivWithin (fun s => U (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n, aext p i j *
          fderiv ℝ (fderiv ℝ (fun y => U (y, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, bext p i *
          fderiv ℝ (fun y => U (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        cext p * U p| ≤ ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖ := fun p hp => by
    let q : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ :=
      ⟨p.1, ⟨p.2, Ioc_subset_Icc_self hp.2⟩⟩
    have hq : mkSlab p = q := hpt_Icc p.1 (Ioc_subset_Icc_self hp.2)
    have hdt : derivWithin (fun s => U (p.1, s)) (Ioc t₀ t₁) p.2 = u.dt q :=
      (hut_deriv p.1 p.2 hp.2).derivWithin (uniqueDiffOn_Ioc t₀ t₁ p.2 hp.2)
    have hUfun : (fun y => U (y, p.2)) = fun y => u.val ⟨y, q.time⟩ :=
      funext fun y => congrArg u.val (hpt_Icc y (Ioc_subset_Icc_self hp.2))
    have hgrad_fun : fderiv ℝ (fun y => U (y, p.2)) = fun y => u.grad ⟨y, q.time⟩ := by
      rw [hUfun]
      exact funext fun y => (u.hasFDeriv_val q.time y).fderiv
    have hgrad_pt : fderiv ℝ (fun y => U (y, p.2)) p.1 = u.grad q := by
      rw [hgrad_fun]
    have hhess_pt : fderiv ℝ (fderiv ℝ (fun y => U (y, p.2))) p.1 = u.hess q := by
      rw [hgrad_fun]
      exact (u.hasFDeriv_grad q.time p.1).fderiv
    have hU_pt : U p = u.val q := congrArg u.val hq
    have ha_pt : ∀ i j, aext p i j = aSym i j q := fun i j => congrArg (aSym i j) hq
    have hb_pt : ∀ i, bext p i = b i q := fun i => congrArg (b i) hq
    have hc_pt : cext p = c q := congrArg c hq
    rw [hdt, hgrad_pt, hhess_pt, hU_pt]
    simp_rw [ha_pt, hb_pt, hc_pt]
    rw [← ParabolicC2HolderSpace.parabolicOp_apply hα aSym b c u q, ← hop_eq]
    simpa only [Real.norm_eq_abs] using
      holderSpace_norm_apply_le (ParabolicC2HolderSpace.parabolicOp hα aSym b c u) q
  have htwo := whole_space_parabolic_two_sided_bound ht hK hsymm hpsd_ext ha_ext hb_ext hc_ext
    hux hut (u.val.continuous.comp hmkSlab_cont).continuousOn
    ⟨‖u.val‖, fun p _ => by
      simpa only [Real.norm_eq_abs] using u.val.norm_coe_le_norm (mkSlab p)⟩
    (norm_nonneg _) (norm_nonneg _) hpde fun x => by
      have hx : U (x, t₀) = ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht⟩ u x := by
        rw [ParabolicC2HolderSpace.traceAt_apply]
        exact congrArg u.val (hpt_Icc x (left_mem_Icc.mpr ht))
      rw [hx, ← Real.norm_eq_abs]
      exact (ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht⟩ u).norm_apply_le x
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  have hp_mem : (p.space, p.time.1) ∈ Set.univ ×ˢ Icc t₀ t₁ := ⟨trivial, p.time.2⟩
  have hU_eq : U (p.space, p.time.1) = u.val p := congrArg u.val (hpt_Icc p.space p.time.2)
  have hbd := htwo (p.space, p.time.1) hp_mem
  rw [hU_eq, ← Real.norm_eq_abs] at hbd
  have htm : p.time.1 - t₀ ≤ t₁ - t₀ := sub_le_sub_right p.time.2.2 t₀
  have htm0 : 0 ≤ p.time.1 - t₀ := sub_nonneg.mpr p.time.2.1
  have hexp : Real.exp (K * (p.time.1 - t₀)) ≤ Real.exp (K * (t₁ - t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htm hK)
  have hlin : ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht⟩ u‖ +
      (p.time.1 - t₀) * ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖ ≤
      ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht⟩ u‖ +
        (t₁ - t₀) * ‖ParabolicC2HolderSpace.parabolicOp hα a b c u‖ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right htm (norm_nonneg _))
  exact hbd.trans (mul_le_mul hexp hlin (add_nonneg (norm_nonneg _)
    (mul_nonneg htm0 (norm_nonneg _))) (Real.exp_pos _).le)

end PDEBase.Parabolic
