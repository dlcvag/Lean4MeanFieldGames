/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices

/-!
# Calculus helpers, the adjoint representation and the controlled upper bound

First part of `PDEBase.FokkerPlanck.AdjointEstimates`: the calculus, periodicity and Fubini–FTC
helpers (those used by the second part are public), Proposition 5.1 (adjoint representation
formula) and Proposition 5.2 (controlled adjoint upper bound).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1)
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell)
open PDEBase.FokkerPlanck.CellSlices
  (contDiff_slice_x contDiffOn_slice_t hasDerivWithinAt_slice_t_eq continuousOn_derivWithin_slice_t)

namespace PDEBase.FokkerPlanck

/-! ### Private calculus, periodicity, and Fubini–FTC helpers -/

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The time slice of a `C¹` function on `ℝ^d × [0, T]` has its `derivWithin` as derivative within
`[0, T]`. -/
theorem hasDerivWithinAt_slice_t_derivWithin {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T))
    (x : Euc d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => f (x, s))
      (derivWithin (fun s => f (x, s)) (Icc 0 T) t) (Icc 0 T) t := by
  have hw := hasDerivWithinAt_slice_t_eq hf x ht
  rwa [hw.derivWithin (uniqueDiffOn_Icc hT t ht)]

/-- Fundamental theorem of calculus + Fubini on `euclideanCell d × [0, t]` for a `C¹` function
on `ℝ^d × [0, T]`. -/
theorem integral_sub_eq_integral_derivWithin {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : Euc d × ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) -
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) =
    ∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d,
      derivWithin (fun τ => m (x, τ)) (Icc 0 T) s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · let mt_fn : Euc d × ℝ → ℝ :=
      fun p => derivWithin (fun τ => m (p.1, τ)) (Icc 0 T) p.2
    have hmt_cont : ContinuousOn mt_fn (univ ×ˢ Icc 0 T) :=
      continuousOn_derivWithin_slice_t hT hm
    have hftc : ∀ x : Euc d, m (x, t) - m (x, 0) = ∫ s in Ioc 0 t, mt_fn (x, s) := by
      intro x
      have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
      have hm_slice : ContinuousOn (fun τ => m (x, τ)) (Icc 0 t) :=
        ((contDiffOn_slice_t hm x).continuousOn).mono hsub
      have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => m (x, τ)) (mt_fn (x, s)) s := by
        intro s hs
        have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact (hasDerivWithinAt_slice_t_derivWithin hT hm x hsT).hasDerivAt hmem
      have hmt_slice : ContinuousOn (fun s => mt_fn (x, s)) (Icc 0 t) :=
        hmt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨trivial, hsub hs⟩
      have hint : IntervalIntegrable (fun s => mt_fn (x, s)) volume 0 t :=
        hmt_slice.intervalIntegrable_of_Icc ht_pos.le
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hm_slice
        hderiv hint
      rw [intervalIntegral.integral_of_le ht_pos.le] at hI
      exact hI.symm
    have hint_t : IntegrableOn (fun x => m (x, t)) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (contDiff_slice_x hm ht).continuous
    have hint_0 : IntegrableOn (fun x => m (x, 0)) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (contDiff_slice_x hm ⟨le_rfl, hT.le⟩).continuous
    have hdiff_int :
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) -
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, mt_fn (x, s) := by
      rw [← integral_sub hint_t hint_0]
      exact integral_congr_ae (Filter.Eventually.of_forall hftc)
    let K : Set (Euc d × ℝ) := {x : Euc d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 t
    have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
    have hK_sub : K ⊆ univ ×ˢ Icc 0 T := fun p hp => ⟨trivial, hp.2.1, hp.2.2.trans ht.2⟩
    have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 t ⊆ K :=
      fun p hp => ⟨fun i => Ioc_subset_Icc_self (hp.1 i), Ioc_subset_Icc_self hp.2⟩
    have hint_prod : Integrable mt_fn
        ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
          (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict]
      exact ((hmt_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
    have hfub :
        (∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, mt_fn (x, s)) =
          ∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d, mt_fn (x, s) :=
      (integral_prod mt_fn hint_prod).symm.trans (integral_prod_symm mt_fn hint_prod)
    exact hdiff_int.trans hfub

/-- Periodic integration by parts for `C¹` periodic functions on `euclideanCell d`. -/
theorem periodic_ibp_contDiff_one {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : AnalysisBase.Domains.IsPeriodic f) (hgp : AnalysisBase.Domains.IsPeriodic g)
    (i : Fin d) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
      f x * AnalysisBase.Domains.partialDeriv i g x) =
    -(∫ x in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i f x * g x) := by
  have hprod_cd : ContDiff ℝ 1 (fun x => f x * g x) := hf.mul hg
  have hprod_per : AnalysisBase.Domains.IsPeriodic (fun x => f x * g x) := by
    intro k x
    dsimp only
    rw [hfp k x, hgp k x]
  have hzero := integral_partialDeriv_eq_zero_c1 hprod_cd hprod_per i
  have hleib : ∀ x, AnalysisBase.Domains.partialDeriv i (fun y => f y * g y) x =
      AnalysisBase.Domains.partialDeriv i f x * g x +
        f x * AnalysisBase.Domains.partialDeriv i g x := by
    intro x
    unfold AnalysisBase.Domains.partialDeriv
    rw [fderiv_fun_mul (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)]
    simp only [FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hleib] at hzero
  have hint1 : IntegrableOn (fun x => AnalysisBase.Domains.partialDeriv i f x * g x)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((hf.continuous_fderiv (by decide)).clm_apply continuous_const).mul hg.continuous)
  have hint2 : IntegrableOn (fun x => f x * AnalysisBase.Domains.partialDeriv i g x)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hf.continuous.mul ((hg.continuous_fderiv (by decide)).clm_apply continuous_const))
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- Symmetric Laplacian integration by parts for `C²` periodic functions on `euclideanCell d`. -/
theorem periodic_laplacian_ibp {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : AnalysisBase.Domains.IsPeriodic f) (hgp : AnalysisBase.Domains.IsPeriodic g) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
      f x * ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x) =
    ∫ x in AnalysisBase.Domains.euclideanCell d,
      (∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f) x) * g x := by
  have hcont_f2 : ∀ i : Fin d,
      Continuous (AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f)) :=
    fun i =>
      (((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
        (by decide)).clm_apply continuous_const
  have hcont_g2 : ∀ i : Fin d,
      Continuous (AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g)) :=
    fun i =>
      (((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
        (by decide)).clm_apply continuous_const
  have hlhs_int : ∀ i ∈ (univ : Finset (Fin d)),
      IntegrableOn (fun x => f x *
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell (hf.continuous.mul (hcont_g2 i))
  have hrhs_int : ∀ i ∈ (univ : Finset (Fin d)),
      IntegrableOn (fun x =>
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f) x * g x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell ((hcont_f2 i).mul hg.continuous)
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum univ hlhs_int, integral_finsetSum univ hrhs_int]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdf_cd : ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i f) :=
    (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hdg_cd : ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i g) :=
    (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have h1 := periodic_ibp_contDiff_one (hf.of_le (by decide)) hdg_cd hfp (hgp.partialDeriv i) i
  have h2 := periodic_ibp_contDiff_one hdf_cd (hg.of_le (by decide)) (hfp.partialDeriv i) hgp i
  have hcomm : (∫ x in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i f x * AnalysisBase.Domains.partialDeriv i g x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f) x * g x) := h2
  rw [h1, hcomm, neg_neg]

/-- Symmetry of second partial derivatives for `C²` functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem partialDeriv_comm {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin d) (x : Euc d) :
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv j f) x =
      AnalysisBase.Domains.partialDeriv j (AnalysisBase.Domains.partialDeriv i f) x := by
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have h1 : AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    unfold AnalysisBase.Domains.partialDeriv
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      hd.hasFDerivAt
    exact congrArg (fun A => A (EuclideanSpace.single i 1)) hclm.fderiv
  have h2 : AnalysisBase.Domains.partialDeriv j (AnalysisBase.Domains.partialDeriv i f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    unfold AnalysisBase.Domains.partialDeriv
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hd.hasFDerivAt
    exact congrArg (fun A => A (EuclideanSpace.single j 1)) hclm.fderiv
  rw [h1, h2]
  exact hsym.eq _ _

/-- Symmetry of mixed space-time partial derivatives at an interior time `t ∈ (0, T)`. -/
theorem derivWithin_partialDeriv_comm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc d × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (univ ×ˢ Icc 0 T))
    (i : Fin d) (x : Euc d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    derivWithin (fun s => AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)
      (Icc 0 T) t =
    AnalysisBase.Domains.partialDeriv i
      (fun y => derivWithin (fun s => u (y, s)) (Icc 0 T) t) x := by
  have hQ_nhds : Set.univ ×ˢ Icc 0 T ∈ 𝓝 (x, t) :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds ht.1 ht.2)
  have hu_at : ContDiffAt ℝ 2 u (x, t) := hu.contDiffAt hQ_nhds
  have hsym := hu_at.isSymmSndFDerivAt (by simp)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hu_at.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  -- Express `partialDeriv i (fun y => u (y, s)) x` as `fderiv ℝ u (x, s) (e_i, 0)` near `t`.
  have hlhs_eq : (fun s => AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) =ᶠ[𝓝 t]
      fun s => fderiv ℝ u (x, s) (EuclideanSpace.single i 1, 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hmem : Set.univ ×ˢ Icc 0 T ∈ 𝓝 (x, s) :=
      prod_mem_nhds Filter.univ_mem (Icc_mem_nhds hs.1 hs.2)
    have hdiff : HasFDerivAt u (fderiv ℝ u (x, s)) (x, s) :=
      ((hu.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
    have hinl : HasFDerivAt (fun y : Euc d => (y, s))
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hcomp := hdiff.comp x hinl
    change fderiv ℝ (u ∘ fun y => (y, s)) x (EuclideanSpace.single i 1) = _
    simpa using congrArg (fun A => A (EuclideanSpace.single i 1)) hcomp.fderiv
  have hlhs_hd : HasDerivAt
      (fun s => AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (EuclideanSpace.single i 1, 0)) t := by
    have hpath : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1, (0 : ℝ))).hasFDerivAt.comp (x, t)
      hfd_at.hasFDerivAt).comp_hasDerivAt t hpath
    exact h1.congr_of_eventuallyEq hlhs_eq
  -- Express `derivWithin (fun s => u (y, s)) (Icc 0 T) t` as `fderiv ℝ u (y, t) (0, 1)`.
  have hrhs_eq : ∀ y : Euc d,
      derivWithin (fun s => u (y, s)) (Icc 0 T) t = fderiv ℝ u (y, t) (0, 1) := by
    intro y
    have hmem : Set.univ ×ˢ Icc 0 T ∈ 𝓝 (y, t) :=
      prod_mem_nhds Filter.univ_mem (Icc_mem_nhds ht.1 ht.2)
    have hdiff : HasFDerivAt u (fderiv ℝ u (y, t)) (y, t) :=
      ((hu.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ => (y, s)) (0, 1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have hd := (hdiff.comp_hasDerivAt t hpath).hasDerivWithinAt (s := Icc 0 T)
    exact hd.derivWithin (uniqueDiffOn_Icc hT t ⟨ht.1.le, ht.2.le⟩)
  have hrhs_hd : HasFDerivAt
      (fun y => derivWithin (fun s => u (y, s)) (Icc 0 T) t)
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc d), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) (x, t))).comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ)) x := by
    simp_rw [hrhs_eq]
    have hinl : HasFDerivAt (fun y : Euc d => (y, t))
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc d), (1 : ℝ))).hasFDerivAt.comp (x, t)
      hfd_at.hasFDerivAt).comp x hinl
  have hlhs_val : derivWithin (fun s => AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x)
      (Icc 0 T) t = fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (EuclideanSpace.single i 1, 0) :=
    hlhs_hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ⟨ht.1.le, ht.2.le⟩)
  have hrhs_val : AnalysisBase.Domains.partialDeriv i
      (fun y => derivWithin (fun s => u (y, s)) (Icc 0 T) t) x =
      fderiv ℝ (fderiv ℝ u) (x, t) (EuclideanSpace.single i 1, 0) (0, 1) := by
    simpa [AnalysisBase.Domains.partialDeriv] using
      congrArg (fun A => A (EuclideanSpace.single i 1)) hrhs_hd.fderiv
  rw [hlhs_val, hrhs_val]
  exact hsym.eq _ _

/-- `ContDiffOn ℝ 1` for the spatial partial derivative `(x, t) ↦ ∂_{x_i} u(x, t)` when
`u` is `ContDiffOn ℝ 2` on `ℝ^d × [0, T]`. -/
theorem contDiffOn_partialDeriv_slice {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc d × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (univ ×ˢ Icc 0 T)) (i : Fin d) :
    ContDiffOn ℝ 1 (fun p : Euc d × ℝ =>
      AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) (univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := Euc d)).prod (uniqueDiffOn_Icc hT)
  have hfd : ContDiffOn ℝ 1 (fun p : Euc d × ℝ =>
      fderivWithin ℝ u (univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0)) (univ ×ˢ Icc 0 T) :=
    (hu.fderivWithin hQ (by decide)).clm_apply contDiffOn_const
  refine hfd.congr fun p hp => ?_
  have hdiff : HasFDerivWithinAt u (fderivWithin ℝ u (univ ×ˢ Icc 0 T) p)
      (univ ×ˢ Icc 0 T) p :=
    (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
  have hinl : HasFDerivAt (fun y : Euc d => (y, p.2))
      (ContinuousLinearMap.inl ℝ (Euc d) ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hmaps : Set.MapsTo (fun y : Euc d => (y, p.2)) Set.univ (Set.univ ×ˢ Icc 0 T) :=
    fun _ _ => ⟨trivial, hp.2⟩
  have hcomp : HasFDerivWithinAt (fun y => u (y, p.2))
      ((fderivWithin ℝ u (Set.univ ×ˢ Icc 0 T) p).comp
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ)) Set.univ p.1 :=
    hdiff.comp p.1 hinl.hasFDerivWithinAt hmaps
  have hfderiv := (hasFDerivWithinAt_univ.mp hcomp).fderiv
  simp [AnalysisBase.Domains.partialDeriv, hfderiv]

/-- General duality identity for `-u_t + |Du|² / 2 + V = Δu` tested against
`ρ̃_t - div(b · ρ̃) = Δρ̃`. Both Propositions 5.1 and 5.2 follow from this identity. -/
private theorem adjoint_duality_identity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : Euc d × ℝ → ℝ}
    {b : Euc d × ℝ → Euc d}
    (hu : ContDiffOn ℝ 1 u (univ ×ˢ Icc 0 T))
    (hux : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (univ ×ˢ Icc 0 T))
    (hρx : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hbx : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => b (x, t)))
    (hb_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hVx : ∀ t ∈ Icc 0 T, Continuous (fun x => V (x, t)))
    (h_hj : ∀ x, ∀ t ∈ Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Icc 0 T) t +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0)) =
      (∫ t in Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
        ((∑ i : Fin d, b (x, t) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
          V (x, t)) * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T) := by
  have hm : ContDiffOn ℝ 1 (fun p => u p * ρ p) (univ ×ˢ Icc 0 T) := hu.mul hρ
  have hftc := integral_sub_eq_integral_derivWithin hT hm ⟨hT.le, le_rfl⟩
  have hslice : ∀ s ∈ Ioc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => u (x, τ) * ρ (x, τ)) (Icc 0 T) s) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        ((∑ i : Fin d, b (x, s) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) -
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 -
          V (x, s)) * ρ (x, s)) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hprod_dt : ∀ x, derivWithin (fun τ => u (x, τ) * ρ (x, τ)) (Icc 0 T) s =
        derivWithin (fun τ => u (x, τ)) (Icc 0 T) s * ρ (x, s) +
          u (x, s) * derivWithin (fun τ => ρ (x, τ)) (Icc 0 T) s := fun x =>
      ((hasDerivWithinAt_slice_t_derivWithin hT hu x hsT).mul
        (hasDerivWithinAt_slice_t_derivWithin hT hρ x hsT)).derivWithin (uniqueDiffOn_Icc hT s hsT)
    have hu_dt : ∀ x, derivWithin (fun τ => u (x, τ)) (Icc 0 T) s =
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
          V (x, s) -
          ∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x :=
      fun x => by linarith [h_hj x s hsT]
    have hρ_dt : ∀ x, derivWithin (fun τ => ρ (x, τ)) (Icc 0 T) s =
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x) +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, s))) x :=
      fun x => by linarith [h_adj x s hsT]
    have hux_s := hux s hsT
    have hρx_s := hρx s hsT
    have hbx_s := hbx s hsT
    have hdu_cont : ∀ i : Fin d,
        Continuous (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) := fun i =>
      (hux_s.continuous_fderiv (by decide)).clm_apply continuous_const
    have hlapu_cont : Continuous (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) :=
      continuous_finsetSum univ fun i _ =>
        (((hux_s.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
          (by decide)).clm_apply continuous_const
    have hlapρ_cont : Continuous (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, s))) x) :=
      continuous_finsetSum univ fun i _ =>
        (((hρx_s.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous_fderiv
          (by decide)).clm_apply continuous_const
    have hflux_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y => b (y, s) i * ρ (y, s)) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hbx_s).mul (hρx_s.of_le (by decide))
    have hflux_per : ∀ i : Fin d,
        AnalysisBase.Domains.IsPeriodic (fun y => b (y, s) i * ρ (y, s)) := by
      intro i k y
      have hbp : b (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = b (y, s) := hb_per s hsT k y
      have hρp : ρ (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = ρ (y, s) := hρ_per s hsT k y
      dsimp only
      rw [hbp, hρp]
    have hdiv_cont : Continuous (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x) :=
      continuous_finsetSum univ fun i _ =>
        ((hflux_cd i).continuous_fderiv (by decide)).clm_apply continuous_const
    have hmain_cont : Continuous (fun x =>
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
          V (x, s)) * ρ (x, s)) :=
      (((continuous_finsetSum univ fun i _ => (hdu_cont i).pow 2).div_const 2).add
        (hVx s hsT)).mul hρx_s.continuous
    have hpt : ∀ x, derivWithin (fun τ => u (x, τ) * ρ (x, τ)) (Icc 0 T) s =
        (((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
            V (x, s)) * ρ (x, s) -
          (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) * ρ (x, s)) +
        (u (x, s) * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x) +
          u (x, s) * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, s))) x)) := by
      intro x
      rw [hprod_dt x, hu_dt x, hρ_dt x]
      ring
    simp_rw [hpt]
    have hi1 : IntegrableOn (fun x =>
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
          V (x, s)) * ρ (x, s)) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell hmain_cont
    have hi2 : IntegrableOn (fun x =>
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (hlapu_cont.mul hρx_s.continuous)
    have hi3 : IntegrableOn (fun x =>
        u (x, s) * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (hux_s.continuous.mul hdiv_cont)
    have hi4 : IntegrableOn (fun x =>
        u (x, s) * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, s))) x))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (hux_s.continuous.mul hlapρ_cont)
    have hi12 : IntegrableOn (fun x =>
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
            V (x, s)) * ρ (x, s) -
          (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s))) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) := hi1.sub hi2
    have hi34 : IntegrableOn (fun x =>
        u (x, s) * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x) +
          u (x, s) * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, s))) x))
        (AnalysisBase.Domains.euclideanCell d) := hi3.add hi4
    rw [integral_add hi12 hi34, integral_sub hi1 hi2, integral_add hi3 hi4]
    have hlap_eq := periodic_laplacian_ibp hux_s hρx_s (hu_per s hsT) (hρ_per s hsT)
    -- Integrate `u * div(b ρ)` by parts.
    have hdiv_ibp : (∫ x in AnalysisBase.Domains.euclideanCell d,
        u (x, s) * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x)) =
        -(∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, b (x, s) i *
            AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) * ρ (x, s)) := by
      have hlhs_i : ∀ i ∈ (univ : Finset (Fin d)),
          IntegrableOn (fun x => u (x, s) *
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * ρ (y, s)) x)
            (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
        AnalysisBase.Domains.integrableOn_euclideanCell
          (hux_s.continuous.mul
            (((hflux_cd i).continuous_fderiv (by decide)).clm_apply continuous_const))
      have hrhs_i : ∀ i ∈ (univ : Finset (Fin d)),
          IntegrableOn (fun x =>
            (b (x, s) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) * ρ (x, s))
            (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
        AnalysisBase.Domains.integrableOn_euclideanCell
          (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hbx_s.continuous).mul
            (hdu_cont i)).mul hρx_s.continuous))
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum univ hlhs_i, integral_finsetSum univ hrhs_i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hibp := periodic_ibp_contDiff_one (hux_s.of_le (by decide)) (hflux_cd i)
        (hu_per s hsT) (hflux_per i) i
      rw [hibp]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    have hi_bdu : IntegrableOn (fun x =>
        (∑ i : Fin d, b (x, s) i *
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) * ρ (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        ((continuous_finsetSum univ fun i _ =>
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hbx_s.continuous).mul
            (hdu_cont i)).mul hρx_s.continuous)
    rw [hlap_eq, hdiv_ibp]
    have hcombine : (∫ x in AnalysisBase.Domains.euclideanCell d,
        ((∑ i : Fin d, b (x, s) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) -
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 -
          V (x, s)) * ρ (x, s)) =
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, b (x, s) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) *
            ρ (x, s)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, s)) x) ^ 2) / 2 +
            V (x, s)) * ρ (x, s)) := by
      rw [← integral_sub hi_bdu hi1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [hcombine]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_neg] at hftc
  linarith

/-! ### Proposition 5.1: Adjoint representation formula -/

/-- **Adjoint representation formula for the viscous Hamilton–Jacobi equation** (GPV, Chapter 5,
§5.1, Proposition 5.1, printed p. 51).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and `ρ` of the
adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ` on `ℝ^d × [0, T]` (`0 < T`),
$$\int_{\mathbb{T}^d} u(x, 0)\,\rho(x, 0)\,dx
  = \int_0^T \int_{\mathbb{T}^d} \Bigl(\frac{|Du|^2}{2} - V(x, t)\Bigr)\rho(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} u(x, T)\,\rho(x, T)\,dx.$$
In the book, `ρ(·, 0) = δ_{x_0}` evaluates the left-hand side to `u(x_0, 0)`. -/
theorem adjoint_representation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hVx : ∀ t ∈ Set.Icc 0 T, Continuous (fun x => V (x, t)))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => u (z, t)) y * ρ (y, t)) x =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0)) =
      (∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
        ((∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
          V (x, t)) * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T) := by
  let b : Euc d × ℝ → Euc d :=
    fun p => WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1)
  have hbx : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => b (x, t)) := by
    intro t ht
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.mpr fun i => ?_
    exact ((hux t ht).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hb_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)) := by
    intro t ht k x
    ext i
    exact (hu_per t ht).partialDeriv i k x
  have hid := adjoint_duality_identity hT hu hux hu_per hρ hρx hρ_per hbx hb_per hVx h_hj h_adj
  rw [hid]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hsq : (∑ i : Fin d, b (x, t) i *
      AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) =
      ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp only [b, sq]
  change ((∑ i : Fin d, b (x, t) i *
      AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
    (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
    V (x, t)) * ρ (x, t) = _
  rw [hsq]
  ring

/-! ### Proposition 5.2: Controlled adjoint upper bound -/

/-- **Adjoint upper bound for the viscous Hamilton–Jacobi equation** (GPV, Chapter 5, §5.1,
Proposition 5.2, printed pp. 51–52).

For smooth spatially periodic solutions `u` of `-u_t + |Du|² / 2 + V = Δu` and nonnegative `ρ̃`
of the controlled adjoint equation `ρ̃_t - div(b · ρ̃) = Δρ̃` on `ℝ^d × [0, T]` (`0 < T`),
$$\int_{\mathbb{T}^d} u(x, 0)\,\tilde{\rho}(x, 0)\,dx
  \le \int_0^T \int_{\mathbb{T}^d} \Bigl(\frac{|b|^2}{2} - V(x, t)\Bigr)\tilde{\rho}(x, t)\,dx\,dt
    + \int_{\mathbb{T}^d} u(x, T)\,\tilde{\rho}(x, T)\,dx.$$
In the book, `ρ̃(·, 0) = δ_{x_0}` evaluates the left-hand side to `u(x_0, 0)`. -/
theorem adjoint_upper_bound {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u ρ V : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hρ : ContDiffOn ℝ 1 ρ (Set.univ ×ˢ Set.Icc 0 T))
    (hρx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => ρ (x, t)))
    (hρ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => ρ (x, t)))
    (hρ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ρ (x, t))
    (hb : ContinuousOn b (Set.univ ×ˢ Set.Icc 0 T))
    (hbx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (fun x => b (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hV : ContinuousOn V (Set.univ ×ˢ Set.Icc 0 T))
    (h_hj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 +
        V (x, t) =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (h_adj : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t -
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => ρ (y, t))) x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, u (x, 0) * ρ (x, 0)) ≤
      (∫ t in Set.Ioc 0 T, ∫ x in AnalysisBase.Domains.euclideanCell d,
        (‖b (x, t)‖ ^ 2 / 2 - V (x, t)) * ρ (x, t)) +
      ∫ x in AnalysisBase.Domains.euclideanCell d, u (x, T) * ρ (x, T) := by
  have hVx : ∀ t ∈ Icc 0 T, Continuous (fun x => V (x, t)) := fun t ht =>
    continuousOn_univ.mp
      (hV.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, ht⟩)
  have hid := adjoint_duality_identity hT hu hux hu_per hρ hρx hρ_per hbx hb_per hVx h_hj h_adj
  rw [hid]
  refine add_le_add_left ?_ _
  -- Integrability of the LHS and RHS outer time integrals on `Ioc 0 T`.
  let K : Set (Euc d × ℝ) := {x : Euc d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Icc 0 T := fun p hp => ⟨trivial, hp.2⟩
  have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 T ⊆ K :=
    fun p hp => ⟨fun i => Ioc_subset_Icc_self (hp.1 i), Ioc_subset_Icc_self hp.2⟩
  have hQ : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := Euc d)).prod (uniqueDiffOn_Icc hT)
  have hdu_cont_joint : ∀ i : Fin d, ContinuousOn (fun p : Euc d × ℝ =>
      AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) (Set.univ ×ˢ Icc 0 T) := by
    intro i
    have hc : ContinuousOn (fun p : Euc d × ℝ =>
        fderivWithin ℝ u (Set.univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0))
        (Set.univ ×ˢ Icc 0 T) :=
      (hu.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
    refine hc.congr fun p hp => ?_
    have hdiff := (hu.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hinl : HasFDerivAt (fun y : Euc d => (y, p.2))
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hmaps : Set.MapsTo (fun y : Euc d => (y, p.2)) Set.univ (Set.univ ×ˢ Icc 0 T) :=
      fun _ _ => ⟨trivial, hp.2⟩
    have hcomp : HasFDerivWithinAt (fun y => u (y, p.2))
        ((fderivWithin ℝ u (Set.univ ×ˢ Icc 0 T) p).comp
          (ContinuousLinearMap.inl ℝ (Euc d) ℝ)) Set.univ p.1 :=
      hdiff.comp p.1 hinl.hasFDerivWithinAt hmaps
    have hfderiv := (hasFDerivWithinAt_univ.mp hcomp).fderiv
    simp [AnalysisBase.Domains.partialDeriv, hfderiv]
  have hL_cont : ContinuousOn (fun p : Euc d × ℝ =>
      ((∑ i : Fin d, b p i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) -
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) ^ 2) / 2 -
        V p) * ρ p) (Set.univ ×ˢ Icc 0 T) := by
    refine (((continuousOn_finsetSum univ fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hb).mul
        (hdu_cont_joint i)).sub
      ((continuousOn_finsetSum univ fun i _ => (hdu_cont_joint i).pow 2).div_const 2)).sub
      hV).mul hρ.continuousOn
  have hR_cont : ContinuousOn (fun p : Euc d × ℝ =>
      (‖b p‖ ^ 2 / 2 - V p) * ρ p) (Set.univ ×ˢ Icc 0 T) :=
    (((hb.norm.pow 2).div_const 2).sub hV).mul hρ.continuousOn
  have hL_prod : Integrable (fun p : Euc d × ℝ =>
      ((∑ i : Fin d, b p i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) -
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, p.2)) p.1) ^ 2) / 2 -
        V p) * ρ p)
      ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
        (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    exact ((hL_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
  have hR_prod : Integrable (fun p : Euc d × ℝ => (‖b p‖ ^ 2 / 2 - V p) * ρ p)
      ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
        (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    exact ((hR_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
  have hL_int : IntegrableOn (fun t => ∫ x in AnalysisBase.Domains.euclideanCell d,
      ((∑ i : Fin d, b (x, t) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
        V (x, t)) * ρ (x, t)) (Ioc 0 T) :=
    hL_prod.integral_prod_right
  have hR_int : IntegrableOn (fun t => ∫ x in AnalysisBase.Domains.euclideanCell d,
      (‖b (x, t)‖ ^ 2 / 2 - V (x, t)) * ρ (x, t)) (Ioc 0 T) :=
    hR_prod.integral_prod_right
  refine setIntegral_mono_on hL_int hR_int measurableSet_Ioc fun t ht => ?_
  have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hL_x : IntegrableOn (fun x =>
      ((∑ i : Fin d, b (x, t) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) -
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) / 2 -
        V (x, t)) * ρ (x, t)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (continuousOn_univ.mp
        (hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ => ⟨trivial, htT⟩))
  have hR_x : IntegrableOn (fun x => (‖b (x, t)‖ ^ 2 / 2 - V (x, t)) * ρ (x, t))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (continuousOn_univ.mp
        (hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ => ⟨trivial, htT⟩))
  refine setIntegral_mono_on hL_x hR_x
    (by
      have h := MeasurableSet.univ_pi' (fun _ : Fin d =>
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)))
      exact h.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
    fun x _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hρ_nonneg x t htT)
  have hnorm_sq : ‖b (x, t)‖ ^ 2 = ∑ i : Fin d, (b (x, t) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
  rw [hnorm_sq]
  have hcs : ∑ i : Fin d,
      (b (x, t) i * AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x -
        (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2 / 2) ≤
      ∑ i : Fin d, (b (x, t) i) ^ 2 / 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (b (x, t) i -
        AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2 := sq_nonneg _
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hcs
  linarith

end PDEBase.FokkerPlanck
