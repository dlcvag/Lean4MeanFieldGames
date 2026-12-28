/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.TorusW2p
import AnalysisBase.Sobolev.TorusMollifier
import AnalysisBase.Sobolev.TorusRellich
import PDEBase.Interface.HessianLp
import PDEBase.Interface.LaplacianProduct

/-! # Global Calderón–Zygmund and elliptic `W^{2,p}` estimates on the torus

This module proves global `L^p` Hessian estimates (`1 < p < ∞`), `W^{2,p}` gradient interpolation
(`1 ≤ p < ∞`), and global a priori estimates for nondivergence second-order elliptic equations with
scalar leading coefficient `a(x) Δu + b(x) · ∇u + c(x) u = f` on `UnitAddTorus (Fin d)` for every
dimension `d : ℕ` (`d = 0` included).

Sources:
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
  (`GilTru`), Theorem 9.9 (p. 230), Theorem 9.11 (p. 235), and Theorem 7.28 (p. 173).
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`),
  Chapter 6. -/

open MeasureTheory Filter Set Topology
open AnalysisBase.Domains AnalysisBase.Sobolev
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal SchwartzMap

noncomputable section

namespace PDEBase.Elliptic

private lemma contDiff_fderiv_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)

private lemma contDiffAt_two_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) : ContDiffAt ℝ 2 f x :=
  (hf.of_le (by simp)).contDiffAt

/-! ### Cube cutoffs and uniform derivative bounds -/

section Cutoffs

private def eta1D (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

private lemma eta1D_contDiff : ContDiff ℝ ∞ eta1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private lemma eta1D_bounds (t : ℝ) : 0 ≤ eta1D t ∧ eta1D t ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc eta1D t
      = Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t) := rfl
    _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma eta1D_eq_one {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : eta1D t = 1 := by
  have h1 : Real.smoothTransition (2 - t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [ht.2])
  have h2 : Real.smoothTransition (2 + t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [ht.1])
  simp only [eta1D, h1, h2, mul_one]

private lemma eta1D_eq_zero {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 2) : eta1D t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · simp only [eta1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + t ≤ 0), mul_zero]
  · simp only [eta1D, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - t ≤ 0), zero_mul]

private def closedBox (m : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ k : Fin m, z k ∈ Icc (-R) R}

private def openBox (m : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ k : Fin m, z k ∈ Ioo (-R) R}

private def box (m M : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ k : Fin m, z k ∈ Ioc (-(M : ℝ)) (M : ℝ)}

private lemma isClosed_closedBox (m : ℕ) (R : ℝ) : IsClosed (closedBox m R) := by
  have h : closedBox m R = ⋂ k : Fin m, (fun z : EuclideanSpace ℝ (Fin m) => z k) ⁻¹'
      Icc (-R) R := by ext z; simp [closedBox]
  rw [h]
  exact isClosed_iInter fun k =>
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) k)

private lemma isCompact_closedBox (m : ℕ) (R : ℝ) : IsCompact (closedBox m R) := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Icc (-R) R
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have himg : closedBox m R = (WithLp.toLp 2) '' K := by
    ext z; refine ⟨fun hz => ⟨WithLp.ofLp z, fun k _ => hz k, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ k; exact hy k (mem_univ k)
  rw [himg]
  exact hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.continuous

private lemma isOpen_openBox (m : ℕ) (R : ℝ) : IsOpen (openBox m R) := by
  have h : openBox m R = ⋂ k : Fin m, (fun z : EuclideanSpace ℝ (Fin m) => z k) ⁻¹'
      Ioo (-R) R := by ext z; simp [openBox]
  rw [h]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) k)

private lemma measurableSet_closedBox (m : ℕ) (R : ℝ) : MeasurableSet (closedBox m R) :=
  (isClosed_closedBox m R).measurableSet

private lemma measurableSet_openBox (m : ℕ) (R : ℝ) : MeasurableSet (openBox m R) :=
  (isOpen_openBox m R).measurableSet

private lemma measurableSet_box (m M : ℕ) : MeasurableSet (box m M) :=
  (MeasurableSet.univ_pi' fun _ : Fin m => (measurableSet_Ioc : MeasurableSet
    (Ioc (-(M : ℝ)) (M : ℝ)))).preimage
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable

private def cubeCutoff (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ k : Fin m, eta1D (z k)

private lemma cubeCutoff_contDiff (m : ℕ) : ContDiff ℝ ∞ (cubeCutoff m) :=
  contDiff_prod fun k _ => eta1D_contDiff.comp (contDiff_piLp_apply (p := 2) (i := k))

private lemma cubeCutoff_bounds (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ cubeCutoff m z ∧ cubeCutoff m z ≤ 1 :=
  ⟨Finset.prod_nonneg fun k _ => (eta1D_bounds (z k)).1,
    Finset.prod_le_one₀ (fun k _ => (eta1D_bounds (z k)).1) fun k _ => (eta1D_bounds (z k)).2⟩

private lemma cubeCutoff_eq_one {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ closedBox m 1) : cubeCutoff m z = 1 :=
  Finset.prod_eq_one fun k _ => eta1D_eq_one (hz k)

private lemma cubeCutoff_eq_zero {m : ℕ} {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∉ closedBox m 2) : cubeCutoff m z = 0 := by
  simp only [closedBox, mem_ofPred_eq, not_forall] at hz
  obtain ⟨k, hk⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ k) (eta1D_eq_zero hk)

private lemma cubeCutoff_deriv_bounds (m : ℕ) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ w : EuclideanSpace ℝ (Fin m), ‖∇ (cubeCutoff m) w‖ ≤ B₁) ∧
      (∀ w : EuclideanSpace ℝ (Fin m), |Δ (cubeCutoff m) w| ≤ B₂) := by
  let ζ := cubeCutoff m
  have hζ := cubeCutoff_contDiff m
  have hgrad_cont : Continuous (fun w : EuclideanSpace ℝ (Fin m) => ‖∇ ζ w‖) := by
    have hfd : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
    have hgrad_eq : ∇ ζ = fun w : EuclideanSpace ℝ (Fin m) =>
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ ζ w) := rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp hfd).norm
  have hlap_eq : ∀ w : EuclideanSpace ℝ (Fin m), Δ ζ w = ∑ k : Fin m, fderiv ℝ
      (fun y => fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) w
        (EuclideanSpace.basisFun (Fin m) ℝ k) := fun w =>
    laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
      ((contDiff_fderiv_infty hζ).differentiable (by simp) w)
  have hlap_cont : Continuous (fun w : EuclideanSpace ℝ (Fin m) => |Δ ζ w|) := by
    rw [show (fun w : EuclideanSpace ℝ (Fin m) => |Δ ζ w|) = fun w =>
        |∑ k : Fin m, fderiv ℝ
          (fun y => fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) w
            (EuclideanSpace.basisFun (Fin m) ℝ k)| from funext fun w => congrArg abs (hlap_eq w)]
    refine (continuous_finsetSum Finset.univ fun k _ => ?_).abs
    have hcd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) =>
        fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) :=
      (contDiff_fderiv_infty hζ).clm_apply contDiff_const
    exact (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨w₁, -, hw₁⟩ := (isCompact_closedBox m 2).exists_isMaxOn
    ⟨0, fun _ => ⟨by norm_num, by norm_num⟩⟩ hgrad_cont.continuousOn
  obtain ⟨w₂, -, hw₂⟩ := (isCompact_closedBox m 2).exists_isMaxOn
    ⟨0, fun _ => ⟨by norm_num, by norm_num⟩⟩ hlap_cont.continuousOn
  refine ⟨‖∇ ζ w₁‖, |Δ ζ w₂|, norm_nonneg _, abs_nonneg _, fun w => ?_, fun w => ?_⟩
  · by_cases hw : w ∈ closedBox m 2
    · exact hw₁ hw
    · have hev : ζ =ᶠ[𝓝 w] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(closedBox m 2)ᶜ, (isClosed_closedBox m 2).isOpen_compl.mem_nhds hw,
          fun _ hy => cubeCutoff_eq_zero hy⟩
      have hfd0 : fderiv ℝ ζ w = 0 := by rw [hev.fderiv_eq]; simp
      change ‖∇ ζ w‖ ≤ ‖∇ ζ w₁‖
      simp only [gradient, hfd0, map_zero, norm_zero]; exact norm_nonneg _
  · by_cases hw : w ∈ closedBox m 2
    · exact hw₂ hw
    · have hev : ∀ᶠ y in 𝓝 w, ζ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_closedBox m 2).isOpen_compl.mem_nhds hw] with y hy
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(closedBox m 2)ᶜ, (isClosed_closedBox m 2).isOpen_compl.mem_nhds hy,
            fun _ hz => cubeCutoff_eq_zero hz⟩
      have hev_fd : fderiv ℝ ζ =ᶠ[𝓝 w] 0 := by
        filter_upwards [hev] with y hy; rw [hy.fderiv_eq]; simp
      rw [hlap_eq w]
      have hsum0 : ∑ k : Fin m, fderiv ℝ
          (fun y => fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) w
            (EuclideanSpace.basisFun (Fin m) ℝ k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hcomp : (fun y => fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hev_fd] with y hy; simp [hy]
        rw [hcomp.fderiv_eq]; simp
      rw [hsum0, abs_zero]; exact abs_nonneg _

private def scaledCutoff (m N : ℕ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  cubeCutoff m ((N : ℝ)⁻¹ • z)

private lemma scaledCutoff_contDiff (m N : ℕ) : ContDiff ℝ ∞ (scaledCutoff m N) :=
  (cubeCutoff_contDiff m).comp (contDiff_id.const_smul (N : ℝ)⁻¹)

private lemma scaledCutoff_bounds (m N : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ scaledCutoff m N z ∧ scaledCutoff m N z ≤ 1 :=
  cubeCutoff_bounds m _

private lemma scaledCutoff_eq_one {m N : ℕ} (hN : 1 ≤ N) {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ closedBox m N) : scaledCutoff m N z = 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  refine cubeCutoff_eq_one fun k => ?_
  change (N : ℝ)⁻¹ * z k ∈ Icc (-1) 1
  have h1 := hz k
  refine ⟨?_, ?_⟩
  · exact (le_inv_mul_iff₀ hNp).mpr (by linarith [h1.1])
  · exact (inv_mul_le_iff₀ hNp).mpr (by rw [mul_one]; exact h1.2)

private lemma scaledCutoff_eq_zero {m N : ℕ} (hN : 1 ≤ N) {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∉ closedBox m (2 * N)) : scaledCutoff m N z = 0 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  refine cubeCutoff_eq_zero fun hc => hz fun k => ?_
  have hk := hc k
  change (N : ℝ)⁻¹ * z k ∈ Icc (-2) 2 at hk
  refine ⟨?_, ?_⟩
  · have h1 := (le_inv_mul_iff₀ hNp).mp hk.1; linarith
  · have h2 := (inv_mul_le_iff₀ hNp).mp hk.2; linarith

private lemma scaledCutoff_hasCompactSupport {m N : ℕ} (hN : 1 ≤ N) :
    HasCompactSupport (scaledCutoff m N) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox m (2 * N)) fun _ hz =>
    by_contra fun h => hz (scaledCutoff_eq_zero hN h)

private lemma scaledCutoff_deriv_bounds (m : ℕ) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ (N : ℕ) (_ : 1 ≤ N) (z : EuclideanSpace ℝ (Fin m)), ‖∇ (scaledCutoff m N) z‖ ≤ B₁ / N) ∧
      (∀ (N : ℕ) (_ : 1 ≤ N) (z : EuclideanSpace ℝ (Fin m)),
        |Δ (scaledCutoff m N) z| ≤ B₂ / N ^ 2) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hgrad, hlap⟩ := cubeCutoff_deriv_bounds m
  let E := EuclideanSpace ℝ (Fin m)
  let ζ := cubeCutoff m
  refine ⟨B₁, B₂, hB₁, hB₂, fun N hN z => ?_, fun N hN z => ?_⟩
  · have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have hfd : fderiv ℝ (scaledCutoff m N) z = (N : ℝ)⁻¹ • fderiv ℝ ζ ((N : ℝ)⁻¹ • z) := by
      change fderiv ℝ (fun y => ζ ((N : ℝ)⁻¹ • y)) z = _; exact fderiv_comp_smul (N : ℝ)⁻¹
    have hnorm : ‖∇ (scaledCutoff m N) z‖ = (N : ℝ)⁻¹ * ‖∇ ζ ((N : ℝ)⁻¹ • z)‖ := by
      simp only [gradient, LinearIsometryEquiv.norm_map, hfd, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNp.le)]
    rw [hnorm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hgrad _) (inv_nonneg.mpr hNp.le)
  · have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have hfd1 : ∀ y : E, fderiv ℝ (scaledCutoff m N) y =
        (N : ℝ)⁻¹ • fderiv ℝ ζ ((N : ℝ)⁻¹ • y) := fun y => fderiv_comp_smul (N : ℝ)⁻¹
    have hlap1 := laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
      ((contDiff_fderiv_infty (scaledCutoff_contDiff m N)).differentiable (by simp) z)
    have hlap0 := laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
      ((contDiff_fderiv_infty (cubeCutoff_contDiff m)).differentiable (by simp) ((N : ℝ)⁻¹ • z))
    have hterm : ∀ k : Fin m,
        fderiv ℝ (fun y => fderiv ℝ (scaledCutoff m N) y (EuclideanSpace.basisFun (Fin m) ℝ k)) z
          (EuclideanSpace.basisFun (Fin m) ℝ k) =
        ((N : ℝ)⁻¹) ^ 2 *
          fderiv ℝ (fun y => fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin m) ℝ k)) ((N : ℝ)⁻¹ • z)
            (EuclideanSpace.basisFun (Fin m) ℝ k) := fun k => by
      let v := EuclideanSpace.basisFun (Fin m) ℝ k
      have hfun : (fun y : E => fderiv ℝ (scaledCutoff m N) y v) =
          (N : ℝ)⁻¹ • (fun y : E => fderiv ℝ ζ ((N : ℝ)⁻¹ • y) v) := by
        ext y; simp [hfd1 y, v]
      have hdiff : DifferentiableAt ℝ (fun y : E => fderiv ℝ ζ ((N : ℝ)⁻¹ • y) v) z := by
        have hcd : ContDiff ℝ ∞ (fun y : E => fderiv ℝ ζ y v) :=
          (contDiff_fderiv_infty (cubeCutoff_contDiff m)).clm_apply contDiff_const
        exact (hcd.comp (contDiff_id.const_smul (N : ℝ)⁻¹)).differentiable (by simp) z
      rw [hfun, fderiv_const_smul hdiff,
        fderiv_comp_smul (f := fun y : E => fderiv ℝ ζ y v) (N : ℝ)⁻¹]
      simp only [smul_apply, smul_eq_mul]; ring
    rw [hlap1]
    have hsum_eq : ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (scaledCutoff m N) y
        (EuclideanSpace.basisFun (Fin m) ℝ k)) z (EuclideanSpace.basisFun (Fin m) ℝ k) =
        ((N : ℝ)⁻¹) ^ 2 * Δ ζ ((N : ℝ)⁻¹ • z) := by
      simp_rw [hterm]; rw [← Finset.mul_sum, ← hlap0]
    rw [hsum_eq, abs_mul, abs_of_nonneg (sq_nonneg _), div_eq_inv_mul, inv_pow]
    exact mul_le_mul_of_nonneg_left (hlap _) (inv_nonneg.mpr (sq_nonneg _))

end Cutoffs

/-! ### Periodic cell counting and dummy-variable Fubini -/

section CellCounting

private def piBox (m : ℕ) (a b : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ => Ioc a b

private lemma box_eq_preimage (m M : ℕ) :
    box m M = WithLp.ofLp ⁻¹' piBox m (-(M : ℝ)) (M : ℝ) := by
  ext z; simp [box, piBox]

private lemma volume_box (m M : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))) (box m M) = (ENNReal.ofReal (2 * M)) ^ m := by
  rw [box_eq_preimage, piBox, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]

private lemma restrict_openBox_eq_box (m M : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (openBox m (M : ℝ)) =
      volume.restrict (box m M) := by
  apply Measure.restrict_congr_set
  have h : {x : Fin m → ℝ | ∀ k, x k ∈ Ioo (-(M : ℝ)) (M : ℝ)} =ᵐ[volume]
      {x : Fin m → ℝ | ∀ k, x k ∈ Ioc (-(M : ℝ)) (M : ℝ)} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin m => (volume : Measure ℝ))
        (s := fun _ => Ioo (-(M : ℝ)) (M : ℝ)) (t := fun _ => Ioc (-(M : ℝ)) (M : ℝ))
        (fun _ _ => Ioo_ae_eq_Ioc))
  exact (PiLp.volume_preserving_ofLp (Fin m)).quasiMeasurePreserving.preimage_ae_eq h

private lemma restrict_closedBox_eq_box (m M : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (closedBox m (M : ℝ)) =
      volume.restrict (box m M) := by
  apply Measure.restrict_congr_set
  have h : {x : Fin m → ℝ | ∀ k, x k ∈ Ioc (-(M : ℝ)) (M : ℝ)} =ᵐ[volume]
      {x : Fin m → ℝ | ∀ k, x k ∈ Icc (-(M : ℝ)) (M : ℝ)} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin m => (volume : Measure ℝ))
        (s := fun _ => Ioc (-(M : ℝ)) (M : ℝ)) (t := fun _ => Icc (-(M : ℝ)) (M : ℝ))
        (fun _ _ => Ioc_ae_eq_Icc))
  exact ((PiLp.volume_preserving_ofLp (Fin m)).quasiMeasurePreserving.preimage_ae_eq h).symm

private lemma measurableSet_euclideanCell (m : ℕ) : MeasurableSet (euclideanCell m) :=
  (MeasurableSet.univ_pi' fun _ : Fin m =>
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable

private lemma lintegral_box_periodic {m M : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → ℝ≥0∞}
    (hF_per : ∀ (k : Fin m → ℤ) z, F (z + WithLp.toLp 2 (fun j => (k j : ℝ))) = F z) :
    ∫⁻ z in box m M, F z = (((2 * M : ℕ) : ℝ≥0∞) ^ m) * ∫⁻ z in euclideanCell m, F z := by
  let shift (k : Fin m → ℤ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
    z + WithLp.toLp 2 (fun j => (k j : ℝ))
  let cell (k : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) := shift k '' euclideanCell m
  let K : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(M : ℤ)) (M : ℤ)
  have hcov : box m M = ⋃ k ∈ K, cell k := by
    ext z; refine ⟨fun hz => ?_, fun h => ?_⟩
    · let k : Fin m → ℤ := fun j => ⌈z j⌉ - 1
      have hk : k ∈ K := Fintype.mem_piFinset.mpr fun j => by
        rw [Finset.mem_Ico]
        have h1 : (-(M : ℝ)) < z j := (hz j).1
        have h2 : z j ≤ M := (hz j).2
        have hc1 : -(M : ℤ) < ⌈z j⌉ := by exact_mod_cast h1.trans_le (Int.le_ceil _)
        have hc2 : ⌈z j⌉ ≤ M := Int.ceil_le.mpr h2
        dsimp only [k]
        omega
      refine mem_iUnion₂.mpr ⟨k, hk, z - WithLp.toLp 2 (fun j => (k j : ℝ)), ?_, sub_add_cancel _ _⟩
      intro j
      change z j - (k j : ℝ) ∈ Ioc 0 1
      have hceil1 : z j ≤ (⌈z j⌉ : ℝ) := Int.le_ceil _
      have hceil2 : ((⌈z j⌉ : ℝ) - 1) < z j := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
      have hcast : (k j : ℝ) = (⌈z j⌉ : ℝ) - 1 := by simp [k]
      rw [hcast]; constructor <;> linarith
    · rcases mem_iUnion₂.mp h with ⟨k, hk, y, hy, rfl⟩
      intro j
      have hkj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk j)
      have hj1 : (-(M : ℝ)) ≤ (k j : ℝ) := by exact_mod_cast hkj.1
      have hj2 : (k j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkj.2
      change y j + (k j : ℝ) ∈ Ioc (-(M : ℝ)) (M : ℝ)
      exact ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
  have hdisj : Set.PairwiseDisjoint (↑K : Set (Fin m → ℤ)) cell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro z ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
    apply hne; funext j
    have hdiff : y₁ j + (k₁ j : ℝ) = y₂ j + (k₂ j : ℝ) :=
      congrArg (fun w : EuclideanSpace ℝ (Fin m) => w j) (h1.trans h2.symm)
    have hlt1 : y₁ j - y₂ j < 1 := by linarith [(hy₁ j).2, (hy₂ j).1]
    have hlt2 : -1 < y₁ j - y₂ j := by linarith [(hy₁ j).1, (hy₂ j).2]
    have hsub : ((k₂ j - k₁ j : ℤ) : ℝ) = y₁ j - y₂ j := by push_cast; linarith
    have habsR : ((|k₂ j - k₁ j| : ℤ) : ℝ) < (1 : ℤ) := by
      rw [Int.cast_abs, hsub, Int.cast_one]
      exact abs_lt.mpr ⟨hlt2, hlt1⟩
    have habs : |k₂ j - k₁ j| < 1 := Int.cast_lt.mp habsR
    have hz0 : k₂ j - k₁ j = 0 := Int.abs_lt_one_iff.mp habs
    omega
  have hemb : ∀ k, MeasurableEmbedding (shift k) := fun k =>
    (Homeomorph.addRight (WithLp.toLp 2 (fun j => (k j : ℝ)))).measurableEmbedding
  have hmeas : ∀ k ∈ K, MeasurableSet (cell k) := fun k _ =>
    (hemb k).measurableSet_image.mpr (measurableSet_euclideanCell m)
  rw [hcov, lintegral_biUnion_finset hdisj hmeas]
  have hterm : ∀ k ∈ K, ∫⁻ z in cell k, F z = ∫⁻ z in euclideanCell m, F z := fun k _ => by
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (WithLp.toLp 2 (fun j => (k j : ℝ)))
    rw [← hmp.setLIntegral_comp_emb (hemb k) F (euclideanCell m)]
    exact setLIntegral_congr_fun (measurableSet_euclideanCell m) (fun z _ => hF_per k z)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : K.card = (2 * M) ^ m := by
    rw [show K.card = (Finset.Ico (-(M : ℤ)) (M : ℤ)).card ^ m from
      Fintype.card_piFinset_const _ m, Int.card_Ico]
    congr 1
    omega
  rw [hcard, Nat.cast_pow]

private def projDummy (d : ℕ) : EuclideanSpace ℝ (Fin (d + 3)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (fun i => z (Fin.castAdd 3 i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun z => by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg z)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hsub := Finset.sum_image (f := fun k : Fin (d + 3) => ‖z k‖ ^ 2)
        (s := (Finset.univ : Finset (Fin d))) (g := Fin.castAdd 3)
        (fun _ _ _ _ h => Fin.castAdd_injective d 3 h)
      exact hsub.symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

private lemma projDummy_norm_le_one (d : ℕ) : ‖projDummy d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma projDummy_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 3))) (i : Fin d) :
    projDummy d z i = z (Fin.castAdd 3 i) := rfl

private lemma projDummy_single_castAdd (d : ℕ) (i : Fin d) :
    projDummy d (EuclideanSpace.single (Fin.castAdd 3 i) 1) = EuclideanSpace.single i 1 := by
  ext a
  rw [projDummy_apply, EuclideanSpace.single, EuclideanSpace.single, PiLp.single_apply,
    PiLp.single_apply]
  simp [Fin.castAdd_inj]

private lemma projDummy_single_natAdd (d : ℕ) (r : Fin 3) :
    projDummy d (EuclideanSpace.single (Fin.natAdd d r) 1) = 0 := by
  ext a
  rw [projDummy_apply, EuclideanSpace.single, PiLp.single_apply]
  have hne : Fin.castAdd 3 a ≠ Fin.natAdd d r := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp [hne]

private lemma projDummy_periodic (d : ℕ) {E : Type*} {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : IsPeriodic g) (k : Fin (d + 3) → ℤ) (z : EuclideanSpace ℝ (Fin (d + 3))) :
    g (projDummy d (z + WithLp.toLp 2 (fun j => (k j : ℝ)))) = g (projDummy d z) := by
  have heq : projDummy d (z + WithLp.toLp 2 (fun j => (k j : ℝ))) =
      projDummy d z + WithLp.toLp 2 (fun i => (k (Fin.castAdd 3 i) : ℝ)) := rfl
  rw [heq]; exact hg _ _

private lemma piCell_eq_pi (k : ℕ) : piCell k = Set.univ.pi fun _ => Ioc (0 : ℝ) 1 := by
  ext x; simp [piCell]

private lemma lintegral_euclideanCell_projDummy (d : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z in euclideanCell (d + 3), g (projDummy d z) = ∫⁻ x in euclideanCell d, g x := by
  let E := (Fin d → ℝ) × (Fin 3 → ℝ)
  let e : (Fin (d + 3) → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 3) => ℝ) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin 3 => ℝ))
  let Φ : E → EuclideanSpace ℝ (Fin (d + 3)) := fun p => WithLp.toLp 2 (e.symm p)
  have he_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + 3) => ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin 3 => ℝ)).symm
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (d + 3))).comp he_mp
  have hΦ_left : ∀ (p : E) (i : Fin d), Φ p (Fin.castAdd 3 i) = p.1 i := fun p i => by
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 3) => ℝ) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin 3 => ℝ)).symm p)
        (Fin.castAdd 3 i) = p.1 i
    rw [← finSumFinEquiv_apply_left i, MeasurableEquiv.piCongrLeft_apply_apply]; rfl
  have hΦ_right : ∀ (p : E) (r : Fin 3), Φ p (Fin.natAdd d r) = p.2 r := fun p r => by
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 3) => ℝ) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin 3 => ℝ)).symm p)
        (Fin.natAdd d r) = p.2 r
    rw [← finSumFinEquiv_apply_right r, MeasurableEquiv.piCongrLeft_apply_apply]; rfl
  have hpre : Φ ⁻¹' euclideanCell (d + 3) = piCell d ×ˢ piCell 3 := by
    ext p; constructor
    · intro hp
      refine ⟨fun i => ?_, fun r => ?_⟩
      · rw [← hΦ_left p i]; exact hp (Fin.castAdd 3 i)
      · rw [← hΦ_right p r]; exact hp (Fin.natAdd d r)
    · rintro ⟨hp1, hp2⟩ k
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
      rcases j with i | r
      · change Φ p (Fin.castAdd 3 i) ∈ Ioc 0 1
        rw [hΦ_left p i]; exact hp1 i
      · change Φ p (Fin.natAdd d r) ∈ Ioc 0 1
        rw [hΦ_right p r]; exact hp2 r
  have hmp_cell : MeasurePreserving Φ ((volume.prod volume).restrict (piCell d ×ˢ piCell 3))
      (volume.restrict (euclideanCell (d + 3))) := by
    simpa only [hpre] using hΦ_mp.restrict_preimage (measurableSet_euclideanCell (d + 3))
  have h_comp : ∫⁻ z in euclideanCell (d + 3), g (projDummy d z) =
      ∫⁻ p in piCell d ×ˢ piCell 3, g (WithLp.toLp 2 p.1) ∂(volume.prod volume) := by
    change ∫⁻ z in euclideanCell (d + 3), (g ∘ projDummy d) z = _
    rw [← hmp_cell.lintegral_comp (hg.comp (projDummy d).continuous.measurable)]
    refine setLIntegral_congr_fun ?_ fun p _ => ?_
    · rw [piCell_eq_pi, piCell_eq_pi]
      exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    · change g (projDummy d (Φ p)) = g (WithLp.toLp 2 p.1)
      congr 1; ext i; exact hΦ_left p i
  have hgm : AEMeasurable (fun p : E => g (WithLp.toLp 2 p.1))
      ((volume.prod volume).restrict (piCell d ×ˢ piCell 3)) :=
    (hg.comp ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp measurable_fst)).aemeasurable
  rw [h_comp, setLIntegral_prod _ hgm]
  have hpi3 : (volume : Measure (Fin 3 → ℝ)) (piCell 3) = 1 := by
    rw [piCell_eq_pi, volume_pi_pi]; simp [Real.volume_Ioc]
  have hinner : ∀ x : Fin d → ℝ,
      (∫⁻ _ in piCell 3, g (WithLp.toLp 2 x) ∂volume) = g (WithLp.toLp 2 x) := fun x => by
    rw [setLIntegral_const, hpi3, mul_one]
  simp_rw [hinner]
  exact (toLp_cell_measurePreserving d).lintegral_comp hg

private lemma eLpNorm_box_comp_projDummy {d M : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ψ : SmoothPeriodic d) :
    eLpNorm (fun z => ψ (projDummy d z)) p (volume.restrict (box (d + 3) M)) =
      (((2 * M : ℕ) : ℝ≥0∞) ^ (d + 3)) ^ (1 / p.toReal) *
        eLpNorm ψ.toTorus p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖ψ x‖ₑ ^ p.toReal) :=
    (ENNReal.continuous_rpow_const.comp ψ.smooth.continuous.enorm).measurable
  have hmeas1 : AEStronglyMeasurable (fun z => ψ (projDummy d z))
      (volume.restrict (box (d + 3) M)) :=
    (ψ.smooth.continuous.comp (projDummy d).continuous).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun x => ψ x) (volume.restrict (euclideanCell d)) :=
    ψ.smooth.continuous.aestronglyMeasurable
  have hquot : eLpNorm ψ.toTorus p (torusMeasure d) =
      eLpNorm (fun x => ψ x) p (volume.restrict (euclideanCell d)) := by
    have h := (quotient_eLpNorm d ψ.toTorus p).symm
    simpa only [Function.comp_def, SmoothPeriodic.toTorus_lift] using h
  rw [hquot, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hmeas1,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hmeas2]
  have hper : ∀ (k : Fin (d + 3) → ℤ) z,
      ‖ψ (projDummy d (z + WithLp.toLp 2 (fun j => (k j : ℝ))))‖ₑ ^ p.toReal =
        ‖ψ (projDummy d z)‖ₑ ^ p.toReal := fun k z => by
    rw [projDummy_periodic d ψ.periodic k z]
  rw [lintegral_box_periodic hper, lintegral_euclideanCell_projDummy d hmeas_g,
    ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one ENNReal.toReal_nonneg)]

end CellCounting

/-! ### Result 1: Smooth periodic Calderón–Zygmund Hessian estimate -/

section SmoothEstimate

private lemma periodic_global_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ M := by
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell hf_cont
  refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
  let k : Fin d → ℤ := fun i => ⌈x i⌉ - 1
  let y : EuclideanSpace ℝ (Fin d) := x - WithLp.toLp 2 (fun i => (k i : ℝ))
  have hy : y ∈ euclideanCell d := fun i => by
    change x i - (k i : ℝ) ∈ Ioc 0 1
    have h1 : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil _
    have h2 : ((⌈x i⌉ : ℝ) - 1) < x i := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
    have hc : (k i : ℝ) = (⌈x i⌉ : ℝ) - 1 := by simp [k]
    rw [hc]; constructor <;> linarith
  have heq : f x = f y := by
    have hxy : x = y + WithLp.toLp 2 (fun i => (k i : ℝ)) := (sub_add_cancel _ _).symm
    rw [hxy]; exact hf_per k y
  rw [heq, ← Real.norm_eq_abs]
  exact (hC y hy).trans (le_max_left C 0)

private lemma laplacian_comp_projDummy {d : ℕ} (φ : SmoothPeriodic d)
    (z : EuclideanSpace ℝ (Fin (d + 3))) :
    Δ (fun w => φ (projDummy d w)) z = TorusW2p.smoothLaplacian φ (projDummy d z) := by
  let m := d + 3
  let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun w => φ (projDummy d w)
  have hΦ_cd : ContDiff ℝ ∞ Φ := φ.smooth.comp (projDummy d).contDiff
  have hlap := laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
    ((contDiff_fderiv_infty hΦ_cd).differentiable (by simp) z)
  have hfd1 : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin m)),
      fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin m) ℝ i) =
        fderiv ℝ φ (projDummy d y) (projDummy d (EuclideanSpace.basisFun (Fin m) ℝ i)) := by
    intro i y
    have h := (φ.smooth.differentiable (by simp) (projDummy d y)).hasFDerivAt.comp y
      (projDummy d).hasFDerivAt
    change fderiv ℝ (φ.toFun ∘ projDummy d) y (EuclideanSpace.basisFun (Fin m) ℝ i) = _
    rw [h.fderiv]; rfl
  have hbasis_left : ∀ i : Fin d,
      projDummy d (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i)) =
        EuclideanSpace.single i 1 := fun i => by
    rw [EuclideanSpace.basisFun_apply]; exact projDummy_single_castAdd d i
  have hbasis_right : ∀ r : Fin 3,
      projDummy d (EuclideanSpace.basisFun (Fin m) ℝ (Fin.natAdd d r)) = 0 := fun r => by
    rw [EuclideanSpace.basisFun_apply]; exact projDummy_single_natAdd d r
  have hterm_left : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i))) z
          (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i)) =
        partialDeriv i (TorusW2p.smoothPartialDeriv i φ) (projDummy d z) := fun i => by
    have hfun : (fun y => fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i))) =
        fun y => TorusW2p.smoothPartialDeriv i φ (projDummy d y) := by
      ext y; rw [hfd1 (Fin.castAdd 3 i) y, hbasis_left i]; rfl
    rw [hfun]
    have hcd := (TorusW2p.smoothPartialDeriv i φ).smooth.differentiable (by simp) (projDummy d z)
    have h := hcd.hasFDerivAt.comp z (projDummy d).hasFDerivAt
    change fderiv ℝ ((TorusW2p.smoothPartialDeriv i φ).toFun ∘ projDummy d) z
      (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i)) = _
    rw [h.fderiv]; change fderiv ℝ (TorusW2p.smoothPartialDeriv i φ) (projDummy d z)
      (projDummy d (EuclideanSpace.basisFun (Fin m) ℝ (Fin.castAdd 3 i))) = _
    rw [hbasis_left i]; rfl
  have hterm_right : ∀ r : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin m) ℝ (Fin.natAdd d r))) z
          (EuclideanSpace.basisFun (Fin m) ℝ (Fin.natAdd d r)) = 0 := fun r => by
    have hfun : (fun y => fderiv ℝ Φ y (EuclideanSpace.basisFun (Fin m) ℝ (Fin.natAdd d r))) =
        fun _ => (0 : ℝ) := by
      ext y; rw [hfd1 (Fin.natAdd d r) y, hbasis_right r, map_zero]
    rw [hfun]; simp
  rw [hlap, Fin.sum_univ_add]
  simp_rw [hterm_left, hterm_right, Finset.sum_const_zero, add_zero]
  rfl

/-- **Result 1: Global Calderón–Zygmund Hessian estimate for smooth periodic functions**
(Gilbarg–Trudinger, Theorem 9.9, p. 230). For every dimension `d : ℕ` (`d = 0` included) and
exponent `1 < p < ∞`, there exists `C : ℝ≥0` depending only on `d` and `p` such that
`‖∂ᵢ∂ⱼφ‖_{L^p(𝕋ᵈ)} ≤ C ‖Δφ‖_{L^p(𝕋ᵈ)}` for all `φ : SmoothPeriodic d` and `i, j : Fin d`. -/
theorem torus_calderon_zygmund_hessian_smoothPeriodic {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (φ : SmoothPeriodic d) (i j : Fin d),
      eLpNorm (TorusW2p.smoothSecondDerivToTorus i j φ) p (torusMeasure d) ≤
        C * eLpNorm (TorusW2p.smoothLaplacianToTorus φ) p (torusMeasure d) := by
  let m := d + 3
  have hm : 3 ≤ m := Nat.le_add_left 3 d
  obtain ⟨C_CZ, hC_CZ⟩ := calderon_zygmund_hessian_schwartz_real hm hp hp_top
  obtain ⟨B₁, B₂, hB₁, hB₂, hgrad_N, hlap_N⟩ := scaledCutoff_deriv_bounds m
  let q : ℝ := (m : ℝ) / p.toReal
  let C : ℝ≥0 := C_CZ * (2 : ℝ≥0) ^ q
  refine ⟨C, fun φ i j => ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg m) hp_pos.le
  let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z => φ (projDummy d z)
  have hΦ_cd : ContDiff ℝ ∞ Φ := φ.smooth.comp (projDummy d).contDiff
  obtain ⟨M₀, hM₀, hΦ_bd⟩ := periodic_global_bounds φ.smooth.continuous φ.periodic
  obtain ⟨M₁', hM₁'⟩ := continuous_boundedOn_cell (φ.smooth.continuous_fderiv (by simp)).norm
  let M₁ : ℝ := max M₁' 0
  have hM₁ : 0 ≤ M₁ := le_max_right M₁' 0
  have hgradΦ_bd : ∀ z : EuclideanSpace ℝ (Fin m), ‖∇ Φ z‖ ≤ M₁ := fun z => by
    let x := projDummy d z
    let k : Fin d → ℤ := fun a => ⌈x a⌉ - 1
    let y : EuclideanSpace ℝ (Fin d) := x - WithLp.toLp 2 (fun a => (k a : ℝ))
    have hy : y ∈ euclideanCell d := fun a => by
      change x a - (k a : ℝ) ∈ Ioc 0 1
      have h1 : x a ≤ (⌈x a⌉ : ℝ) := Int.le_ceil _
      have h2 : ((⌈x a⌉ : ℝ) - 1) < x a := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
      have hc : (k a : ℝ) = (⌈x a⌉ : ℝ) - 1 := by simp [k]
      rw [hc]; constructor <;> linarith
    have hfd_per : fderiv ℝ φ x = fderiv ℝ φ y := by
      have hshift : (fun w => φ (w + WithLp.toLp 2 (fun a => (k a : ℝ)))) = φ :=
        funext fun w => φ.periodic k w
      have hxy : y + WithLp.toLp 2 (fun a => (k a : ℝ)) = x := sub_add_cancel _ _
      have hd := (φ.smooth.differentiable (by simp)
        (y + WithLp.toLp 2 (fun a => (k a : ℝ)))).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (WithLp.toLp 2 (fun a => (k a : ℝ))))
      rw [ContinuousLinearMap.comp_id, hxy] at hd
      have h1 : fderiv ℝ (fun w => φ (w + WithLp.toLp 2 (fun a => (k a : ℝ)))) y =
          fderiv ℝ φ x := hd.fderiv
      rw [← h1, hshift]
    have hfd_Φ : fderiv ℝ Φ z = (fderiv ℝ φ x).comp (projDummy d) :=
      ((φ.smooth.differentiable (by simp) x).hasFDerivAt.comp z (projDummy d).hasFDerivAt).fderiv
    have hnorm : ‖∇ Φ z‖ = ‖fderiv ℝ Φ z‖ := by simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [hnorm, hfd_Φ]
    refine ((fderiv ℝ φ x).opNorm_comp_le (projDummy d)).trans ?_
    rw [hfd_per]
    have hM₁y : ‖fderiv ℝ φ y‖ ≤ M₁' := by simpa only [norm_norm] using hM₁' y hy
    exact (mul_le_mul hM₁y (projDummy_norm_le_one d) (norm_nonneg _)
      (le_trans (norm_nonneg _) hM₁y)).trans ((mul_one _).le.trans (le_max_left M₁' 0))
  let A_enn := eLpNorm (TorusW2p.smoothSecondDerivToTorus i j φ) p (torusMeasure d)
  let B_enn := eLpNorm (TorusW2p.smoothLaplacianToTorus φ) p (torusMeasure d)
  have hB_lt : B_enn ≠ ⊤ :=
    ((TorusW2p.smoothLaplacian φ).toTorus_memLp_top.mono_exponent le_top).eLpNorm_lt_top.ne
  have hA_lt : A_enn ≠ ⊤ :=
    (((TorusW2p.smoothPartialDeriv j φ).derivToTorus_memLp_top i).mono_exponent
      le_top).eLpNorm_lt_top.ne
  let ψ2 : SmoothPeriodic d :=
    TorusW2p.smoothPartialDeriv i (TorusW2p.smoothPartialDeriv j φ)
  have hψ2_eq : ψ2.toTorus = TorusW2p.smoothSecondDerivToTorus i j φ := rfl
  have h_step : ∀ (N : ℕ), 1 ≤ N →
      A_enn.toReal ≤ (C_CZ : ℝ) * (2 : ℝ) ^ q *
        (B_enn.toReal + (2 * B₁ * M₁) / N + (B₂ * M₀) / (N : ℝ) ^ 2) := by
    intro N hN
    let ζN := scaledCutoff m N
    let ufn : EuclideanSpace ℝ (Fin m) → ℝ := fun z => ζN z * Φ z
    have hu_cd : ContDiff ℝ ∞ ufn := (scaledCutoff_contDiff m N).mul hΦ_cd
    have hu_supp : HasCompactSupport ufn := (scaledCutoff_hasCompactSupport hN).mul_right
    let u : 𝓢(EuclideanSpace ℝ (Fin m), ℝ) := hu_supp.toSchwartzMap hu_cd
    have hcz := hC_CZ u
    let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (Fin.castAdd 3 i) 1
    let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (Fin.castAdd 3 j) 1
    have hei1 : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    have hej1 : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hhess_bound : ∀ z ∈ openBox m (N : ℝ),
        ‖ψ2 (projDummy d z)‖ ≤ ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin m) → ℝ) z‖ := by
      intro z hz
      have hopen : ∀ w ∈ openBox m (N : ℝ), w ∈ closedBox m (N : ℝ) := fun w hw k =>
        ⟨(hw k).1.le, (hw k).2.le⟩
      have hev : ufn =ᶠ[𝓝 z] Φ := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨openBox m (N : ℝ), (isOpen_openBox m (N : ℝ)).mem_nhds hz,
          fun w hw => show ζN w * Φ w = Φ w by
            dsimp only [ζN]; rw [scaledCutoff_eq_one hN (hopen w hw), one_mul]⟩
      have hiter_eq : iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin m) → ℝ) z =
          iteratedFDeriv ℝ 2 Φ z := by
        change iteratedFDeriv ℝ 2 ufn z = _
        exact (Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds
      have hΦ_entry : iteratedFDeriv ℝ 2 Φ z ![ei, ej] = ψ2 (projDummy d z) := by
        rw [iteratedFDeriv_two_apply]
        have hfd_ej : (fun y => fderiv ℝ Φ y ej) =
            fun y => TorusW2p.smoothPartialDeriv j φ (projDummy d y) := by
          ext y
          have h := (φ.smooth.differentiable (by simp) (projDummy d y)).hasFDerivAt.comp y
            (projDummy d).hasFDerivAt
          change fderiv ℝ (φ.toFun ∘ projDummy d) y ej = _
          rw [h.fderiv]
          have hpe : projDummy d ej = EuclideanSpace.single j 1 := projDummy_single_castAdd d j
          simp only [ContinuousLinearMap.comp_apply, hpe]; rfl
        have h1 : fderiv ℝ (fderiv ℝ Φ) z ei ej =
            fderiv ℝ (fun y => fderiv ℝ Φ y ej) z ei := by
          have hd := (contDiff_fderiv_infty hΦ_cd).differentiable (by simp) z
          have hc := ((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp z hd.hasFDerivAt)
          exact (congrArg (fun L => L ei) hc.fderiv).symm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, hfd_ej]
        have hd2 := ((TorusW2p.smoothPartialDeriv j φ).smooth.differentiable (by simp)
          (projDummy d z)).hasFDerivAt.comp z (projDummy d).hasFDerivAt
        change fderiv ℝ ((TorusW2p.smoothPartialDeriv j φ).toFun ∘ projDummy d) z ei = _
        rw [hd2.fderiv]
        have hpei : projDummy d ei = EuclideanSpace.single i 1 := projDummy_single_castAdd d i
        simp only [ContinuousLinearMap.comp_apply, hpei]; rfl
      rw [hiter_eq, ← hΦ_entry]
      refine ((iteratedFDeriv ℝ 2 Φ z).le_opNorm ![ei, ej]).trans_eq ?_
      simp [Fin.prod_univ_two, hei1, hej1]
    have hlhs_le : (((2 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) * A_enn ≤
        eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume := by
      have h1 := eLpNorm_box_comp_projDummy (d := d) (M := N) hp hp_top ψ2
      rw [hψ2_eq] at h1
      rw [← h1, ← restrict_openBox_eq_box]
      refine (eLpNorm_mono_ae ((ψ2.smooth.continuous.comp
        (projDummy d).continuous).aestronglyMeasurable) ?_).trans (eLpNorm_restrict_le _ _ _ _)
      filter_upwards [ae_restrict_mem (measurableSet_openBox m (N : ℝ))] with z hz
      exact hhess_bound z hz
    let err : EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
      2 * ⟪∇ ζN z, ∇ Φ z⟫_ℝ + Δ ζN z * Φ z
    have hlap_zero : ∀ z ∉ closedBox m (2 * N : ℝ),
        Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z = 0 := fun z hz => by
      have hev : (fun y => (u : EuclideanSpace ℝ (Fin m) → ℝ) y) =ᶠ[𝓝 z] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(closedBox m (2 * N : ℝ))ᶜ, (isClosed_closedBox m (2 * N : ℝ)).isOpen_compl.mem_nhds
            hz, fun w hw => show (u : EuclideanSpace ℝ (Fin m) → ℝ) w = 0 by
              change ζN w * Φ w = 0; dsimp only [ζN]
              rw [scaledCutoff_eq_zero hN hw, zero_mul]⟩
      have hev2 : ∀ᶠ y in 𝓝 z, (u : EuclideanSpace ℝ (Fin m) → ℝ) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_closedBox m (2 * N : ℝ)).isOpen_compl.mem_nhds hz] with y hy
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(closedBox m (2 * N : ℝ))ᶜ, (isClosed_closedBox m (2 * N : ℝ)).isOpen_compl.mem_nhds
            hy, fun w hw => show (u : EuclideanSpace ℝ (Fin m) → ℝ) w = 0 by
              change ζN w * Φ w = 0; dsimp only [ζN]
              rw [scaledCutoff_eq_zero hN hw, zero_mul]⟩
      have hev_fd : fderiv ℝ (u : EuclideanSpace ℝ (Fin m) → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev2] with y hy; rw [hy.fderiv_eq]; simp
      have hu_cd' : ContDiff ℝ ∞ (u : EuclideanSpace ℝ (Fin m) → ℝ) := u.smooth'
      rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
        ((contDiff_fderiv_infty hu_cd').differentiable (by simp) z)]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hcomp : (fun y => fderiv ℝ (u : EuclideanSpace ℝ (Fin m) → ℝ) y
          (EuclideanSpace.basisFun (Fin m) ℝ k)) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev_fd] with y hy; simp [hy]
      rw [hcomp.fderiv_eq]; simp
    let Δu : 𝓢(EuclideanSpace ℝ (Fin m), ℝ) := Δ u
    have hrhs_ind : (⇑Δu) = (closedBox m (2 * N : ℝ)).indicator (⇑Δu) := by
      ext z
      by_cases hz : z ∈ closedBox m (2 * N : ℝ)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz,
          show Δu z = Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z from SchwartzMap.laplacian_apply u z,
          hlap_zero z hz]
    have hlap_eq_sum : ∀ z : EuclideanSpace ℝ (Fin m),
        Δu z = ζN z * TorusW2p.smoothLaplacian φ (projDummy d z) + err z := fun z => by
      rw [show Δu z = Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z from SchwartzMap.laplacian_apply u z]
      change Δ ufn z = _
      rw [laplacian_fun_mul (contDiffAt_two_of_infty (scaledCutoff_contDiff m N) z)
        (contDiffAt_two_of_infty hΦ_cd z), laplacian_comp_projDummy φ z]
      dsimp only [err]; ring
    have herr_bd : ∀ z : EuclideanSpace ℝ (Fin m),
        |err z| ≤ (2 * B₁ * M₁) / N + (B₂ * M₀) / (N : ℝ) ^ 2 := fun z => by
      have h1 : |2 * ⟪∇ ζN z, ∇ Φ z⟫_ℝ| ≤ 2 * (B₁ / N) * M₁ := by
        rw [abs_mul, abs_of_pos two_pos, ← Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hgrad_N N hN z) (hgradΦ_bd z)
          (norm_nonneg _) (by positivity)) zero_le_two |>.trans_eq (by ring)
      have h2 : |Δ ζN z * Φ z| ≤ (B₂ / N ^ 2) * M₀ := by
        rw [abs_mul]
        exact mul_le_mul (hlap_N N hN z) (hΦ_bd (projDummy d z)) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    let errC : ℝ := (2 * B₁ * M₁) / N + (B₂ * M₀) / (N : ℝ) ^ 2
    have herrC : 0 ≤ errC := by positivity
    have h4m : (volume : Measure (EuclideanSpace ℝ (Fin m))) (box m (2 * N)) =
        ((4 * N : ℕ) : ℝ≥0∞) ^ m := by
      rw [volume_box]; congr 1
      have h22 : (2 : ℝ) * ((2 * N : ℕ) : ℝ) = ((4 * N : ℕ) : ℝ) := by push_cast; ring
      rw [h22, ENNReal.ofReal_natCast]
    have hrhs_le : eLpNorm (⇑Δu) p volume ≤
        (((4 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) * (B_enn + ENNReal.ofReal errC) := by
      rw [hrhs_ind, eLpNorm_indicator_eq_eLpNorm_restrict
          (measurableSet_closedBox m _).nullMeasurableSet,
        show (2 * N : ℝ) = ((2 * N : ℕ) : ℝ) from by push_cast; rfl,
        restrict_closedBox_eq_box m (2 * N)]
      have hsum : (⇑Δu) = (fun z : EuclideanSpace ℝ (Fin m) =>
          ζN z * TorusW2p.smoothLaplacian φ (projDummy d z)) + err := funext hlap_eq_sum
      rw [hsum]
      refine (eLpNorm_add_le hp.le).trans ?_
      have hterm1 : eLpNorm (fun z => ζN z * TorusW2p.smoothLaplacian φ (projDummy d z)) p
          (volume.restrict (box m (2 * N))) ≤
          (((4 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) * B_enn := by
        have hB_eq : B_enn =
            eLpNorm (TorusW2p.smoothLaplacian φ).toTorus p (torusMeasure d) := rfl
        dsimp only [m]
        rw [hB_eq, show (4 * N : ℕ) = 2 * (2 * N) from by ring,
          ← eLpNorm_box_comp_projDummy (d := d) (M := 2 * N) hp hp_top
            (TorusW2p.smoothLaplacian φ)]
        refine eLpNorm_mono ?_ fun z => ?_
        · exact (((scaledCutoff_contDiff m N).continuous).mul
            ((TorusW2p.smoothLaplacian φ).smooth.continuous.comp
              (projDummy d).continuous)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          have hb := scaledCutoff_bounds m N z
          exact (mul_le_mul_of_nonneg_right (abs_of_nonneg hb.1 ▸ hb.2) (abs_nonneg _)).trans_eq
            (one_mul _)
      have hterm2 : eLpNorm err p (volume.restrict (box m (2 * N))) ≤
          (((4 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) * ENNReal.ofReal errC := by
        have herr_m : AEStronglyMeasurable err (volume.restrict (box m (2 * N))) := by
          have h1 : Continuous (fun z => 2 * ⟪∇ ζN z, ∇ Φ z⟫_ℝ) :=
            continuous_const.mul (Continuous.inner
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                ((scaledCutoff_contDiff m N).continuous_fderiv (by simp)))
              ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                (hΦ_cd.continuous_fderiv (by simp))))
          have h2 : Continuous (fun z => Δ ζN z * Φ z) := by
            have hlap_cont : Continuous (fun z => Δ ζN z) := by
              have hfun : (fun z => Δ ζN z) = fun z => ∑ k : Fin m, fderiv ℝ
                  (fun y => fderiv ℝ ζN y (EuclideanSpace.basisFun (Fin m) ℝ k)) z
                    (EuclideanSpace.basisFun (Fin m) ℝ k) := funext fun z =>
                laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
                  ((contDiff_fderiv_infty (scaledCutoff_contDiff m N)).differentiable (by simp) z)
              rw [hfun]; refine continuous_finsetSum Finset.univ fun k _ => ?_
              have hcd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) =>
                  fderiv ℝ ζN y (EuclideanSpace.basisFun (Fin m) ℝ k)) :=
                (contDiff_fderiv_infty (scaledCutoff_contDiff m N)).clm_apply contDiff_const
              exact (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
            exact hlap_cont.mul hΦ_cd.continuous
          exact (h1.add h2).aestronglyMeasurable
        refine (eLpNorm_mono_real (g := fun _ => errC) herr_m fun z =>
          (Real.norm_eq_abs (err z)).trans_le (herr_bd z)).trans ?_
        rw [eLpNorm_const' (c := errC) hp0 hp_top, Measure.restrict_apply_univ, h4m,
          Real.enorm_eq_ofReal_abs, abs_of_nonneg herrC, mul_comm]
      exact (add_le_add hterm1 hterm2).trans_eq (mul_add _ _ _).symm
    have hcomb := hlhs_le.trans (hcz.trans (mul_le_mul_of_nonneg_left hrhs_le zero_le))
    have hrhs_fin : (C_CZ : ℝ≥0∞) * ((((4 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) *
        (B_enn + ENNReal.ofReal errC)) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ?_ ?_)
      · exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg)
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      · exact ENNReal.add_ne_top.mpr ⟨hB_lt, ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hrhs_fin hcomb
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have h2N_pow_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ q := Real.rpow_pos_of_pos (by positivity) _
    have hlhs_r : ((((2 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) * A_enn).toReal =
        (2 * (N : ℝ)) ^ q * A_enn.toReal := by
      rw [ENNReal.toReal_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_natCast]
      congr 1
      have hm_div : (m : ℝ) * (1 / p.toReal) = q := by simp [q, div_eq_mul_inv]
      rw [hm_div]; push_cast; rfl
    have hrhs_r : ((C_CZ : ℝ≥0∞) * ((((4 * N : ℕ) : ℝ≥0∞) ^ m) ^ (1 / p.toReal) *
        (B_enn + ENNReal.ofReal errC))).toReal =
        (C_CZ : ℝ) * ((2 : ℝ) ^ q * (2 * (N : ℝ)) ^ q * (B_enn.toReal + errC)) := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
        ENNReal.toReal_add hB_lt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herrC]
      have hm_div : (m : ℝ) * (1 / p.toReal) = q := by simp [q, div_eq_mul_inv]
      rw [hm_div, show ((4 * N : ℕ) : ℝ) = 2 * (2 * (N : ℝ)) from by push_cast; ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    rw [hlhs_r, hrhs_r] at hreal
    have hdiv : A_enn.toReal ≤ (C_CZ : ℝ) * (2 : ℝ) ^ q * (B_enn.toReal + errC) := by
      nlinarith
    exact hdiv.trans_eq (by dsimp only [errC]; ring)
  have htend : Tendsto (fun N : ℕ => (C_CZ : ℝ) * (2 : ℝ) ^ q *
      (B_enn.toReal + (2 * B₁ * M₁) / N + (B₂ * M₀) / (N : ℝ) ^ 2))
      atTop (𝓝 ((C_CZ : ℝ) * (2 : ℝ) ^ q * (B_enn.toReal + 0 + 0))) := by
    refine tendsto_const_nhds.mul ((tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_)
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (B₂ * M₀)
    have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hfun : (fun N : ℕ => (B₂ * M₀) / (N : ℝ) ^ 2) =
        fun N : ℕ => (B₂ * M₀) / (N : ℝ) * (1 / (N : ℝ)) :=
      funext fun N => by rw [sq, div_mul_div_comm, mul_one]
    rw [hfun]; simpa only [mul_zero] using h1.mul h2
  have hreal_lim : A_enn.toReal ≤ (C_CZ : ℝ) * (2 : ℝ) ^ q * B_enn.toReal := by
    have hev : ∀ᶠ N : ℕ in atTop, A_enn.toReal ≤ (C_CZ : ℝ) * (2 : ℝ) ^ q *
        (B_enn.toReal + (2 * B₁ * M₁) / N + (B₂ * M₀) / (N : ℝ) ^ 2) :=
      eventually_atTop.mpr ⟨1, h_step⟩
    simpa only [add_zero] using ge_of_tendsto htend hev
  change A_enn ≤ (C : ℝ≥0∞) * B_enn
  rw [← ENNReal.ofReal_toReal hA_lt, ← ENNReal.ofReal_toReal hB_lt]
  have hC_eq : ((C : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((C_CZ : ℝ) * (2 : ℝ) ^ q) := by
    change ((C_CZ * (2 : ℝ≥0) ^ q : ℝ≥0) : ℝ≥0∞) = _
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg (2 : ℝ≥0) hq0, ENNReal.coe_ofNat,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0, ENNReal.ofReal_ofNat]
  rw [hC_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_lim

end SmoothEstimate

/-! ### Result 2: `W^{2,p}` Calderón–Zygmund Hessian estimate -/

section W2pEstimate

/-- **Result 2 (coordinatewise): Global Calderón–Zygmund Hessian estimate on `W^{2,p}(𝕋ᵈ)`**
(Gilbarg–Trudinger, Theorem 9.9, p. 230). For every `d : ℕ` (`d = 0` included) and `1 < p < ∞`,
there exists `C ≥ 0` depending only on `d` and `p` such that
`‖TorusW2p.hessian i j u‖ ≤ C * ‖TorusW2p.laplacian u‖` for every `u : TorusW2p.W2p d p`
and `i, j : Fin d`. -/
theorem torus_calderon_zygmund_hessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : TorusW2p.W2p d p) (i j : Fin d),
      ‖TorusW2p.hessian i j u‖ ≤ C * ‖TorusW2p.laplacian u‖ := by
  obtain ⟨C, hC⟩ := torus_calderon_zygmund_hessian_smoothPeriodic (d := d) hp hp_top
  refine ⟨C, C.coe_nonneg, fun u i j => ?_⟩
  have hsmooth : ∀ (φ : SmoothPeriodic d),
      ‖TorusW2p.hessian i j (TorusW2p.ofSmooth p φ)‖ ≤
        (C : ℝ) * ‖TorusW2p.laplacian (TorusW2p.ofSmooth p φ)‖ := fun φ => by
    rw [Lp.norm_def, Lp.norm_def]
    have h1 : eLpNorm (TorusW2p.hessian i j (TorusW2p.ofSmooth p φ)) p (torusMeasure d) =
        eLpNorm (TorusW2p.smoothSecondDerivToTorus i j φ) p (torusMeasure d) :=
      eLpNorm_congr_ae (TorusW2p.hessian_ofSmooth p φ i j)
    have h2 : eLpNorm (TorusW2p.laplacian (TorusW2p.ofSmooth p φ)) p (torusMeasure d) =
        eLpNorm (TorusW2p.smoothLaplacianToTorus φ) p (torusMeasure d) :=
      eLpNorm_congr_ae (TorusW2p.laplacian_ofSmooth p φ)
    rw [h1, h2]
    have hfin : (C : ℝ≥0∞) * eLpNorm (TorusW2p.smoothLaplacianToTorus φ) p (torusMeasure d) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((TorusW2p.smoothLaplacian φ).toTorus_memLp_top.mono_exponent le_top).eLpNorm_lt_top.ne
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono hfin (hC φ i j)
  have htend := TorusMollifier.tendsto_mollify_W2p (d := d) (p := p) hp_top u
  have hlim1 := ((TorusW2p.hessian i j).continuous.norm.continuousAt.tendsto).comp htend
  have hlim2 :=
    ((continuous_const_mul (C : ℝ)).comp
      TorusW2p.laplacian.continuous.norm).continuousAt.tendsto.comp htend
  exact le_of_tendsto_of_tendsto' hlim1 hlim2 fun ε => hsmooth _

/-- **Result 2 (full Hessian norm): Global Calderón–Zygmund Hessian estimate on `W^{2,p}(𝕋ᵈ)`**
in the supremum-over-entries norm `‖fun j i => TorusW2p.hessian i j u‖` matching `TorusW2p.norm_eq`.
-/
theorem torus_calderon_zygmund_hessian_norm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : TorusW2p.W2p d p,
      ‖fun j i => TorusW2p.hessian i j u‖ ≤ C * ‖TorusW2p.laplacian u‖ := by
  obtain ⟨C, hC0, hC⟩ := torus_calderon_zygmund_hessian (d := d) hp hp_top
  refine ⟨C, hC0, fun u => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
  intro j
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
  intro i
  exact hC u i j

end W2pEstimate

/-! ### Result 3: `W^{2,p}` gradient interpolation inequality -/

section Interpolation

private lemma exists_common_subseq_rellich {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∀ (k : ℕ) (w : Fin k → ℕ → Torus.W1p d p),
      (∀ j, Bornology.IsBounded (Set.range (w j))) →
      ∃ (φ : ℕ → ℕ) (g : Fin k → Lp ℝ p (torusMeasure d)),
        StrictMono φ ∧ ∀ j, Tendsto (fun n => Torus.value (w j (φ n))) atTop (𝓝 (g j))
  | 0, _, _ => ⟨id, finZeroElim, strictMono_id, fun j => Fin.elim0 j⟩
  | k + 1, w, hbd => by
      obtain ⟨φ₁, g₁, hφ₁, hlim₁⟩ := exists_common_subseq_rellich hp_top k
        (fun j => w j.castSucc) (fun j => hbd j.castSucc)
      have hbd_last : Bornology.IsBounded (Set.range fun n => w (Fin.last k) (φ₁ n)) :=
        (hbd (Fin.last k)).subset (Set.range_comp_subset_range φ₁ (w (Fin.last k)))
      obtain ⟨g_last, ψ, hψ, hlim_last⟩ := torus_rellich_subsequence hp_top hbd_last
      refine ⟨φ₁ ∘ ψ, Fin.snoc g₁ g_last, hφ₁.comp hψ, ?_⟩
      refine Fin.lastCases ?_ ?_
      · simpa only [Fin.snoc_last, Function.comp_apply] using hlim_last
      · intro j
        rw [Fin.snoc_castSucc]
        exact (hlim₁ j).comp hψ.tendsto_atTop

private lemma ehrling_grad_contradiction {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {M : ℝ} (u : ℕ → TorusW2p.W2p d p)
    (hu_grad : ∀ n, ‖fun i => TorusW2p.gradient i (u n)‖ = 1)
    (hu_hess : ∀ n, ‖fun j k => TorusW2p.hessian k j (u n)‖ ≤ M)
    (hu_val : Tendsto (fun n => TorusW2p.value (u n)) atTop (𝓝 0)) : False := by
  have hbd_gradW1p :
      ∀ j : Fin d, Bornology.IsBounded (Set.range fun n => TorusW2p.gradW1p j (u n)) :=
    fun j => isBounded_iff_forall_norm_le.mpr ⟨max 1 M, by
      rintro _ ⟨n, rfl⟩
      rw [Torus.norm_eq, TorusW2p.gradW1p_value]
      refine max_le ?_ ?_
      · exact ((norm_le_pi_norm (fun i => TorusW2p.gradient i (u n)) j).trans
          (hu_grad n).le).trans (le_max_left _ _)
      · refine (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left 1 M))).mpr fun k => ?_
        have h1 : ‖Torus.gradient k (TorusW2p.gradW1p j (u n))‖ =
            ‖TorusW2p.hessian k j (u n)‖ := rfl
        have hk := norm_le_pi_norm (fun a => TorusW2p.hessian a j (u n)) k
        have hj := norm_le_pi_norm (fun b a => TorusW2p.hessian a b (u n)) j
        exact (h1 ▸ hk.trans (hj.trans (hu_hess n))).trans (le_max_right _ _)⟩
  obtain ⟨φ, g, hφ, hlim⟩ := exists_common_subseq_rellich hp_top d
    (fun j n => TorusW2p.gradW1p j (u n)) hbd_gradW1p
  have hlim_weak : ∀ (i : Fin d) (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F (Torus.gradient i (TorusW2p.toW1p (u (φ n))))) atTop (𝓝 (F (g i))) :=
    fun i F => by
      have heq : ∀ n, Torus.gradient i (TorusW2p.toW1p (u (φ n))) =
          Torus.value (TorusW2p.gradW1p i (u (φ n))) := fun n => by
        rw [TorusW2p.gradW1p_value]; rfl
      simp_rw [heq]
      exact (F.continuous.continuousAt.tendsto).comp (hlim i)
  obtain ⟨w, hw_val, hw_grad⟩ := torus_exists_of_strong_weak_limit
    (u := fun n => TorusW2p.toW1p (u (φ n))) (hu_val.comp hφ.tendsto_atTop) hlim_weak
  have hw0 : w = 0 := Torus.value_injective (hw_val.trans Torus.value.map_zero.symm)
  have hg0 : ∀ i : Fin d, g i = 0 := fun i => by rw [← hw_grad i, hw0, map_zero]
  have hlim_grad_zero : Tendsto (fun n => ‖fun i => TorusW2p.gradient i (u (φ n))‖) atTop
      (𝓝 0) := by
    have hnorm : Tendsto (fun n => ‖fun i => TorusW2p.gradient i (u (φ n))‖) atTop
        (𝓝 ‖fun _ : Fin d => (0 : Lp ℝ p (torusMeasure d))‖) :=
      (tendsto_pi_nhds.mpr fun i => by
        simpa only [hg0 i, TorusW2p.gradW1p_value] using hlim i).norm
    simpa only [← Pi.zero_def, norm_zero] using hnorm
  have hconst1 : (fun n => ‖fun i => TorusW2p.gradient i (u (φ n))‖) = fun _ => (1 : ℝ) :=
    funext fun n => hu_grad (φ n)
  rw [hconst1] at hlim_grad_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim_grad_zero)

private lemma norm_inv_scale_bounds {ε c G H V : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hlt : ε * H + c * V < G) :
    0 < G ∧ G⁻¹ * H ≤ ε⁻¹ ∧ G⁻¹ * V ≤ 1 / c := by
  have hG : 0 < G := lt_of_le_of_lt (add_nonneg (mul_nonneg hε.le hH) (mul_nonneg hc.le hV)) hlt
  have hGinv : 0 < G⁻¹ := inv_pos.mpr hG
  have h1 : ε * (G⁻¹ * H) + c * (G⁻¹ * V) ≤ 1 := by
    calc ε * (G⁻¹ * H) + c * (G⁻¹ * V)
        = G⁻¹ * (ε * H + c * V) := by ring
      _ ≤ G⁻¹ * G := mul_le_mul_of_nonneg_left hlt.le hGinv.le
      _ = 1 := inv_mul_cancel₀ hG.ne'
  have hH' : G⁻¹ * H ≤ ε⁻¹ := by
    have hεH : ε * (G⁻¹ * H) ≤ 1 := by
      have hnn : 0 ≤ c * (G⁻¹ * V) := mul_nonneg hc.le (mul_nonneg hGinv.le hV)
      linarith
    calc G⁻¹ * H = ε⁻¹ * (ε * (G⁻¹ * H)) := by rw [inv_mul_cancel_left₀ hε.ne']
      _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left hεH (inv_nonneg.mpr hε.le)
      _ = ε⁻¹ := mul_one _
  have hV' : G⁻¹ * V ≤ 1 / c := by
    have hcV : c * (G⁻¹ * V) ≤ 1 := by
      have hnn : 0 ≤ ε * (G⁻¹ * H) := mul_nonneg hε.le (mul_nonneg hGinv.le hH)
      linarith
    calc G⁻¹ * V = c⁻¹ * (c * (G⁻¹ * V)) := by rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hcV (inv_nonneg.mpr hc.le)
      _ = 1 / c := by rw [mul_one, one_div]
  exact ⟨hG, hH', hV'⟩

private lemma tendsto_one_div_succ :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)

private lemma exists_scaled_unit_w2p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (v : TorusW2p.W2p d p)
    (hv : ε * ‖fun j k => TorusW2p.hessian k j v‖ + c * ‖TorusW2p.value v‖ <
      ‖fun i => TorusW2p.gradient i v‖) :
    ∃ u : TorusW2p.W2p d p,
      ‖fun i => TorusW2p.gradient i u‖ = 1 ∧
      ‖fun j k => TorusW2p.hessian k j u‖ ≤ ε⁻¹ ∧
      ‖TorusW2p.value u‖ ≤ 1 / c := by
  have hscale := norm_inv_scale_bounds hε hc (norm_nonneg _) (norm_nonneg _) hv
  let u : TorusW2p.W2p d p := (‖fun i => TorusW2p.gradient i v‖)⁻¹ • v
  refine ⟨u, ?_, ?_, ?_⟩
  · have hsm : (fun i => TorusW2p.gradient i u) =
        (‖fun i => TorusW2p.gradient i v‖)⁻¹ • (fun i => TorusW2p.gradient i v) := by
      ext1 i; exact map_smul (TorusW2p.gradient i) _ _
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.1.le)]
    exact inv_mul_cancel₀ hscale.1.ne'
  · have hsm : (fun j k => TorusW2p.hessian k j u) =
        (‖fun i => TorusW2p.gradient i v‖)⁻¹ • (fun j k => TorusW2p.hessian k j v) := by
      ext1 j; ext1 k; exact map_smul (TorusW2p.hessian k j) _ _
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.1.le)]
    exact hscale.2.1
  · have hsm : TorusW2p.value u =
        (‖fun i => TorusW2p.gradient i v‖)⁻¹ • TorusW2p.value v :=
      map_smul TorusW2p.value _ _
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.1.le)]
    exact hscale.2.2

/-- **Result 3 (full gradient norm): `W^{2,p}(𝕋ᵈ)` gradient interpolation** (Gilbarg–Trudinger,
Theorem 7.28, p. 173). Generalized here to all `1 ≤ p < ∞` and all `d : ℕ` (`d = 0` included):
for every `ε > 0`, there exists `C ≥ 0` depending only on `d`, `p`, and `ε` such that
`‖fun i => TorusW2p.gradient i u‖ ≤ ε * ‖fun j k => TorusW2p.hessian k j u‖ +`
`C * ‖TorusW2p.value u‖` for every `u : TorusW2p.W2p d p`. -/
theorem torus_w2p_gradient_norm_interpolation {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : TorusW2p.W2p d p,
      ‖fun i => TorusW2p.gradient i u‖ ≤
        ε * ‖fun j k => TorusW2p.hessian k j u‖ + C * ‖TorusW2p.value u‖ := by
  by_contra hneg
  push Not at hneg
  have hex : ∀ n : ℕ, ∃ u : TorusW2p.W2p d p,
      ‖fun i => TorusW2p.gradient i u‖ = 1 ∧
      ‖fun j k => TorusW2p.hessian k j u‖ ≤ ε⁻¹ ∧
      ‖TorusW2p.value u‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
    obtain ⟨v, hv⟩ := hneg ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    exact exists_scaled_unit_w2p hε (Nat.cast_pos.mpr (Nat.succ_pos n)) v hv
  choose u hu_grad hu_hess hu_val using hex
  have hu_val_lim : Tendsto (fun n : ℕ => TorusW2p.value (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hu_val tendsto_one_div_succ
  exact ehrling_grad_contradiction hp_top u hu_grad hu_hess hu_val_lim

/-- **Result 3 (coordinatewise): `W^{2,p}(𝕋ᵈ)` gradient interpolation** (Gilbarg–Trudinger,
Theorem 7.28, p. 173). Holds for all `1 ≤ p < ∞` and all `d : ℕ` (`d = 0` included). -/
theorem torus_w2p_gradient_interpolation {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : TorusW2p.W2p d p) (i : Fin d),
      ‖TorusW2p.gradient i u‖ ≤
        ε * ‖fun j k => TorusW2p.hessian k j u‖ + C * ‖TorusW2p.value u‖ := by
  obtain ⟨C, hC0, hC⟩ := torus_w2p_gradient_norm_interpolation (d := d) (p := p) hp_top hε
  exact ⟨C, hC0, fun u i => (norm_le_pi_norm (fun k => TorusW2p.gradient k u) i).trans (hC u)⟩

end Interpolation

/-! ### Results 4 & 5: Global elliptic `W^{2,p}` estimates on the torus -/

section EllipticEstimate

private lemma abs_le_of_scalar_elliptic_eq {d : ℕ} {lam Mb Mc a c L f v : ℝ}
    {b : EuclideanSpace ℝ (Fin d)} {g : Fin d → ℝ}
    (hlam : 0 < lam) (hax : lam ≤ a) (hbx : ‖b‖ ≤ Mb) (hcx : |c| ≤ Mc)
    (hpx : a * L + (∑ i : Fin d, b i * g i) + c * v = f) :
    ‖L‖ ≤ lam⁻¹ * (‖f‖ + Mb * (∑ i : Fin d, ‖g i‖) + Mc * ‖v‖) := by
  have hax_pos : 0 < a := lt_of_lt_of_le hlam hax
  have heq : a * L = f - (∑ i : Fin d, b i * g i) - c * v := by linarith
  have hnorm : a * ‖L‖ ≤ ‖f‖ + Mb * (∑ i : Fin d, ‖g i‖) + Mc * ‖v‖ := by
    have h1 : ‖a * L‖ = a * ‖L‖ := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hax_pos]; rfl
    rw [← h1, heq]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le b i).trans hbx) (abs_nonneg _)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hcx (abs_nonneg _)
  calc ‖L‖ = a⁻¹ * (a * ‖L‖) := by rw [inv_mul_cancel_left₀ hax_pos.ne']
    _ ≤ lam⁻¹ * (‖f‖ + Mb * (∑ i : Fin d, ‖g i‖) + Mc * ‖v‖) :=
        mul_le_mul (inv_anti₀ hlam hax) hnorm (mul_nonneg hax_pos.le (norm_nonneg _))
          (inv_nonneg.mpr hlam.le)

private lemma torus_laplacian_norm_le_of_elliptic {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {lam Mb Mc : ℝ} (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    {a : UnitAddTorus (Fin d) → ℝ}
    {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : UnitAddTorus (Fin d) → ℝ}
    (ha : ∀ᵐ x ∂torusMeasure d, lam ≤ a x)
    (hb : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb)
    (hc : ∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc)
    (L : Lp ℝ p (torusMeasure d)) (g : Fin d → Lp ℝ p (torusMeasure d))
    (v f : Lp ℝ p (torusMeasure d))
    (hpde : ∀ᵐ x ∂torusMeasure d,
      a x * L x + (∑ i : Fin d, b x i * g i x) + c x * v x = f x) :
    ‖L‖ ≤ lam⁻¹ * (‖f‖ + (d : ℝ) * Mb * ‖g‖ + Mc * ‖v‖) := by
  let mu := torusMeasure d
  have hp1 : 1 ≤ p := Fact.out
  let fnF : UnitAddTorus (Fin d) → ℝ := fun x => ‖f x‖
  let fnG : UnitAddTorus (Fin d) → ℝ := ∑ i : Fin d, fun x => ‖g i x‖
  let fnV : UnitAddTorus (Fin d) → ℝ := fun x => ‖v x‖
  let fnSum : UnitAddTorus (Fin d) → ℝ := fnF + Mb • fnG + Mc • fnV
  have hlap_ae : ∀ᵐ x ∂mu, ‖L x‖ ≤ ((lam⁻¹ : ℝ) • fnSum) x := by
    filter_upwards [ha, hb, hc, hpde] with x hax hbx hcx hpx
    have hpt := abs_le_of_scalar_elliptic_eq hlam hax hbx hcx hpx
    simpa only [fnSum, fnF, fnG, fnV, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      smul_eq_mul] using hpt
  have hlap_enn : eLpNorm L p mu ≤ eLpNorm ((lam⁻¹ : ℝ) • fnSum) p mu :=
    eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hlap_ae
  have hgSum_enn : eLpNorm fnG p mu ≤ ∑ i : Fin d, eLpNorm (g i) p mu := by
    refine (eLpNorm_sum_le (f := fun i x => ‖g i x‖) hp1).trans (Finset.sum_le_sum fun i _ => ?_)
    exact eLpNorm_mono (Lp.aestronglyMeasurable _).norm fun x => by simp
  have hf_norm : eLpNorm fnF p mu ≤ eLpNorm f p mu :=
    eLpNorm_mono (Lp.aestronglyMeasurable _).norm fun x => by
      dsimp only [fnF]; simp only [Real.norm_eq_abs, abs_abs, le_rfl]
  have hv_norm : eLpNorm fnV p mu ≤ eLpNorm v p mu :=
    eLpNorm_mono (Lp.aestronglyMeasurable _).norm fun x => by
      dsimp only [fnV]; simp only [Real.norm_eq_abs, abs_abs, le_rfl]
  have hsmul_b : eLpNorm (Mb • fnG) p mu ≤ ENNReal.ofReal Mb * ∑ i : Fin d, eLpNorm (g i) p mu := by
    refine (eLpNorm_const_smul_le (c := Mb)).trans ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hMb]
    exact mul_le_mul_of_nonneg_left hgSum_enn zero_le
  have hsmul_c : eLpNorm (Mc • fnV) p mu ≤ ENNReal.ofReal Mc * eLpNorm v p mu := by
    refine (eLpNorm_const_smul_le (c := Mc)).trans ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hMc]
    exact mul_le_mul_of_nonneg_left hv_norm zero_le
  have hadd_fg : eLpNorm (fnF + Mb • fnG) p mu ≤
      eLpNorm f p mu + ENNReal.ofReal Mb * ∑ i : Fin d, eLpNorm (g i) p mu :=
    (eLpNorm_add_le (f := fnF) (g := Mb • fnG) hp1).trans (add_le_add hf_norm hsmul_b)
  have hadd_all : eLpNorm fnSum p mu ≤
      eLpNorm f p mu + ENNReal.ofReal Mb * ∑ i : Fin d, eLpNorm (g i) p mu +
        ENNReal.ofReal Mc * eLpNorm v p mu :=
    (eLpNorm_add_le (f := fnF + Mb • fnG) (g := Mc • fnV) hp1).trans
      (add_le_add hadd_fg hsmul_c)
  have hrhs_enn : eLpNorm ((lam⁻¹ : ℝ) • fnSum) p mu ≤ ENNReal.ofReal lam⁻¹ *
      (eLpNorm f p mu + ENNReal.ofReal Mb * (∑ i : Fin d, eLpNorm (g i) p mu) +
        ENNReal.ofReal Mc * eLpNorm v p mu) := by
    refine (eLpNorm_const_smul_le (c := lam⁻¹)).trans ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hlam.le)]
    exact mul_le_mul_of_nonneg_left hadd_all zero_le
  have hsum_top : (∑ i : Fin d, eLpNorm (g i) p mu) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i _ => (Lp.memLp _).eLpNorm_lt_top).ne
  have hterm_b : ENNReal.ofReal Mb * (∑ i : Fin d, eLpNorm (g i) p mu) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_top
  have hterm_c : ENNReal.ofReal Mc * eLpNorm v p mu ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_lt_top.ne
  have hadd1 : eLpNorm f p mu + ENNReal.ofReal Mb * (∑ i : Fin d, eLpNorm (g i) p mu) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(Lp.memLp f).eLpNorm_lt_top.ne, hterm_b⟩
  have hadd2 : eLpNorm f p mu + ENNReal.ofReal Mb * (∑ i : Fin d, eLpNorm (g i) p mu) +
      ENNReal.ofReal Mc * eLpNorm v p mu ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hadd1, hterm_c⟩
  have hfin : ENNReal.ofReal lam⁻¹ * (eLpNorm f p mu +
      ENNReal.ofReal Mb * (∑ i : Fin d, eLpNorm (g i) p mu) +
      ENNReal.ofReal Mc * eLpNorm v p mu) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hadd2
  have h1 := ENNReal.toReal_mono hfin (hlap_enn.trans hrhs_enn)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hlam.le),
    ENNReal.toReal_add hadd1 hterm_c, ENNReal.toReal_add (Lp.memLp f).eLpNorm_lt_top.ne hterm_b,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMb,
    ENNReal.toReal_sum fun i _ => (Lp.memLp _).eLpNorm_lt_top.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMc] at h1
  have hlap0 : ‖L‖ ≤ lam⁻¹ * (‖f‖ + Mb * (∑ i : Fin d, ‖g i‖) + Mc * ‖v‖) := by
    simpa only [Lp.norm_def] using h1
  have hG_sum : ∑ i : Fin d, ‖g i‖ ≤ (d : ℝ) * ‖g‖ := by
    calc ∑ i : Fin d, ‖g i‖
        ≤ ∑ _ : Fin d, ‖g‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm g i
      _ = (d : ℝ) * ‖g‖ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine hlap0.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl ?_) le_rfl) (inv_nonneg.mpr hlam.le))
  exact (mul_le_mul_of_nonneg_left hG_sum hMb).trans_eq
    (by rw [← mul_assoc, mul_comm Mb (d : ℝ)])

private def ellipticConst (d : ℕ) (lam Mb Mc C_CZ C_int : ℝ) : ℝ :=
  let K : ℝ := C_CZ * lam⁻¹ * (d : ℝ) * Mb
  let C_H : ℝ := 2 * (C_CZ * lam⁻¹ + C_CZ * lam⁻¹ * Mc + K * C_int)
  max (max 1 ((2 * (K + 1))⁻¹ * C_H + C_int)) C_H

private lemma ellipticConst_nonneg (d : ℕ) (lam Mb Mc C_CZ C_int : ℝ) :
    0 ≤ ellipticConst d lam Mb Mc C_CZ C_int :=
  le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma elliptic_norm_algebra {d : ℕ} {lam Mb Mc C_CZ C_int F L G H V : ℝ}
    (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) (hC_CZ : 0 ≤ C_CZ) (hC_int : 0 ≤ C_int)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hL : L ≤ lam⁻¹ * (F + (d : ℝ) * Mb * G + Mc * V))
    (hCZ : H ≤ C_CZ * L)
    (hInt : G ≤ (2 * (C_CZ * lam⁻¹ * (d : ℝ) * Mb + 1))⁻¹ * H + C_int * V) :
    max (max V G) H ≤ ellipticConst d lam Mb Mc C_CZ C_int * (F + V) := by
  dsimp only [ellipticConst]
  let K : ℝ := C_CZ * lam⁻¹ * (d : ℝ) * Mb
  let ε : ℝ := (2 * (K + 1))⁻¹
  let C_H : ℝ := 2 * (C_CZ * lam⁻¹ + C_CZ * lam⁻¹ * Mc + K * C_int)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_CZ (inv_nonneg.mpr hlam.le)) (Nat.cast_nonneg d)) hMb
  have hKp1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK0 zero_lt_one
  have hε0 : 0 ≤ ε := inv_nonneg.mpr (mul_nonneg zero_le_two hKp1.le)
  have hKε : K * ε ≤ 1 / 2 := by
    calc K * ε = K / (2 * (K + 1)) := by rw [div_eq_mul_inv]
      _ ≤ (K + 1) / (2 * (K + 1)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = 1 / 2 := by
        rw [div_eq_mul_inv, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hKp1.ne', one_mul, one_div]
  have h1 : H ≤ C_CZ * lam⁻¹ * F + K * G + C_CZ * lam⁻¹ * Mc * V := by
    calc H ≤ C_CZ * (lam⁻¹ * (F + (d : ℝ) * Mb * G + Mc * V)) :=
          hCZ.trans (mul_le_mul_of_nonneg_left hL hC_CZ)
      _ = C_CZ * lam⁻¹ * F + K * G + C_CZ * lam⁻¹ * Mc * V := by dsimp only [K]; ring
  have h2 : H ≤ (1 / 2) * H + C_CZ * lam⁻¹ * F + (K * C_int + C_CZ * lam⁻¹ * Mc) * V := by
    have hKG : K * G ≤ K * (ε * H + C_int * V) := mul_le_mul_of_nonneg_left hInt hK0
    have hKH : K * ε * H ≤ (1 / 2) * H := mul_le_mul_of_nonneg_right hKε hH
    linarith
  have hH_le : H ≤ C_H * (F + V) := by
    have hnonneg : 0 ≤ C_CZ * lam⁻¹ * Mc + K * C_int :=
      add_nonneg (mul_nonneg (mul_nonneg hC_CZ (inv_nonneg.mpr hlam.le)) hMc)
        (mul_nonneg hK0 hC_int)
    have hnonneg2 : 0 ≤ C_CZ * lam⁻¹ := mul_nonneg hC_CZ (inv_nonneg.mpr hlam.le)
    have hFV_step : C_CZ * lam⁻¹ * F + (K * C_int + C_CZ * lam⁻¹ * Mc) * V ≤
        (C_CZ * lam⁻¹ + C_CZ * lam⁻¹ * Mc + K * C_int) * (F + V) := by
      nlinarith
    dsimp only [C_H]; linarith
  have hG_le : G ≤ (ε * C_H + C_int) * (F + V) := by
    calc G ≤ ε * (C_H * (F + V)) + C_int * V :=
          hInt.trans (add_le_add (mul_le_mul_of_nonneg_left hH_le hε0) le_rfl)
      _ ≤ ε * C_H * (F + V) + C_int * (F + V) :=
          add_le_add (le_of_eq (mul_assoc _ _ _).symm)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hF) hC_int)
      _ = (ε * C_H + C_int) * (F + V) := by ring
  have hV_le : V ≤ 1 * (F + V) := by linarith
  have hFV : 0 ≤ F + V := add_nonneg hF hV
  refine max_le (max_le ?_ ?_) ?_
  · exact hV_le.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_left _ _)) hFV)
  · exact hG_le.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_left _ _)) hFV)
  · exact hH_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hFV)

private lemma torus_w2p_elliptic_estimate_of_consts (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam Mb Mc C_CZ C_int : ℝ) (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hC_CZ0 : 0 ≤ C_CZ)
    (hC_CZ : ∀ u : TorusW2p.W2p d p, ‖fun j i => TorusW2p.hessian i j u‖ ≤
      C_CZ * ‖TorusW2p.laplacian u‖)
    (hC_int0 : 0 ≤ C_int)
    (hC_int : ∀ u : TorusW2p.W2p d p, ‖fun i => TorusW2p.gradient i u‖ ≤
      (2 * (C_CZ * lam⁻¹ * (d : ℝ) * Mb + 1))⁻¹ * ‖fun j k => TorusW2p.hessian k j u‖ +
        C_int * ‖TorusW2p.value u‖)
    (a : UnitAddTorus (Fin d) → ℝ)
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : UnitAddTorus (Fin d) → ℝ)
    (ha : ∀ᵐ x ∂torusMeasure d, lam ≤ a x)
    (hb : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb)
    (hc : ∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc)
    (u : TorusW2p.W2p d p) (f : Lp ℝ p (torusMeasure d))
    (hpde : ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian u x +
        (∑ i : Fin d, b x i * TorusW2p.gradient i u x) +
        c x * TorusW2p.value u x = f x) :
    ‖u‖ ≤ ellipticConst d lam Mb Mc C_CZ C_int * (‖f‖ + ‖TorusW2p.value u‖) := by
  have hlap_G := torus_laplacian_norm_le_of_elliptic hlam hMb hMc ha hb hc
    (TorusW2p.laplacian u) (fun i => TorusW2p.gradient i u) (TorusW2p.value u) f hpde
  rw [TorusW2p.norm_eq u]
  exact elliptic_norm_algebra hlam hMb hMc hC_CZ0 hC_int0 (norm_nonneg f)
    (norm_nonneg _) (norm_nonneg _) hlap_G (hC_CZ u) (hC_int u)

/-- **Result 4: Global `W^{2,p}(𝕋ᵈ)` a priori estimate for nondivergence elliptic equations with
uniformly positive scalar leading coefficient** (Gilbarg–Trudinger, Theorem 9.11, p. 235).
Because the leading coefficient `a` is scalar, division by `a ≥ λ > 0` reduces directly to the
Laplacian estimate without continuity or a modulus of continuity on `a` (nor measurability
hypotheses on `a, b, c`). The constant `C ≥ 0` depends only on `d`, `p`, `lam`, `Mb`, and `Mc`, and
is quantified before `a`, `b`, `c`, `u`, and `f`. Holds for every `d : ℕ` (`d = 0` included) and
every `1 < p < ∞`. -/
theorem torus_w2p_elliptic_estimate {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {lam Mb Mc : ℝ} (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : UnitAddTorus (Fin d) → ℝ}
        {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
        {c : UnitAddTorus (Fin d) → ℝ},
        (∀ᵐ x ∂torusMeasure d, lam ≤ a x) →
        (∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc) →
        ∀ (u : TorusW2p.W2p d p) (f : Lp ℝ p (torusMeasure d)),
          (∀ᵐ x ∂torusMeasure d,
            a x * TorusW2p.laplacian u x +
              (∑ i : Fin d, b x i * TorusW2p.gradient i u x) +
              c x * TorusW2p.value u x = f x) →
          ‖u‖ ≤ C * (‖f‖ + ‖TorusW2p.value u‖) := by
  rcases torus_calderon_zygmund_hessian_norm (d := d) hp hp_top with ⟨C_CZ, hC_CZ0, hC_CZ⟩
  have hK0 : 0 ≤ C_CZ * lam⁻¹ * (d : ℝ) * Mb :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_CZ0 (inv_nonneg.mpr hlam.le)) (Nat.cast_nonneg d)) hMb
  have hε : 0 < (2 * (C_CZ * lam⁻¹ * (d : ℝ) * Mb + 1))⁻¹ :=
    inv_pos.mpr (mul_pos two_pos (add_pos_of_nonneg_of_pos hK0 zero_lt_one))
  rcases torus_w2p_gradient_norm_interpolation (d := d) (p := p) hp_top hε with
    ⟨C_int, hC_int0, hC_int⟩
  exact ⟨ellipticConst d lam Mb Mc C_CZ C_int, ellipticConst_nonneg d lam Mb Mc C_CZ C_int,
    fun {a b c} ha hb hc u f hpde =>
      torus_w2p_elliptic_estimate_of_consts d p lam Mb Mc C_CZ C_int
        hlam hMb hMc hC_CZ0 hC_CZ hC_int0 hC_int a b c ha hb hc u f hpde⟩

/-- **Result 5: Global `W^{2,p}(𝕋ᵈ)` elliptic estimate for continuous positive leading coefficient**
(Gilbarg–Trudinger, Theorem 9.11, p. 235). Corollary of `torus_w2p_elliptic_estimate` taking
`lam = min_{𝕋ᵈ} a > 0` by compactness of `UnitAddTorus (Fin d)`. -/
theorem torus_w2p_elliptic_estimate_of_continuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {a : UnitAddTorus (Fin d) → ℝ} (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x)
    {Mb Mc : ℝ} (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
        {c : UnitAddTorus (Fin d) → ℝ},
        (∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc) →
        ∀ (u : TorusW2p.W2p d p) (f : Lp ℝ p (torusMeasure d)),
          (∀ᵐ x ∂torusMeasure d,
            a x * TorusW2p.laplacian u x +
              (∑ i : Fin d, b x i * TorusW2p.gradient i u x) +
              c x * TorusW2p.value u x = f x) →
          ‖u‖ ≤ C * (‖f‖ + ‖TorusW2p.value u‖) := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ha_cont.continuousOn
  obtain ⟨C, hC0, hC⟩ := torus_w2p_elliptic_estimate (d := d) (p := p) hp hp_top
    (ha_pos x₀) hMb hMc
  exact ⟨C, hC0, fun hb hc u f hpde =>
    hC (Eventually.of_forall fun x => hx₀ (mem_univ x)) hb hc u f hpde⟩

end EllipticEstimate

end PDEBase.Elliptic

end

