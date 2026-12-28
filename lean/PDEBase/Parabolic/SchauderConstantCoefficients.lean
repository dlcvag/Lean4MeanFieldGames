/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSpace
import PDEBase.Parabolic.HeatPotentialsHessianHolder

/-! # Constant-coefficient parabolic Schauder estimates and Cauchy problem

This module proves the constant-coefficient parabolic Schauder a priori estimates and unique
solvability of the whole-space Cauchy problem
`∂ₜ u - ∑ i j, A i j ∂ᵢ ∂ⱼ u = f` on `ℝⁿ × [t₀, t₁]`, `u(·, t₀) = g`
in `ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ` and
`ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ` (`0 < α < 1`, `t₀ < t₁`)
for any constant symmetric uniformly positive definite matrix `A : Matrix (Fin n) (Fin n) ℝ`,
spatial linear pullbacks and the topological isomorphism `constParabolicOpEquiv`.

Sources:
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`),
  Section 2.3.1 (pp. 45–50) and Section 2.3.3 (pp. 57–59).
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type* (`Lad`), Chapter IV (no local PDF in `literature/`).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
  (`GilTru`), Section 4.3 (Lemma 4.4, Theorems 4.5–4.6, pp. 57–60) as the elliptic model. -/

open MeasureTheory Real Set Filter Topology Metric
open AnalysisBase.Holder
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Interval Matrix

noncomputable section

namespace PDEBase.Parabolic

/-! ### Goal 1: Domain, forcing, and initial-data bridges -/

section Bridges

private lemma add_clampTime_mem {t₀ t₁ s : ℝ} (ht : t₀ ≤ t₁) :
    t₀ + clampTime (t₁ - t₀) s ∈ Icc t₀ t₁ :=
  let hm := clampTime_mem (sub_nonneg.mpr ht) s
  ⟨le_add_of_nonneg_right hm.1, by linarith [hm.2]⟩

private def toParabolicPoint {n : ℕ} {t₀ t₁ : ℝ}
    (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) : ParabolicPoint n :=
  ⟨p.space, p.time.1 - t₀⟩

private lemma toParabolicPoint_mem {n : ℕ} {t₀ t₁ : ℝ}
    (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    toParabolicPoint p ∈ parabolicSlab n (t₁ - t₀) :=
  ⟨sub_nonneg.mpr p.time.2.1, sub_le_sub_right p.time.2.2 t₀⟩

private lemma toParabolicPoint_dist {n : ℕ} {t₀ t₁ : ℝ}
    (p q : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    dist (toParabolicPoint p) (toParabolicPoint q) = dist p q := by
  rw [parabolicPoint_dist_eq, ParabolicSlab.dist_def]; congr 1
  simp only [toParabolicPoint, Real.dist_eq, sub_sub_sub_cancel_right]

private lemma toParabolicPoint_continuous {n : ℕ} {t₀ t₁ : ℝ} :
    Continuous (toParabolicPoint :
      ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ → ParabolicPoint n) :=
  Metric.continuous_iff.mpr fun _ ε hε =>
    ⟨ε, hε, fun _ hq => by simpa only [toParabolicPoint_dist] using hq⟩

private lemma holderOnWith_add {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C₁ C₂ r : ℝ≥0} {u₁ u₂ : X → Y} {s : Set X}
    (h₁ : HolderOnWith C₁ r u₁ s) (h₂ : HolderOnWith C₂ r u₂ s) :
    HolderOnWith (C₁ + C₂) r (fun x => u₁ x + u₂ x) s := fun x hx y hy =>
  (edist_add_add_le _ _ _ _).trans
    ((add_le_add (h₁ x hx y hy) (h₂ x hx y hy)).trans_eq (by rw [ENNReal.coe_add, add_mul]))

private lemma holderWith_toParabolicPoint {n : ℕ} {α C : ℝ≥0} {t₀ t₁ : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] (u : ParabolicPoint n → Y)
    (hhol : HolderOnWith C α u (parabolicSlab n (t₁ - t₀))) :
    HolderWith C α (fun p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ =>
      u (toParabolicPoint p)) := fun p q => by
      rw [edist_dist, edist_dist]
      exact (ENNReal.ofReal_le_ofReal ((hhol.dist_le (toParabolicPoint_mem p)
          (toParabolicPoint_mem q)).trans_eq (by rw [toParabolicPoint_dist p q]))).trans_eq (by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)])

private def parabolicHolderOfSlab {n : ℕ} {α C : ℝ≥0} {t₀ t₁ : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : 0 < α) (u : ParabolicPoint n → Y)
    {M : ℝ} (hM : ∀ p ∈ parabolicSlab n (t₁ - t₀), ‖u p‖ ≤ M)
    (hhol : HolderOnWith C α u (parabolicSlab n (t₁ - t₀))) :
    ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ Y :=
  let v : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ → Y :=
    fun p => u (toParabolicPoint p)
  have hv_hol : HolderWith C α v := holderWith_toParabolicPoint u hhol
  holderSpace_ofBCF (BoundedContinuousFunction.ofNormedAddCommGroup v (hv_hol.continuous hα) M
    fun p => hM _ (toParabolicPoint_mem p)) hv_hol.memHolder

private lemma norm_parabolicHolderOfSlab_le {n : ℕ} {α C : ℝ≥0} {t₀ t₁ : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : 0 < α) (u : ParabolicPoint n → Y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p ∈ parabolicSlab n (t₁ - t₀), ‖u p‖ ≤ M)
    (hhol : HolderOnWith C α u (parabolicSlab n (t₁ - t₀))) :
    ‖parabolicHolderOfSlab hα u hM hhol‖ ≤ M + C := by
  let U := parabolicHolderOfSlab hα u hM hhol
  have hbcf : ‖holderSpace_toBCF U‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM0).mpr fun p => hM _ (toParabolicPoint_mem p)
  have hv_hol : HolderWith C α (U : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁ → Y) :=
    holderWith_toParabolicPoint u hhol
  rw [holderSpace_norm_def U]; exact add_le_add hbcf (by exact_mod_cast hv_hol.nnholderNorm_le)

private def shiftForcing {n : ℕ} {α : ℝ≥0} (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
  fun y s => f ⟨y, ⟨t₀ + clampTime (t₁ - t₀) s, add_clampTime_mem ht⟩⟩

private lemma shiftForcing_apply_of_mem {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc 0 (t₁ - t₀)) :
    shiftForcing t₀ t₁ ht f y s =
      f ⟨y, ⟨t₀ + s, ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩⟩⟩ := by
  simp only [shiftForcing, clampTime_of_mem hs]

private lemma shiftForcing_continuous {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    Continuous (Function.uncurry (shiftForcing t₀ t₁ ht f)) :=
  (holderSpace_continuous f).comp (ParabolicSlab.continuous_mk.comp (continuous_fst.prodMk
    ((continuous_const.add ((continuous_clampTime (t₁ - t₀)).comp
      continuous_snd)).subtype_mk _)))

private lemma shiftForcing_isHolderForcingOn {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    IsHolderForcingOn (t₁ - t₀) α (shiftForcing t₀ t₁ ht f)
      ‖f‖ (ParabolicHolderSpace.spatialHolderSeminorm f) where
  meas := (shiftForcing_continuous ht f).measurable
  bound := fun y s _ => holderSpace_norm_apply_le f
    ⟨y, ⟨t₀ + clampTime (t₁ - t₀) s, add_clampTime_mem ht⟩⟩
  holder := fun s _ x y => by
    rw [edist_dist, edist_dist]
    have hd := ParabolicHolderSpace.dist_spatial_le f x y
      ⟨t₀ + clampTime (t₁ - t₀) s, add_clampTime_mem ht⟩
    exact (ENNReal.ofReal_le_ofReal hd).trans_eq (by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)])

private lemma spatialHolderSeminorm_le_norm {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    (ParabolicHolderSpace.spatialHolderSeminorm f : ℝ) ≤ ‖f‖ :=
  (show (ParabolicHolderSpace.spatialHolderSeminorm f : ℝ) ≤
      (nnHolderNorm α (f : ParabolicSlab _ t₀ t₁ → ℝ) : ℝ) from by
    exact_mod_cast ParabolicHolderSpace.spatialHolderSeminorm_le f).trans
    (holderSpace_nnHolderNorm_le f)

private def e2Equiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E →L[ℝ] E →L[ℝ] F) ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm

private lemma iteratedFDeriv_two_eq_e2Equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (x : E) :
    iteratedFDeriv ℝ 2 g x = e2Equiv E F (fderiv ℝ (fderiv ℝ g) x) := by
  have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g) (n := 1) (x := x)
  have h2 : iteratedFDeriv ℝ 1 (fderiv ℝ g) x = (continuousMultilinearCurryFin1 ℝ E
      (E →L[ℝ] F)).symm (fderiv ℝ (fderiv ℝ g) x) := by
    ext v; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  rw [h1, Function.comp_apply, h2]; rfl

private lemma ck2_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (g : CkHolderSpace 2 α E ℝ) (y : E) :
    ‖fderiv ℝ (g : E → ℝ) y‖ ≤ ‖g‖ := by
  rw [← norm_iteratedFDeriv_one]; exact g.norm_iteratedFDeriv_le (by norm_num) y

private lemma ck2_norm_fderiv_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (g : CkHolderSpace 2 α E ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ (g : E → ℝ)) y‖ ≤ ‖g‖ := by
  have h := g.norm_iteratedFDeriv_le (by norm_num : 2 ≤ 2) y
  rw [iteratedFDeriv_two_eq_e2Equiv, (e2Equiv E ℝ).norm_map] at h; exact h

private lemma ck2_holderWith_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (g : CkHolderSpace 2 α E ℝ) :
    HolderWith ‖g‖₊ α (fderiv ℝ (fderiv ℝ (g : E → ℝ))) := fun x y => by
  rw [edist_dist, edist_dist]
  have h := g.norm_iteratedFDeriv_sub_le x y
  rw [iteratedFDeriv_two_eq_e2Equiv, iteratedFDeriv_two_eq_e2Equiv, ← map_sub,
    (e2Equiv E ℝ).norm_map] at h
  exact (ENNReal.ofReal_le_ofReal ((dist_eq_norm _ _).trans_le h)).trans_eq (by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnnorm g, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)])

end Bridges

/-! ### Constant-coefficient parabolic operator -/

section ConstantOperator

/-- Constant-coefficient second-order parabolic operator
`u ↦ ∂ₜ u - ∑ i j, A i j • u.hess (eᵢ) (eⱼ)` on `ParabolicC2HolderSpace`. -/
def constParabolicOp {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ →L[ℝ]
      ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ :=
  ParabolicC2HolderSpace.timeDerivL -
    ∑ i : Fin n, ∑ j : Fin n, (A i j) •
      ParabolicC2HolderSpace.dirSecondDerivHolderL
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Pointwise evaluation of `constParabolicOp A u`. -/
@[simp] theorem constParabolicOp_apply {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    constParabolicOp A u p = u.dt p -
      ∑ i : Fin n, ∑ j : Fin n, A i j *
        u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  change holderSpace_evalCLM p (constParabolicOp A u) = _
  simp only [constParabolicOp, sub_apply, sum_apply, smul_apply, map_sub, map_sum, map_smul,
    holderSpace_evalCLM_apply, ParabolicC2HolderSpace.timeDerivL_apply,
    ParabolicC2HolderSpace.dirSecondDerivHolderL_apply, smul_eq_mul]

/-- For `A = 1`, `constParabolicOp 1 u` is the heat operator `∂ₜ u - Δ u`. -/
theorem constParabolicOp_one_apply {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (p : ParabolicSlab (EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    constParabolicOp (1 : Matrix (Fin n) (Fin n) ℝ) u p = u.dt p -
      ∑ i : Fin n, u.hess p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [constParabolicOp_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]

/-- For `α ≤ 1`, `constParabolicOp A` coincides with `ParabolicC2HolderSpace.parabolicOp` with
constant coefficients `a i j = holderSpace_const (A i j)` and zero lower-order terms. -/
theorem constParabolicOp_eq_parabolicOp {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    constParabolicOp (α := α) (t₀ := t₀) (t₁ := t₁) A =
      ParabolicC2HolderSpace.parabolicOp hα (fun i j => holderSpace_const (A i j)) 0 0 := by
  ext u p; rw [constParabolicOp_apply, ParabolicC2HolderSpace.parabolicOp_apply]; simp

end ConstantOperator

/-! ### Goal 4: Existence and Schauder estimate for the heat equation -/

section HeatExistence

private lemma heatSemigroupExt_one_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun z => heatSemigroupExt 1 g (z, 0)) = g :=
  funext fun z => by simp [heatSemigroupExt]

private lemma heatSemigroupExt_one_pos {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (fun z => heatSemigroupExt 1 g (z, t)) = fun z => heatCauchy g z t :=
  funext fun z => by rw [heatSemigroupExt_of_pos 1 g z ht, one_mul]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma euclideanSpace_dual_eq_sum {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    L = ∑ i : Fin n,
      L (EuclideanSpace.single i 1) • innerSL ℝ (EuclideanSpace.single i 1) := by
  ext v
  conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp only [map_smul, smul_eq_mul, sum_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
    EuclideanSpace.single, Real.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private lemma heatSemigroupExt_fderiv_continuousOn {n : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) {M₀ M₁ : ℝ}
    (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun z => heatSemigroupExt 1 g (z, q.2)) q.1) (Set.univ ×ˢ Icc 0 T) := by
  have hform : ∀ q ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Icc (0 : ℝ) T,
      fderiv ℝ (fun z => heatSemigroupExt 1 g (z, q.2)) q.1 =
        ∑ i : Fin n, heatSemigroupExt 1
          (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) q •
          innerSL ℝ (EuclideanSpace.single i 1) := fun ⟨x, t⟩ ⟨_, ht0, _⟩ => by
    rw [euclideanSpace_dual_eq_sum (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t)) x)]
    refine Finset.sum_congr rfl fun i _ => ?_; congr 1
    rcases ht0.eq_or_lt with h0 | hpos
    · subst h0; simp [heatSemigroupExt]
    · rw [heatSemigroupExt_one_pos g hpos, heatSemigroupExt_of_pos _ _ x hpos, one_mul,
        (fderiv_heatCauchy_eq (hg.of_le (by norm_num)) hM₀ hM₁ x hpos).2.1]
  refine ContinuousOn.congr (continuousOn_finsetSum Finset.univ fun i _ => ?_) hform
  have hgi_cont : Continuous (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hg.continuous_fderiv (by norm_num))
  have hgi_bdd : ∀ y, ‖fderiv ℝ g y (EuclideanSpace.single i 1)‖ ≤ M₁ := fun y =>
    ((fderiv ℝ g y).le_opNorm (EuclideanSpace.single i 1)).trans (by
      have hn1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]
      rw [hn1, mul_one]; exact hM₁ y)
  exact (continuousOn_heatSemigroupExt one_pos hgi_cont hgi_bdd).smul continuousOn_const

private lemma heatSemigroupExt_grad_norm_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) {M₀ M₁ : ℝ}
    (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    ‖fderiv ℝ (fun z => heatSemigroupExt 1 g (z, s)) x‖ ≤ M₁ := by
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0, heatSemigroupExt_one_zero]; exact hM₁ x
  · rw [heatSemigroupExt_one_pos g hpos]
    exact (fderiv_heatCauchy_eq (hg.of_le (by norm_num)) hM₀ hM₁ x hpos).2.2

private lemma heatSemigroupExt_contDiff_slice {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ 2 (fun z => heatSemigroupExt 1 g (z, s)) := by
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0, heatSemigroupExt_one_zero]; exact hg
  · rw [heatSemigroupExt_one_pos g hpos]
    have hcomp := (heatCauchy_contDiffOn hg.continuous
      (memLp_top_of_bounded hg.continuous hM₀)).comp
      ((contDiff_id.prodMk (contDiff_const (c := s))).contDiffOn (s := Set.univ))
      (fun _ _ => hpos)
    exact contDiffOn_univ.mp (hcomp.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ _))

/-- **Heat equation in `ParabolicC2HolderSpace`: existence and Schauder estimate.**
For `0 < α < 1`, `t₀ < t₁` with `t₁ - t₀ ≤ T_max`,
`f : ParabolicHolderSpace α E t₀ t₁ ℝ`, and `g : CkHolderSpace 2 α E ℝ`, there exists
`u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` with `constParabolicOp 1 u = f` and
`traceAt t₀ u = g`, obeying `‖u‖ ≤ C * (‖f‖ + ‖g‖)` where `C ≥ 0` depends only on
`n`, `α`, and `T_max`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §2.3.1
(pp. 45–50). -/
theorem heat_parabolicC2Holder_exists_estimate {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (T_max : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
          (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ),
        ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
          constParabolicOp 1 u = f ∧
          ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u = g ∧
          ‖u‖ ≤ C * (‖f‖ + ‖g‖) := by
  let T' := max T_max 0; have hT'0 : 0 ≤ T' := le_max_right T_max 0
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have h2α : 0 < 2 - (α : ℝ) := by linarith [show (α : ℝ) < 1 from hα1]
  have _ := heatKernelDerivMoment_nonneg n 1 0
  have _ := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have _ := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
  have _ := heatKernelDerivMoment_nonneg n 4 (α : ℝ)
  let c_g_hess : ℝ := 1 + 1 + (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ)
  let c_f_hess : ℝ :=
    (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T' ^ ((α : ℝ) / 2) +
    ((10 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
      (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) +
      (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ))
  let C_f : ℝ := T' + 2 * heatKernelDerivMoment n 1 0 * √T' + (1 + (n : ℝ)) * c_f_hess + 1
  let C_g : ℝ := 1 + 1 + (1 + (n : ℝ)) * c_g_hess; let C : ℝ := max C_f C_g
  refine ⟨C, le_trans (by positivity : 0 ≤ C_f) (le_max_left C_f C_g),
    fun {t₀ t₁} ht hTmax f g => ?_⟩
  let E := EuclideanSpace ℝ (Fin n); let T := t₁ - t₀
  have hTpos : 0 < T := sub_pos.mpr ht; have hTT' : T ≤ T' := hTmax.trans (le_max_left T_max 0)
  let f₀ := shiftForcing t₀ t₁ ht.le f
  let H_f := ParabolicHolderSpace.spatialHolderSeminorm f
  have hf₀ : IsHolderForcingOn T α f₀ ‖f‖ H_f := shiftForcing_isHolderForcingOn ht.le f
  have hf₀_t : ∀ y : E, ContinuousOn (fun s => f₀ y s) (Icc 0 T) := fun y =>
    ((shiftForcing_continuous ht.le f).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hg_cd : ContDiff ℝ 2 (g : E → ℝ) := g.memCkHolder.contDiff
  have hM0 : ∀ y : E, ‖(g : E → ℝ) y‖ ≤ ‖g‖ := g.norm_apply_le
  have hM1 : ∀ y : E, ‖fderiv ℝ (g : E → ℝ) y‖ ≤ ‖g‖ := ck2_norm_fderiv_le g
  have hM2 : ∀ y : E, ‖fderiv ℝ (fderiv ℝ (g : E → ℝ)) y‖ ≤ ‖g‖ :=
    ck2_norm_fderiv_fderiv_le g
  have hH2 := ck2_holderWith_fderiv_fderiv g
  have hHf_le : (H_f : ℝ) ≤ ‖f‖ := spatialHolderSeminorm_le_norm f
  let val_map : ParabolicSlab E t₀ t₁ → ℝ := fun p =>
    heatSemigroupExt 1 g (p.space, p.time.1 - t₀) + heatDuhamel f₀ p.space (p.time.1 - t₀)
  have hp_map_cont : Continuous (fun p : ParabolicSlab E t₀ t₁ => (p.space, p.time.1 - t₀)) :=
    ParabolicSlab.continuous_space.prodMk
      ((continuous_subtype_val.comp ParabolicSlab.continuous_time).sub continuous_const)
  have hval_cont : Continuous val_map :=
    ((continuousOn_heatSemigroupExt one_pos hg_cd.continuous hM0).comp_continuous hp_map_cont
      fun p => ⟨trivial, sub_nonneg.mpr p.time.2.1, sub_le_sub_right p.time.2.2 t₀⟩).add
      (((holderOnWith_heatDuhamel_parabolic_one hα0 hTpos.le hf₀).continuousOn
        one_pos).comp_continuous toParabolicPoint_continuous toParabolicPoint_mem)
  have hval_bound :
      ∀ p : ParabolicSlab E t₀ t₁, ‖val_map p‖ ≤ ‖g‖ + T' * ‖f‖ := fun p => by
    have hs0 : 0 ≤ p.time.1 - t₀ := sub_nonneg.mpr p.time.2.1
    have hsT : p.time.1 - t₀ ≤ T := sub_le_sub_right p.time.2.2 t₀
    have hg_bd : |heatSemigroupExt 1 g (p.space, p.time.1 - t₀)| ≤ ‖g‖ := by
      rcases hs0.eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [heatSemigroupExt, ↓reduceIte]; exact hM0 p.space
      · rw [congrFun (heatSemigroupExt_one_pos g hpos) p.space]
        exact heatCauchy_norm_le hg_cd.continuous hM0 p.space hpos
    exact (norm_add_le _ _).trans (add_le_add hg_bd
      ((abs_heatDuhamel_le hα0 hf₀ p.space hs0 hsT).trans
        (mul_le_mul_of_nonneg_right (hsT.trans hTT') (norm_nonneg f))))
  let grad_map : ParabolicSlab E t₀ t₁ → (E →L[ℝ] ℝ) := fun p =>
    fderiv ℝ (fun z => heatSemigroupExt 1 g (z, p.time.1 - t₀)) p.space +
    fderiv ℝ (fun z => heatDuhamel f₀ z (p.time.1 - t₀)) p.space
  have hgrad_cont : Continuous grad_map :=
    ((heatSemigroupExt_fderiv_continuousOn hg_cd hM0 hM1).comp_continuous hp_map_cont
      fun p => ⟨trivial, sub_nonneg.mpr p.time.2.1, sub_le_sub_right p.time.2.2 t₀⟩).add
      (((holderOnWith_fderiv_heatDuhamel_parabolic_one hα0 hTpos.le hf₀).continuousOn
        one_pos).comp_continuous toParabolicPoint_continuous toParabolicPoint_mem)
  have hgrad_bound : ∀ p : ParabolicSlab E t₀ t₁,
      ‖grad_map p‖ ≤ ‖g‖ + 2 * heatKernelDerivMoment n 1 0 * √T' * ‖f‖ :=
    fun p => by
      have hs0 := sub_nonneg.mpr p.time.2.1; have hsT := sub_le_sub_right p.time.2.2 t₀
      exact (norm_add_le _ _).trans (add_le_add (heatSemigroupExt_grad_norm_le hg_cd hM0 hM1 _ hs0)
        ((norm_fderiv_heatDuhamel_le_T hα0 hf₀ p.space hs0 hsT).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTT')
            (by positivity)) (norm_nonneg f))))
  let hess_fn : ParabolicPoint n → (E →L[ℝ] E →L[ℝ] ℝ) := fun q =>
    fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, q.time))) q.space +
    fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f₀ z q.time)) q.space
  let M_hess : ℝ := ‖g‖ +
    (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T' ^ ((α : ℝ) / 2) * ‖f‖
  have hhess_bound : ∀ q ∈ parabolicSlab n T, ‖hess_fn q‖ ≤ M_hess := fun q hq =>
    (norm_add_le _ _).trans (add_le_add
      (norm_fderiv_fderiv_heatSemigroupExt_le hg_cd hM0 hM1 hM2 q.space hq.1)
      ((norm_fderiv_fderiv_heatDuhamel_le_T hα0 hf₀ q.space hq.1 hq.2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hTpos.le hTT' (by positivity)) (by positivity)) hHf_le
          (NNReal.coe_nonneg _) (by positivity))))
  let hhol_sum := holderOnWith_add (holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolicSlab
    (T := T) hg_cd hM0 hM1 hM2 hα0 (hα1.le.trans one_le_two) hH2)
    (holderOnWith_fderiv_fderiv_heatDuhamel_parabolicSlab hα0 hα1 hf₀)
  let u_hess := parabolicHolderOfSlab hα0 hess_fn hhess_bound hhol_sum
  let eval_ii : Fin n → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
  let u_dt : ParabolicHolderSpace α E t₀ t₁ ℝ :=
    f + ∑ i : Fin n, holderSpace_postCompCLM (eval_ii i) u_hess
  have hudt : ∀ q : ParabolicSlab E t₀ t₁, u_dt q = f q + ∑ i : Fin n,
      u_hess q (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun q => by
    change holderSpace_evalCLM q u_dt = _
    simp only [u_dt, map_add, map_sum, holderSpace_evalCLM_apply, holderSpace_postCompCLM_apply]
    rfl
  let val_bcf := BoundedContinuousFunction.ofNormedAddCommGroup val_map hval_cont
    (‖g‖ + T' * ‖f‖) hval_bound
  let grad_bcf := BoundedContinuousFunction.ofNormedAddCommGroup grad_map hgrad_cont
    (‖g‖ + 2 * heatKernelDerivMoment n 1 0 * √T' * ‖f‖) hgrad_bound
  have hnorm_val : ‖val_bcf‖ ≤ ‖g‖ + T' * ‖f‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr hval_bound
  have hnorm_grad : ‖grad_bcf‖ ≤ ‖g‖ + 2 * heatKernelDerivMoment n 1 0 * √T' * ‖f‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr hgrad_bound
  have hnorm_hess : ‖u_hess‖ ≤ c_f_hess * ‖f‖ + c_g_hess * ‖g‖ := by
    have h0 := norm_parabolicHolderOfSlab_le hα0 hess_fn (by positivity) hhess_bound hhol_sum
    have h1pos : 0 ≤ (10 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) +
        (2 / (1 - (α : ℝ))) * heatKernelDerivMoment n 3 (α : ℝ) +
        (2 * (n : ℝ) / (2 - (α : ℝ))) * heatKernelDerivMoment n 4 (α : ℝ) := by positivity
    refine h0.trans ?_; simp only [NNReal.coe_add, NNReal.coe_mk, coe_nnnorm]
    dsimp only [M_hess, c_f_hess, c_g_hess]; nlinarith [hHf_le, h1pos]
  have heval_norm : ∀ i : Fin n, ‖eval_ii i‖ ≤ 1 := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
      let e : E := EuclideanSpace.single i (1 : ℝ)
      have h1 : ‖e‖ = 1 := by dsimp only [e]; rw [PiLp.norm_single, norm_one]
      exact (((B e).le_opNorm e).trans (mul_le_mul_of_nonneg_right
        (B.le_opNorm e) (norm_nonneg e))).trans_eq (by rw [h1, mul_one, mul_one, one_mul])
  have hnorm_dt : ‖u_dt‖ ≤ ‖f‖ + (n : ℝ) * ‖u_hess‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ((Finset.sum_le_sum
      fun i _ => (norm_holderSpace_postCompCLM_le (eval_ii i) u_hess).trans
        (mul_le_mul_of_nonneg_right (heval_norm i) (norm_nonneg _))).trans_eq
      (by simp [one_mul]))))
  have hnh := mul_le_mul_of_nonneg_left hnorm_hess (Nat.cast_nonneg n)
  have hnorm_sum : ‖val_bcf‖ + ‖grad_bcf‖ + ‖u_hess‖ + ‖u_dt‖ ≤ C * (‖f‖ + ‖g‖) :=
    le_trans (show ‖val_bcf‖ + ‖grad_bcf‖ + ‖u_hess‖ + ‖u_dt‖ ≤
        C_f * ‖f‖ + C_g * ‖g‖ by dsimp only [C_f, C_g]; linarith)
      ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left C_f C_g) (norm_nonneg f))
        (mul_le_mul_of_nonneg_right (le_max_right C_f C_g) (norm_nonneg g))).trans_eq
        (mul_add _ _ _).symm)
  let u : ParabolicC2HolderSpace α E t₀ t₁ ℝ :=
    { val := val_bcf, grad := grad_bcf, hess := u_hess, dt := u_dt
      hasFDeriv_val := fun t x =>
        ((heatSemigroupExt_contDiff_slice hg_cd hM0 (sub_nonneg.mpr t.2.1)).differentiable
          (by norm_num) x).hasFDerivAt.add
          (hasFDerivAt_heatDuhamel_holder hα0 hf₀ x (sub_nonneg.mpr t.2.1)
            (sub_le_sub_right t.2.2 t₀)).differentiableAt.hasFDerivAt
      hasFDeriv_grad := fun t x =>
        (((heatSemigroupExt_contDiff_slice hg_cd hM0 (sub_nonneg.mpr t.2.1)).fderiv_right
          (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.add
          (hasFDerivAt_fderiv_heatDuhamel_holder hα0 hf₀ x (sub_nonneg.mpr t.2.1)
            (sub_le_sub_right t.2.2 t₀)).differentiableAt.hasFDerivAt
      hasDeriv_time := fun x t => by
        have hτ : t.1 - t₀ ∈ Icc 0 T := ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 t₀⟩
        have hsum := (heatSemigroupExt_hasDerivWithinAt_Icc hTpos hg_cd hM0 hM1 hM2
          hα0 (hα1.le.trans one_le_two) hH2 x (t.1 - t₀) hτ).add
          (heatDuhamel_hasDerivWithinAt_Icc hα0 (hα1.trans (by norm_num)) hTpos
            hf₀ hf₀_t x (t.1 - t₀) hτ)
        have hmaps : Set.MapsTo (fun s : ℝ => s - t₀) (Icc t₀ t₁) (Icc 0 T) :=
          fun s hs => ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t₀⟩
        have hcomp := hsum.comp t.1
          (((hasDerivAt_id t.1).sub_const t₀).hasDerivWithinAt (s := Icc t₀ t₁)) hmaps
        rw [mul_one] at hcomp
        refine (hcomp.congr (fun s hs => by simp only [dite_eq_left hs]; rfl)
          (by simp only [dite_eq_left t.2]; rfl)).congr_deriv ?_
        have hf₀_eq : f₀ x (t.1 - t₀) = f ⟨x, t⟩ :=
          (shiftForcing_apply_of_mem ht.le f x hτ).trans
            (congrArg (fun τ : Icc t₀ t₁ => f ⟨x, τ⟩) (Subtype.ext (by ring)))
        have hhess_sum : (∑ i : Fin n,
              u_hess ⟨x, t⟩ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
            (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g
              (z, t.1 - t₀))) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
            (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f₀ z (t.1 - t₀))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
          rw [← Finset.sum_add_distrib]; rfl
        rw [hudt ⟨x, t⟩, hf₀_eq, hhess_sum]; ring }
  refine ⟨u, holderSpace_ext fun p => by rw [constParabolicOp_one_apply, show u.dt p = u_dt p
      from rfl, show u.hess p = u_hess p from rfl, hudt p]; ring,
    CkHolderSpace.ext fun x => by
      rw [ParabolicC2HolderSpace.traceAt_apply]
      change val_map ⟨x, ⟨t₀, left_mem_Icc.mpr ht.le⟩⟩ = g x
      simp [val_map, heatSemigroupExt],
    by rw [ParabolicC2HolderSpace.norm_def u]; exact hnorm_sum⟩

end HeatExistence

/-! ### Goal 5: Uniqueness and heat a priori estimate -/

section HeatUniqueness

private lemma isHeatRegular_zero {n : ℕ} {T : ℝ} :
    IsHeatRegular T (fun _ : EuclideanSpace ℝ (Fin n) × ℝ => (0 : ℝ)) := by
  have hfd0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = fun _ => 0 :=
    funext fun y => (hasFDerivAt_const (0 : ℝ) y).fderiv
  have hfd0' : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) =>
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) = fun _ => 0 :=
    funext fun y => (hasFDerivAt_const _ y).fderiv
  exact
    { x_smooth := fun _ _ => contDiff_const, t_smooth := fun _ => contDiffOn_const
      dx_cont := fun _ => (continuousOn_const (c := (0 : ℝ))).congr fun _ _ => by simp [hfd0]
      dxx_cont := fun _ _ =>
        (continuousOn_const (c := (0 : ℝ))).congr fun _ _ => by simp [hfd0, hfd0']
      dt_cont := continuousOn_const.congr fun p hp =>
        (hasDerivWithinAt_const p.2 (Ioc 0 T) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Ioc 0 T p.2 hp.2)
      cont := continuousOn_const }

private lemma isHeatRegular_of_parabolicC2 {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    IsHeatRegular (t₁ - t₀) (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      u.val ⟨q.1, ⟨t₀ + clampTime (t₁ - t₀) q.2, add_clampTime_mem ht.le⟩⟩) := by
  let T := t₁ - t₀
  let V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q =>
    u.val ⟨q.1, ⟨t₀ + clampTime T q.2, add_clampTime_mem ht.le⟩⟩
  have hmap_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      ParabolicSlab.mk p.1 ⟨t₀ + clampTime T p.2, add_clampTime_mem ht.le⟩) :=
    ParabolicSlab.continuous_mk.comp (continuous_fst.prodMk
      ((continuous_const.add ((continuous_clampTime T).comp continuous_snd)).subtype_mk _))
  have hm : ∀ {t : ℝ}, t ∈ Ioc 0 T → t₀ + t ∈ Icc t₀ t₁ := fun hm =>
    ⟨le_add_of_nonneg_right hm.1.le, by linarith [hm.2]⟩
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Ioc 0 T),
      (⟨x, ⟨t₀ + clampTime T s, add_clampTime_mem ht.le⟩⟩ : ParabolicSlab _ t₀ t₁) =
        ⟨x, ⟨t₀ + s, hm hs⟩⟩ := fun x _ hs =>
    congrArg (ParabolicSlab.mk x)
      (Subtype.ext (congrArg (t₀ + ·) (clampTime_of_mem ⟨hs.1.le, hs.2⟩)))
  have hτ_fd : ∀ {t : ℝ} (ht_mem : t ∈ Ioc 0 T) (x : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y => V (y, t)) x = u.grad ⟨x, ⟨t₀ + t, hm ht_mem⟩⟩ :=
    fun {t} ht_mem x => by
      have hV : (fun y => V (y, t)) = fun y => u.val ⟨y, ⟨t₀ + t, hm ht_mem⟩⟩ :=
        funext fun y => congrArg u.val (hpt y ht_mem)
      rw [hV]; exact (u.hasFDeriv_val ⟨t₀ + t, hm ht_mem⟩ x).fderiv
  have ht_deriv : ∀ x (t : ℝ) (ht_mem : t ∈ Ioc 0 T),
      HasDerivWithinAt (fun s => V (x, s)) (u.dt ⟨x, ⟨t₀ + t, hm ht_mem⟩⟩) (Ioc 0 T) t :=
    fun x t ht_mem => by
      let τ : Icc t₀ t₁ := ⟨t₀ + t, hm ht_mem⟩
      have hcomp := (u.hasDeriv_time x τ).comp t
        (((hasDerivAt_id t).const_add t₀).hasDerivWithinAt) fun _ hs => hm hs
      rw [mul_one] at hcomp
      refine hcomp.congr
        (fun s hs => by
          change V (x, s) =
            if hr : t₀ + s ∈ Icc t₀ t₁ then u.val ⟨x, ⟨t₀ + s, hr⟩⟩ else 0
          rw [dite_eq_left (hm hs)]; exact congrArg u.val (hpt x hs))
        (by
          change V (x, t) =
            if hr : t₀ + t ∈ Icc t₀ t₁ then u.val ⟨x, ⟨t₀ + t, hr⟩⟩ else 0
          rw [dite_eq_left (hm ht_mem)]; exact congrArg u.val (hpt x ht_mem))
  refine
    { x_smooth := fun t ht_mem => ?_
      t_smooth := fun x => ?_
      dx_cont := fun i => ?_
      dxx_cont := fun i j => ?_
      dt_cont := ?_
      cont := (u.val.continuous.comp hmap_cont).continuousOn }
  · let τ : Icc t₀ t₁ := ⟨t₀ + t, hm ht_mem⟩
    have hfun : (fun x => V (x, t)) = fun x => u.val ⟨x, τ⟩ :=
      funext fun x => congrArg u.val (hpt x ht_mem)
    rw [hfun, show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (u.hasFDeriv_val τ x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (fun y => u.val ⟨y, τ⟩) = fun y => u.grad ⟨y, τ⟩ from
      funext fun y => (u.hasFDeriv_val τ y).fderiv]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => u.hess ⟨x, τ⟩,
      ((holderSpace_continuous u.hess).comp (ParabolicSlab.isometry_mk_space τ).continuous),
      fun x => u.hasFDeriv_grad τ x⟩
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 T)]
    refine ⟨fun t ht_mem => (ht_deriv x t ht_mem).differentiableWithinAt, ?_⟩
    exact ((holderSpace_continuous u.dt).comp
      (hmap_cont.comp (continuous_const.prodMk continuous_id))).continuousOn.congr
      fun t ht_mem => by
        rw [(ht_deriv x t ht_mem).derivWithin (uniqueDiffOn_Ioc 0 T t ht_mem)]
        exact (congrArg u.dt (hpt x ht_mem)).symm
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (u.grad.continuous.comp hmap_cont)).continuousOn.congr fun p hp => by
      rw [hτ_fd hp.2 p.1]
      exact congrArg (fun q => u.grad q (EuclideanSpace.single i 1)) (hpt p.1 hp.2).symm
  · let ev :
        (EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))
    refine (ev.continuous.comp
        ((holderSpace_continuous u.hess).comp hmap_cont)).continuousOn.congr fun p hp => ?_
    have hfd : fderiv ℝ (fun y => V (y, p.2)) =
        fun y => u.grad ⟨y, ⟨t₀ + p.2, hm hp.2⟩⟩ := funext fun y => hτ_fd hp.2 y
    rw [hfd, (u.hasFDeriv_grad ⟨t₀ + p.2, hm hp.2⟩ p.1).fderiv]
    exact congrArg (fun q => ev (u.hess q)) (hpt p.1 hp.2).symm
  · exact ((holderSpace_continuous u.dt).comp hmap_cont).continuousOn.congr fun p hp => by
      rw [(ht_deriv p.1 p.2 hp.2).derivWithin (uniqueDiffOn_Ioc 0 T p.2 hp.2)]
      exact (congrArg u.dt (hpt p.1 hp.2)).symm

/-- **Uniqueness in `ParabolicC2HolderSpace` for the heat equation (`t₀ < t₁`):**
two elements with equal `constParabolicOp 1` and equal `traceAt t₀` are equal (covering `n = 0`
via the mean-value/FTC argument and `0 < n` via `heat_viscous_uniqueness`).
Source: `evansPartialDifferentialEquations2010` §2.3.3, Theorem 7 (pp. 58–59). -/
theorem heat_parabolicC2Holder_unique {n : ℕ} {α : ℝ≥0} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u₁ u₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ}
    (hpde : constParabolicOp 1 u₁ = constParabolicOp 1 u₂)
    (hinit : ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u₁ =
      ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u₂) :
    u₁ = u₂ := by
  let v := u₁ - u₂
  have hv_pde : constParabolicOp 1 v = 0 := by rw [map_sub, hpde, sub_self]
  have hv_init : ∀ x, v.val ⟨x, ⟨t₀, left_mem_Icc.mpr ht.le⟩⟩ = 0 := fun x => by
    have h := congrFun (congrArg (fun g : CkHolderSpace 2 α _ ℝ => (g : _ → ℝ)) hinit) x
    simpa [v, ParabolicC2HolderSpace.traceAt_apply] using sub_eq_zero.mpr h
  suffices hzero : ∀ p, v.val p = 0 from
    sub_eq_zero.mp (ParabolicC2HolderSpace.ext_of_val_eq ht hzero)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro p
    let ψ : ℝ → ℝ := fun s => v.val ⟨p.space,
      ⟨max t₀ (min s t₁), ⟨le_max_left _ _, max_le ht.le (min_le_right _ _)⟩⟩⟩
    have hψ_cont : Continuous ψ :=
      v.val.continuous.comp (ParabolicSlab.continuous_mk.comp (continuous_const.prodMk
        ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)))
    have hdt0 : ∀ q, v.dt q = 0 := fun q => by
      have h := congrArg (fun h : ParabolicHolderSpace α _ t₀ t₁ ℝ => h q) hv_pde
      rw [constParabolicOp_one_apply] at h; simpa using h
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.time.2.1
      hψ_cont.continuousOn (fun s hs => by
        have hd := v.hasDeriv_time p.space ⟨s, ⟨hs.1.le, hs.2.le.trans p.time.2.2⟩⟩
        rw [hdt0] at hd
        refine (hd.hasDerivAt (Icc_mem_nhds hs.1
          (hs.2.trans_le p.time.2.2))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hs.1 (hs.2.trans_le p.time.2.2)] with r hr
          have hrIcc : r ∈ Icc t₀ t₁ := ⟨hr.1.le, hr.2.le⟩
          simp [ψ, hrIcc, min_eq_left hrIcc.2, max_eq_right hrIcc.1]))
      (continuous_const.intervalIntegrable _ _)
    rw [intervalIntegral.integral_zero] at hint
    have hpt : ψ p.time.1 = v.val p := by
      simp [ψ, min_eq_left p.time.2.2, max_eq_right p.time.2.1]
    have hp0 : ψ t₀ = 0 := by
      simpa only [ψ, min_eq_left ht.le, max_eq_right le_rfl] using hv_init p.space
    linarith
  · let T := t₁ - t₀; have hTpos : 0 < T := sub_pos.mpr ht
    let V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q =>
      v.val ⟨q.1, ⟨t₀ + clampTime T q.2, add_clampTime_mem ht.le⟩⟩
    have hpde_V : ∀ q ∈ Set.univ ×ˢ Ioo 0 T,
        deriv (fun s => V (q.1, s)) q.2 -
          1 * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => V (y, q.2))) q.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
      rintro ⟨x, t⟩ ⟨-, ht0, htT⟩
      let τ : Icc t₀ t₁ := ⟨t₀ + t, ⟨le_add_of_nonneg_right ht0.le, by linarith⟩⟩
      have ht_at : HasDerivAt
          (fun r => if hr : r ∈ Icc t₀ t₁ then v.val ⟨x, ⟨r, hr⟩⟩ else 0)
          (v.dt ⟨x, τ⟩) τ.1 :=
        (v.hasDeriv_time x τ).hasDerivAt
          (Icc_mem_nhds (by dsimp [τ]; linarith) (by dsimp [τ]; linarith))
      have hcomp : HasDerivAt (fun s => V (x, s)) (v.dt ⟨x, τ⟩ * 1) t :=
        (ht_at.comp t ((hasDerivAt_id t).const_add t₀)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
          have hsub : t₀ + s ∈ Icc t₀ t₁ :=
            ⟨le_add_of_nonneg_right hs.1.le, by linarith [hs.2]⟩
          change v.val ⟨x, ⟨t₀ + clampTime T s, add_clampTime_mem ht.le⟩⟩ =
            if hr : t₀ + s ∈ Icc t₀ t₁ then v.val ⟨x, ⟨t₀ + s, hr⟩⟩ else 0
          rw [dite_eq_left hsub]
          exact congrArg (fun r => v.val ⟨x, r⟩)
            (Subtype.ext (congrArg (t₀ + ·) (clampTime_of_mem ⟨hs.1.le, hs.2.le⟩))))
      rw [mul_one] at hcomp
      have hV_xx : fderiv ℝ (fderiv ℝ (fun y => V (y, t))) x = v.hess ⟨x, τ⟩ := by
        have hfd1 : fderiv ℝ (fun y => V (y, t)) = fun y => v.grad ⟨y, τ⟩ :=
          funext fun y => by
            have hV : (fun z => V (z, t)) = fun z => v.val ⟨z, τ⟩ := funext fun z =>
              congrArg (fun r => v.val ⟨z, r⟩)
                (Subtype.ext (congrArg (t₀ + ·) (clampTime_of_mem ⟨ht0.le, htT.le⟩)))
            rw [hV]; exact (v.hasFDeriv_val τ y).fderiv
        rw [hfd1]; exact (v.hasFDeriv_grad τ x).fderiv
      have hop := congrArg (fun h : ParabolicHolderSpace α _ t₀ t₁ ℝ => h ⟨x, τ⟩) hv_pde
      rw [constParabolicOp_one_apply] at hop; rw [one_mul, hcomp.deriv, hV_xx]; simpa using hop
    have huniq := heat_viscous_uniqueness hn one_pos hTpos (f := fun _ => (0 : ℝ))
      continuousOn_const (isHeatRegular_of_parabolicC2 ht v) isHeatRegular_zero hpde_V
      (fun _ _ => by simp [deriv_const])
      (fun x => by
        change V (x, 0) = 0
        exact (congrArg (fun r => v.val ⟨x, r⟩)
          (Subtype.ext (by
            dsimp only; rw [clampTime_of_mem (left_mem_Icc.mpr hTpos.le), add_zero]))).trans
          (hv_init x))
      (B := ‖v.val‖)
      (fun _ _ _ => by simpa only [Real.norm_eq_abs] using v.val.norm_coe_le_norm _)
      (fun _ _ _ => by simpa only [abs_zero] using norm_nonneg v.val)
    intro p
    have hτ : p.time.1 - t₀ ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr p.time.2.1, sub_le_sub_right p.time.2.2 t₀⟩
    have hpt : (⟨p.space, ⟨t₀ + clampTime T (p.time.1 - t₀), add_clampTime_mem ht.le⟩⟩ :
        ParabolicSlab _ t₀ t₁) = p := by
      cases p with
      | mk x t =>
        exact congrArg (ParabolicSlab.mk x)
          (Subtype.ext (by dsimp only; rw [clampTime_of_mem hτ]; ring))
    have h := huniq (p.space, p.time.1 - t₀) ⟨trivial, hτ⟩
    dsimp only [V] at h; rwa [hpt] at h

/-- **Schauder a priori estimate for the heat equation in `ParabolicC2HolderSpace`:**
for `0 < α < 1` and `T_max`, there exists `C ≥ 0` depending only on `n`, `α`, and `T_max` such
that every `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`t₀ < t₁`, `t₁ - t₀ ≤ T_max`)
obeys `‖u‖ ≤ C * (‖constParabolicOp 1 u‖ + ‖traceAt t₀ u‖)`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §§2.3.1, 2.3.3. -/
theorem heat_parabolicC2Holder_apriori {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (T_max : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
          ‖u‖ ≤ C * (‖constParabolicOp 1 u‖ +
            ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by
  obtain ⟨C, hC, hex⟩ := heat_parabolicC2Holder_exists_estimate (n := n) hα0 hα1 T_max
  refine ⟨C, hC, fun {t₀ t₁} ht hTmax u => ?_⟩
  obtain ⟨v, hpde, hinit, hv_le⟩ := hex ht hTmax (constParabolicOp 1 u)
    (ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u)
  rwa [heat_parabolicC2Holder_unique ht hpde hinit] at hv_le

end HeatUniqueness

/-! ### Goal 6: Spatial linear pullbacks and constant SPD parabolic problems -/

section SpatialPullbacks

private def bilinearPrecompL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (M : E →L[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun B => B.bilinearComp M M
      map_add' := fun _ _ => by ext v w; rfl
      map_smul' := fun _ _ => by ext v w; rfl }
    (‖M‖ ^ 2) fun B => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.bilinearComp_apply]
        have h1 := ((B (M v)).le_opNorm (M w)).trans (mul_le_mul (B.le_opNorm (M v))
          (M.le_opNorm w) (norm_nonneg _) (by positivity))
        exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (M.le_opNorm v) (norm_nonneg _)) (by positivity))).trans_eq (by ring)

private lemma parabolicSlab_map_lipschitzWith {t₀ t₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E →L[ℝ] E) :
    LipschitzWith (max ‖M‖₊ 1)
      (fun p : ParabolicSlab E t₀ t₁ => ParabolicSlab.mk (M p.space) p.time) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [ParabolicSlab.dist_def, ParabolicSlab.dist_def, NNReal.coe_max, NNReal.coe_one,
      coe_nnnorm]
    have hM : dist (M p.space) (M q.space) ≤ ‖M‖ * dist p.space q.space := by
      rw [dist_eq_norm, dist_eq_norm, ← M.map_sub p.space q.space]; exact M.le_opNorm _
    exact (add_le_add (hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _))).trans_eq
      (mul_add _ _ _).symm

private lemma max_one_max_rpow {r : ℝ} (hr : 0 ≤ r) (α : ℝ≥0) :
    max 1 ((max r 1) ^ (α : ℝ)) = max 1 (r ^ (α : ℝ)) := by
  rcases le_total r 1 with h | h
  · rw [max_eq_right h, Real.one_rpow, max_self, max_eq_left (Real.rpow_le_one hr h α.coe_nonneg)]
  · rw [max_eq_left h, max_eq_right (Real.one_le_rpow h α.coe_nonneg)]

private def parabolicHolderSpace_compCLM (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) :
    ParabolicHolderSpace α E t₀ t₁ F →L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  holderSpace_compLipschitz (parabolicSlab_map_lipschitzWith M)

/-- Spatial precomposition by `L : E ≃L[ℝ] E` as a continuous linear equivalence on
`ParabolicHolderSpace α E t₀ t₁ F`. -/
def parabolicHolderSpace_compLinearEquiv (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) :
    ParabolicHolderSpace α E t₀ t₁ F ≃L[ℝ] ParabolicHolderSpace α E t₀ t₁ F :=
  ContinuousLinearEquiv.equivOfInverse
    (parabolicHolderSpace_compCLM α E t₀ t₁ F (L : E →L[ℝ] E))
    (parabolicHolderSpace_compCLM α E t₀ t₁ F (L.symm : E →L[ℝ] E))
    (fun u => holderSpace_ext fun p => by
      simp [parabolicHolderSpace_compCLM, holderSpace_compLipschitz_apply])
    (fun u => holderSpace_ext fun p => by
      simp [parabolicHolderSpace_compCLM, holderSpace_compLipschitz_apply])

/-- Pointwise formula for `parabolicHolderSpace_compLinearEquiv`. -/
@[simp] theorem parabolicHolderSpace_compLinearEquiv_apply {α : ℝ≥0} {E : Type*}
    {t₀ t₁ : ℝ} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] E)
    (u : ParabolicHolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    parabolicHolderSpace_compLinearEquiv α E t₀ t₁ F L u p = u ⟨L p.space, p.time⟩ :=
  rfl

/-- Norm bound for spatial linear precomposition on `ParabolicHolderSpace`:
`‖compLinearEquiv α E t₀ t₁ F L u‖ ≤ max 1 (‖L‖ ^ α) * ‖u‖`. -/
theorem norm_parabolicHolderSpace_compLinearEquiv_le {α : ℝ≥0} {E : Type*} {t₀ t₁ : ℝ}
    {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (u : ParabolicHolderSpace α E t₀ t₁ F) :
    ‖parabolicHolderSpace_compLinearEquiv α E t₀ t₁ F L u‖ ≤
      max 1 (‖(L : E →L[ℝ] E)‖ ^ (α : ℝ)) * ‖u‖ := by
  change ‖parabolicHolderSpace_compCLM α E t₀ t₁ F (L : E →L[ℝ] E) u‖ ≤ _
  have h := norm_holderSpace_compLipschitz_le
    (parabolicSlab_map_lipschitzWith (t₀ := t₀) (t₁ := t₁) (L : E →L[ℝ] E)) u
  simpa only [parabolicHolderSpace_compCLM, NNReal.coe_max, NNReal.coe_one, coe_nnnorm,
    max_one_max_rpow (norm_nonneg (L : E →L[ℝ] E)) α] using h

private lemma ck2_comp_holderWith {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (g : CkHolderSpace 2 α E F) :
    HolderWith (‖M‖₊ ^ 2 * ‖M‖₊ ^ (α : ℝ) *
      nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F))) α
      (iteratedFDeriv ℝ 2 (fun y => g (M y))) := fun x y => by
  rw [edist_dist, edist_dist]
  have hf : (fun z => g (M z)) = (g : E → F) ∘ M := rfl
  have hg_cd : ContDiff ℝ 2 (g : E → F) := g.memCkHolder.contDiff
  rw [hf, M.iteratedFDeriv_comp_right hg_cd x (by norm_num),
    M.iteratedFDeriv_comp_right hg_cd y (by norm_num)]
  have hsub : (iteratedFDeriv ℝ 2 (g : E → F) (M x)).compContinuousLinearMap (fun _ => M) -
      (iteratedFDeriv ℝ 2 (g : E → F) (M y)).compContinuousLinearMap (fun _ => M) =
      (iteratedFDeriv ℝ 2 (g : E → F) (M x) -
        iteratedFDeriv ℝ 2 (g : E → F) (M y)).compContinuousLinearMap (fun _ => M) := by
    ext v; rfl
  rw [dist_eq_norm, hsub]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ 2 (g : E → F) (M x) - iteratedFDeriv ℝ 2 (g : E → F) (M y))
    (fun _ : Fin 2 => M)
  rw [Finset.prod_const, Finset.card_fin] at hnorm
  have hg_hol := g.memCkHolder.holder.holderWith.dist_le (M x) (M y)
  rw [dist_eq_norm, dist_eq_norm, ← M.map_sub x y] at hg_hol
  have hrpow : ‖M (x - y)‖ ^ (α : ℝ) ≤ ‖M‖ ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
    (Real.rpow_le_rpow (norm_nonneg _) (M.le_opNorm (x - y)) α.coe_nonneg).trans_eq
      (Real.mul_rpow (norm_nonneg _) (norm_nonneg _))
  have hdist : ‖(iteratedFDeriv ℝ 2 (g : E → F) (M x) -
      iteratedFDeriv ℝ 2 (g : E → F) (M y)).compContinuousLinearMap (fun _ => M)‖ ≤
      ((‖M‖₊ ^ 2 * ‖M‖₊ ^ (α : ℝ) *
        nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F)) : ℝ≥0) : ℝ) *
        dist x y ^ (α : ℝ) := by
    refine (hnorm.trans (mul_le_mul_of_nonneg_right (hg_hol.trans
      (mul_le_mul_of_nonneg_left hrpow NNReal.zero_le_coe)) (sq_nonneg _))).trans_eq ?_
    rw [dist_eq_norm, show g.toFun = (g : E → F) from rfl]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_rpow, coe_nnnorm]; ring
  exact (ENNReal.ofReal_le_ofReal hdist).trans_eq (by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)])

private lemma ck2_comp_memCkHolder {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (g : CkHolderSpace 2 α E F) :
    MemCkHolder 2 α (fun x => g (M x)) :=
  { contDiff := (g.memCkHolder.contDiff).comp M.contDiff
    bounded := fun m hm => ⟨‖g.iteratedFDerivBCF m hm‖ * ‖M‖ ^ m, fun x => by
      have hf : (fun y => g (M y)) = (g : E → F) ∘ M := rfl
      have hg_cd : ContDiff ℝ 2 (g : E → F) := g.memCkHolder.contDiff
      rw [hf, M.iteratedFDeriv_comp_right hg_cd x (by exact_mod_cast hm)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin]
      exact mul_le_mul_of_nonneg_right
        ((g.iteratedFDerivBCF m hm).norm_coe_le_norm (M x)) (pow_nonneg (norm_nonneg _) m)⟩
    holder := (ck2_comp_holderWith M g).memHolder }

private def ckHolderSpace_compLM (α : ℝ≥0) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) : CkHolderSpace 2 α E F →ₗ[ℝ] CkHolderSpace 2 α E F where
  toFun := fun g => ⟨fun x => g (M x), ck2_comp_memCkHolder M g⟩
  map_add' := fun _ _ => CkHolderSpace.ext fun _ => rfl
  map_smul' := fun _ _ => CkHolderSpace.ext fun _ => rfl

private lemma norm_ckHolderSpace_compLM_le {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (g : CkHolderSpace 2 α E F) :
    ‖ckHolderSpace_compLM α E F M g‖ ≤
      (1 + ‖M‖ + ‖M‖ ^ 2 + ‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ)) * ‖g‖ := by
  let fcomp := ckHolderSpace_compLM α E F M g
  have hbd : ∀ m (hm : m ≤ 2), ‖fcomp.iteratedFDerivBCF m hm‖ ≤
      ‖M‖ ^ m * ‖g.iteratedFDerivBCF m hm‖ := fun m hm =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
      have hf : (fcomp : E → F) = (g : E → F) ∘ M := rfl
      have hg_cd : ContDiff ℝ 2 (g : E → F) := g.memCkHolder.contDiff
      rw [CkHolderSpace.iteratedFDerivBCF_apply, hf,
        M.iteratedFDeriv_comp_right hg_cd x (by exact_mod_cast hm)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((g.iteratedFDerivBCF m hm).norm_coe_le_norm (M x)) (pow_nonneg (norm_nonneg _) m)
  have h0 : ‖fcomp.iteratedFDerivBCF 0 (by norm_num)‖ ≤
      ‖g.iteratedFDerivBCF 0 (by norm_num)‖ := by simpa using hbd 0 (by norm_num)
  have h1 : ‖fcomp.iteratedFDerivBCF 1 (by norm_num)‖ ≤
      ‖M‖ * ‖g.iteratedFDerivBCF 1 (by norm_num)‖ := by simpa using hbd 1 (by norm_num)
  have h2 := hbd 2 (by norm_num)
  have hhol : (nnHolderNorm α (iteratedFDeriv ℝ 2 (fcomp : E → F)) : ℝ) ≤
      (‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ)) * (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F)) :
        ℝ) := by
    rw [show (fcomp : E → F) = fun y => g (M y) from rfl]
    simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_rpow, coe_nnnorm] using
      NNReal.coe_le_coe.mpr (ck2_comp_holderWith M g).nnholderNorm_le
  let K := 1 + ‖M‖ + ‖M‖ ^ 2 + ‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ)
  have hM1 := norm_nonneg M; have hM2 := sq_nonneg ‖M‖
  have hMa : 0 ≤ ‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ) := by positivity
  change ‖fcomp‖ ≤ _
  rw [CkHolderSpace.norm_def fcomp, CkHolderSpace.norm_def g,
    Fin.sum_univ_three, Fin.sum_univ_three]
  calc
    _ ≤ ‖g.iteratedFDerivBCF 0 _‖ + ‖M‖ * ‖g.iteratedFDerivBCF 1 _‖ +
          ‖M‖ ^ 2 * ‖g.iteratedFDerivBCF 2 _‖ +
          (‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ)) *
            (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F)) : ℝ) :=
        add_le_add (add_le_add (add_le_add h0 h1) h2) hhol
    _ ≤ K * ‖g.iteratedFDerivBCF 0 _‖ + K * ‖g.iteratedFDerivBCF 1 _‖ +
          K * ‖g.iteratedFDerivBCF 2 _‖ +
          K * (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F)) : ℝ) := by
        refine add_le_add (add_le_add (add_le_add
          (le_mul_of_one_le_left (norm_nonneg _) (by dsimp only [K]; linarith))
          (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (NNReal.zero_le_coe))
    _ = K * (‖g.iteratedFDerivBCF 0 _‖ + ‖g.iteratedFDerivBCF 1 _‖ +
          ‖g.iteratedFDerivBCF 2 _‖ +
          (nnHolderNorm α (iteratedFDeriv ℝ 2 (g : E → F)) : ℝ)) := by ring

private def ckHolderSpace_compCLM (α : ℝ≥0) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) : CkHolderSpace 2 α E F →L[ℝ] CkHolderSpace 2 α E F :=
  (ckHolderSpace_compLM α E F M).mkContinuous
    (1 + ‖M‖ + ‖M‖ ^ 2 + ‖M‖ ^ 2 * ‖M‖ ^ (α : ℝ))
    (norm_ckHolderSpace_compLM_le M)

/-- Spatial linear precomposition `g ↦ g ∘ L` as a continuous linear equivalence on
`CkHolderSpace 2 α E F`. -/
def ckHolderSpace_compLinearEquiv (α : ℝ≥0) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) :
    CkHolderSpace 2 α E F ≃L[ℝ] CkHolderSpace 2 α E F :=
  ContinuousLinearEquiv.equivOfInverse
    (ckHolderSpace_compCLM α E F (L : E →L[ℝ] E))
    (ckHolderSpace_compCLM α E F (L.symm : E →L[ℝ] E))
    (fun g => CkHolderSpace.ext fun x => by change g (L (L.symm x)) = g x; simp)
    (fun g => CkHolderSpace.ext fun x => by change g (L.symm (L x)) = g x; simp)

/-- Pointwise formula for `ckHolderSpace_compLinearEquiv`. -/
@[simp] theorem ckHolderSpace_compLinearEquiv_apply {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (g : CkHolderSpace 2 α E F) (x : E) :
    ckHolderSpace_compLinearEquiv α E F L g x = g (L x) :=
  rfl

/-- Norm bound for spatial linear precomposition on `CkHolderSpace 2 α`:
`‖compLinearEquiv α E F L g‖ ≤`
`(1 + ‖L‖ + ‖L‖^2 + ‖L‖^2 * ‖L‖^α) * ‖g‖`. -/
theorem norm_ckHolderSpace_compLinearEquiv_le {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (g : CkHolderSpace 2 α E F) :
    ‖ckHolderSpace_compLinearEquiv α E F L g‖ ≤
      (1 + ‖(L : E →L[ℝ] E)‖ + ‖(L : E →L[ℝ] E)‖ ^ 2 +
        ‖(L : E →L[ℝ] E)‖ ^ 2 * ‖(L : E →L[ℝ] E)‖ ^ (α : ℝ)) * ‖g‖ :=
  norm_ckHolderSpace_compLM_le (L : E →L[ℝ] E) g

private def parabolicC2HolderSpace_compFun (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ParabolicC2HolderSpace α E t₀ t₁ F :=
  let φ_cont : C(ParabolicSlab E t₀ t₁, ParabolicSlab E t₀ t₁) :=
    ⟨fun p => ⟨M p.space, p.time⟩,
      ParabolicSlab.continuous_mk.comp ((M.continuous.comp ParabolicSlab.continuous_space).prodMk
        ParabolicSlab.continuous_time)⟩
  let grad_fn : ParabolicSlab E t₀ t₁ → (E →L[ℝ] F) := fun p =>
    (u.grad (φ_cont p)).comp M
  have hgrad_cont : Continuous grad_fn :=
    ((ContinuousLinearMap.compL ℝ E E F).flip M).continuous.comp
      (u.grad.continuous.comp φ_cont.continuous)
  have hgrad_bd : ∀ p : ParabolicSlab E t₀ t₁, ‖grad_fn p‖ ≤ ‖M‖ * ‖u.grad‖ :=
    fun p => ((u.grad (φ_cont p)).opNorm_comp_le M).trans
      (mul_le_mul_of_nonneg_right (u.grad.norm_coe_le_norm _) (norm_nonneg M)) |>.trans_eq
      (mul_comm _ _)
  { val := u.val.compContinuous φ_cont
    grad := BoundedContinuousFunction.ofNormedAddCommGroup grad_fn hgrad_cont
      (‖M‖ * ‖u.grad‖) hgrad_bd
    hess := (holderSpace_postCompCLM (bilinearPrecompL (F := F) M)).comp
      (parabolicHolderSpace_compCLM α E t₀ t₁ (E →L[ℝ] E →L[ℝ] F) M) u.hess
    dt := parabolicHolderSpace_compCLM α E t₀ t₁ F M u.dt
    hasFDeriv_val := fun t x => (u.hasFDeriv_val t (M x)).comp x M.hasFDerivAt
    hasFDeriv_grad := fun t x =>
      (((ContinuousLinearMap.compL ℝ E E F).flip M).hasFDerivAt.comp (M x)
        (u.hasFDeriv_grad t (M x)) |>.comp x M.hasFDerivAt).congr_fderiv
        (by ext v w; rfl)
    hasDeriv_time := fun x t => u.hasDeriv_time (M x) t }

private lemma parabolicC2HolderSpace_compFun_cancel {α : ℝ≥0} {E : Type*} {t₀ t₁ : ℝ}
    {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M₁ M₂ : E →L[ℝ] E) (hM : ∀ x, M₁ (M₂ x) = x)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    parabolicC2HolderSpace_compFun α E t₀ t₁ F M₂
        (parabolicC2HolderSpace_compFun α E t₀ t₁ F M₁ u) = u :=
  ParabolicC2HolderSpace.ext
    (BoundedContinuousFunction.ext fun _ => by simp [parabolicC2HolderSpace_compFun, hM])
    (BoundedContinuousFunction.ext fun _ => by ext _; simp [parabolicC2HolderSpace_compFun, hM])
    (holderSpace_ext fun _ => by
      ext _ _; simp [parabolicC2HolderSpace_compFun, holderSpace_postCompCLM_apply,
        bilinearPrecompL, parabolicHolderSpace_compCLM, holderSpace_compLipschitz_apply, hM])
    (holderSpace_ext fun _ => by
      simp [parabolicC2HolderSpace_compFun, parabolicHolderSpace_compCLM,
        holderSpace_compLipschitz_apply, hM])

private def parabolicC2HolderSpace_compLM (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) :
    ParabolicC2HolderSpace α E t₀ t₁ F →ₗ[ℝ]
      ParabolicC2HolderSpace α E t₀ t₁ F where
  toFun := parabolicC2HolderSpace_compFun α E t₀ t₁ F M
  map_add' := fun _ _ => ParabolicC2HolderSpace.ext (BoundedContinuousFunction.ext fun _ => rfl)
    (BoundedContinuousFunction.ext fun _ => rfl) (holderSpace_ext fun _ => rfl)
    (holderSpace_ext fun _ => rfl)
  map_smul' := fun _ _ => ParabolicC2HolderSpace.ext (BoundedContinuousFunction.ext fun _ => rfl)
    (BoundedContinuousFunction.ext fun _ => rfl) (holderSpace_ext fun _ => rfl)
    (holderSpace_ext fun _ => rfl)

private lemma compLM_val_norm_le {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖(parabolicC2HolderSpace_compLM α E t₀ t₁ F M u).val‖ ≤ ‖u.val‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => u.val.norm_coe_le_norm _

private lemma compLM_grad_norm_le {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖(parabolicC2HolderSpace_compLM α E t₀ t₁ F M u).grad‖ ≤ ‖M‖ * ‖u.grad‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun _ =>
    ((u.grad _).opNorm_comp_le M).trans
      (mul_le_mul_of_nonneg_right (u.grad.norm_coe_le_norm _) (norm_nonneg M)) |>.trans_eq
      (mul_comm _ _)

private lemma parabolicHolder_compCLM_norm_le {α : ℝ≥0} {E Y : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : E →L[ℝ] E) (w : ParabolicHolderSpace α E t₀ t₁ Y) :
    ‖parabolicHolderSpace_compCLM α E t₀ t₁ Y M w‖ ≤ max 1 (‖M‖ ^ (α : ℝ)) * ‖w‖ := by
  have h := norm_holderSpace_compLipschitz_le
    (parabolicSlab_map_lipschitzWith (t₀ := t₀) (t₁ := t₁) M) w
  simpa only [parabolicHolderSpace_compCLM, NNReal.coe_max, NNReal.coe_one, coe_nnnorm,
    max_one_max_rpow (norm_nonneg M) α] using h

private lemma compLM_hess_norm_le {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖(parabolicC2HolderSpace_compLM α E t₀ t₁ F M u).hess‖ ≤
      ‖M‖ ^ 2 * (max 1 (‖M‖ ^ (α : ℝ)) * ‖u.hess‖) :=
  (norm_holderSpace_postCompCLM_le _ _).trans (mul_le_mul
    (LinearMap.mkContinuous_norm_le _ (sq_nonneg _) _)
    (parabolicHolder_compCLM_norm_le M u.hess) (norm_nonneg _) (sq_nonneg _))

private lemma compLM_dt_norm_le {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖(parabolicC2HolderSpace_compLM α E t₀ t₁ F M u).dt‖ ≤
      max 1 (‖M‖ ^ (α : ℝ)) * ‖u.dt‖ :=
  parabolicHolder_compCLM_norm_le M u.dt

private lemma norm_parabolicC2HolderSpace_compLM_le {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖parabolicC2HolderSpace_compLM α E t₀ t₁ F M u‖ ≤
      (1 + ‖M‖ + ‖M‖ ^ 2) * max 1 (‖M‖ ^ (α : ℝ)) * ‖u‖ := by
  let K := max 1 (‖M‖ ^ (α : ℝ)); let S := 1 + ‖M‖ + ‖M‖ ^ 2
  have hmax : 1 ≤ K := le_max_left _ _; have hM0 := norm_nonneg M
  have hS1 : 1 ≤ S := by dsimp only [S]; linarith [sq_nonneg ‖M‖]
  have hMS : ‖M‖ ≤ S := by dsimp only [S]; linarith [sq_nonneg ‖M‖]
  have hM2S : ‖M‖ ^ 2 ≤ S := by dsimp only [S]; linarith
  have h1 := (compLM_val_norm_le M u).trans ((le_mul_of_one_le_left (norm_nonneg _) hmax).trans
    (le_mul_of_one_le_left (by positivity) hS1))
  have h2 := (compLM_grad_norm_le M u).trans ((mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) hmax) hM0).trans
    (mul_le_mul_of_nonneg_right hMS (by positivity)))
  have h3 := (compLM_hess_norm_le M u).trans (mul_le_mul_of_nonneg_right hM2S (by positivity))
  have h4 := (compLM_dt_norm_le M u).trans (le_mul_of_one_le_left (by positivity) hS1)
  rw [ParabolicC2HolderSpace.norm_def (parabolicC2HolderSpace_compLM α E t₀ t₁ F M u),
    ParabolicC2HolderSpace.norm_def u]
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by dsimp only [K, S]; ring)

private def parabolicC2HolderSpace_compCLM (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] E) :
    ParabolicC2HolderSpace α E t₀ t₁ F →L[ℝ] ParabolicC2HolderSpace α E t₀ t₁ F :=
  (parabolicC2HolderSpace_compLM α E t₀ t₁ F M).mkContinuous
    ((1 + ‖M‖ + ‖M‖ ^ 2) * max 1 (‖M‖ ^ (α : ℝ)))
    (norm_parabolicC2HolderSpace_compLM_le M)

/-- Spatial precomposition by `L : E ≃L[ℝ] E` as a continuous linear equivalence on
`ParabolicC2HolderSpace α E t₀ t₁ F`. -/
def parabolicC2HolderSpace_compLinearEquiv (α : ℝ≥0) (E : Type*) (t₀ t₁ : ℝ) (F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) :
    ParabolicC2HolderSpace α E t₀ t₁ F ≃L[ℝ] ParabolicC2HolderSpace α E t₀ t₁ F :=
  ContinuousLinearEquiv.equivOfInverse
    (parabolicC2HolderSpace_compCLM α E t₀ t₁ F (L : E →L[ℝ] E))
    (parabolicC2HolderSpace_compCLM α E t₀ t₁ F (L.symm : E →L[ℝ] E))
    (fun u => parabolicC2HolderSpace_compFun_cancel _ _ (fun x => L.apply_symm_apply x) u)
    (fun u => parabolicC2HolderSpace_compFun_cancel _ _ (fun x => L.symm_apply_apply x) u)

/-- Pointwise value formula for `parabolicC2HolderSpace_compLinearEquiv`. -/
@[simp] theorem parabolicC2HolderSpace_compLinearEquiv_apply {α : ℝ≥0} {E : Type*}
    {t₀ t₁ : ℝ} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] E)
    (u : ParabolicC2HolderSpace α E t₀ t₁ F) (p : ParabolicSlab E t₀ t₁) :
    parabolicC2HolderSpace_compLinearEquiv α E t₀ t₁ F L u p = u ⟨L p.space, p.time⟩ :=
  rfl

/-- Norm bound for spatial linear precomposition on `ParabolicC2HolderSpace`:
`‖compLinearEquiv α E t₀ t₁ F L u‖ ≤`
`(1 + ‖L‖ + ‖L‖ ^ 2) * max 1 (‖L‖ ^ α) * ‖u‖`. -/
theorem norm_parabolicC2HolderSpace_compLinearEquiv_le {α : ℝ≥0} {E : Type*} {t₀ t₁ : ℝ}
    {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ‖parabolicC2HolderSpace_compLinearEquiv α E t₀ t₁ F L u‖ ≤
      (1 + ‖(L : E →L[ℝ] E)‖ + ‖(L : E →L[ℝ] E)‖ ^ 2) *
        max 1 (‖(L : E →L[ℝ] E)‖ ^ (α : ℝ)) * ‖u‖ :=
  norm_parabolicC2HolderSpace_compLM_le (L : E →L[ℝ] E) u

end SpatialPullbacks

section SPDSchauder

private lemma parabolicHolderSpace_compLinearEquiv_symm {α : ℝ≥0} {E F : Type*}
    {t₀ t₁ : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E ≃L[ℝ] E) (u : ParabolicHolderSpace α E t₀ t₁ F) :
    (parabolicHolderSpace_compLinearEquiv α E t₀ t₁ F L).symm u =
      parabolicHolderSpace_compLinearEquiv α E t₀ t₁ F L.symm u := rfl

private lemma ckHolderSpace_compLinearEquiv_symm {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (g : CkHolderSpace 2 α E F) :
    (ckHolderSpace_compLinearEquiv α E F L).symm g =
      ckHolderSpace_compLinearEquiv α E F L.symm g := rfl

private lemma parabolicC2HolderSpace_compLinearEquiv_symm {α : ℝ≥0} {E F : Type*}
    {t₀ t₁ : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E ≃L[ℝ] E) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    (parabolicC2HolderSpace_compLinearEquiv α E t₀ t₁ F L).symm u =
      parabolicC2HolderSpace_compLinearEquiv α E t₀ t₁ F L.symm u := rfl

private lemma eigenvalue_bounds_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsymm : A.IsSymm) {lam Lam : ℝ}
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp))
    (hup : ∀ ξ : EuclideanSpace ℝ (Fin n),
      dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hAsymm
    ∀ k : Fin n, lam ≤ hAh.eigenvalues k ∧ hAh.eigenvalues k ≤ Lam := by
  intro hAh k
  let b := hAh.eigenvectorBasis
  have hdot : dotProduct ⇑(b k) (A *ᵥ ⇑(b k)) = hAh.eigenvalues k := by
    rw [hAh.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
    have hbb : dotProduct (b k).ofLp (b k).ofLp = 1 := by
      have hi := EuclideanSpace.inner_eq_star_dotProduct (b k) (b k)
      rw [b.inner_eq_one k] at hi; simpa using hi.symm
    change hAh.eigenvalues k * dotProduct (b k).ofLp (b k).ofLp = _; rw [hbb, mul_one]
  have h1 := hlow (b k); have h2 := hup (b k)
  change lam * ‖b k‖ ^ 2 ≤ dotProduct ⇑(b k) (A *ᵥ ⇑(b k)) at h1
  change dotProduct ⇑(b k) (A *ᵥ ⇑(b k)) ≤ Lam * ‖b k‖ ^ 2 at h2
  rw [b.orthonormal.1 k, one_pow, mul_one, hdot] at h1 h2; exact ⟨h1, h2⟩

private lemma exists_upper_bound_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsymm : A.IsSymm) :
    ∃ Lam : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2 := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hAsymm
  let b := hAh.eigenvectorBasis; let μ := hAh.eigenvalues
  refine ⟨∑ k : Fin n, |μ k|, fun ξ => ?_⟩
  have hrep : ξ = ∑ k : Fin n, b.repr ξ k • b k := (b.sum_repr ξ).symm
  have hof : ξ.ofLp = ∑ k : Fin n, b.repr ξ k • ⇑(b k) := by
    simpa using congrArg WithLp.ofLp hrep
  have hAξ : A *ᵥ ξ.ofLp = ∑ k : Fin n, (μ k * b.repr ξ k) • ⇑(b k) := by
    rw [hof, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mulVec_smul, hAh.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
  have hdot : dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) = ∑ k : Fin n, μ k * (b.repr ξ k) ^ 2 := by
    rw [hAξ, hof, dotProduct_sum]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      μ k * b.repr ξ k * ∑ j : Fin n, b.repr ξ j * dotProduct ⇑(b j) ⇑(b k)
          = μ k * b.repr ξ k * ∑ j : Fin n, b.repr ξ j * (if k = j then 1 else 0) := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            have hi := EuclideanSpace.inner_eq_star_dotProduct (b k) (b j)
            rw [b.inner_eq_ite k j] at hi; congr 1; simpa using hi.symm
      _ = μ k * (b.repr ξ k) ^ 2 := by simp; ring
  have hnorm : ‖ξ‖ ^ 2 = ∑ k : Fin n, (b.repr ξ k) ^ 2 := by
    rw [← b.repr.norm_map ξ, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hdot, hnorm]
  calc
    ∑ k : Fin n, μ k * (b.repr ξ k) ^ 2 ≤ ∑ k : Fin n, |μ k| * (b.repr ξ k) ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ ∑ k : Fin n, (∑ i : Fin n, |μ i|) * (b.repr ξ k) ^ 2 := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => |μ i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
    _ = (∑ i : Fin n, |μ i|) * ∑ k : Fin n, (b.repr ξ k) ^ 2 := by rw [Finset.mul_sum]

private structure SPDSqrtData (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (lam Lam : ℝ) where
  equiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  opNorm_le : ‖(equiv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
    Real.sqrt (max Lam 0)
  symm_opNorm_le : ‖(equiv.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n))‖ ≤ (Real.sqrt lam)⁻¹
  intertwine_op : ∀ {α : ℝ≥0} {t₀ t₁ : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ),
    constParabolicOp 1 (parabolicC2HolderSpace_compLinearEquiv α
        (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ equiv u) =
      parabolicHolderSpace_compLinearEquiv α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ equiv
        (constParabolicOp A u)

private def buildSPDSqrtData {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm)
    {lam Lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp))
    (hup : ∀ ξ : EuclideanSpace ℝ (Fin n),
      dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2) :
    SPDSqrtData n A lam Lam := by
  let E := EuclideanSpace ℝ (Fin n); let hAh := Matrix.isHermitian_iff_isSymm.mpr hAsymm
  let b := hAh.eigenvectorBasis; let μ := hAh.eigenvalues
  have hmu := eigenvalue_bounds_of_isSymm hAsymm hlow hup
  have hsqrt_pos : ∀ k, 0 < Real.sqrt (μ k) := fun k =>
    Real.sqrt_pos.mpr (lt_of_lt_of_le hlam (hmu k).1)
  let D_lin : E ≃ₗ[ℝ] E :=
    { toFun := fun v => WithLp.toLp 2 fun k => Real.sqrt (μ k) * v k
      invFun := fun v => WithLp.toLp 2 fun k => (Real.sqrt (μ k))⁻¹ * v k
      map_add' := fun u v => by
        ext k; change Real.sqrt (μ k) * (u.ofLp k + v.ofLp k) =
          Real.sqrt (μ k) * u.ofLp k + Real.sqrt (μ k) * v.ofLp k; ring
      map_smul' := fun c v => by
        ext k; change Real.sqrt (μ k) * (c * v.ofLp k) = c * (Real.sqrt (μ k) * v.ofLp k); ring
      left_inv := fun v => by ext k; simp [(hsqrt_pos k).ne']
      right_inv := fun v => by ext k; simp [(hsqrt_pos k).ne'] }
  have hD_to : ∀ v : E, ‖D_lin v‖ ≤ Real.sqrt (max Lam 0) * ‖v‖ := fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (le_max_right Lam 0)]
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
    change (‖Real.sqrt (μ k) * v k‖) ^ 2 ≤ max Lam 0 * ‖v k‖ ^ 2
    rw [norm_mul, Real.norm_of_nonneg (hsqrt_pos k).le, mul_pow,
      Real.sq_sqrt (le_trans hlam.le (hmu k).1)]
    exact mul_le_mul_of_nonneg_right ((hmu k).2.trans (le_max_left Lam 0)) (sq_nonneg _)
  have hD_inv : ∀ v : E, ‖D_lin.symm v‖ ≤ (Real.sqrt lam)⁻¹ * ‖v‖ := fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, inv_pow, Real.sq_sqrt hlam.le]
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
    change (‖(Real.sqrt (μ k))⁻¹ * v k‖) ^ 2 ≤ lam⁻¹ * ‖v k‖ ^ 2
    rw [norm_mul, norm_inv, Real.norm_of_nonneg (hsqrt_pos k).le, mul_pow, inv_pow,
      Real.sq_sqrt (le_trans hlam.le (hmu k).1)]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (lt_of_lt_of_le hlam (hmu k).1) hlam).mpr (hmu k).1) (sq_nonneg _)
  let D : E ≃L[ℝ] E := D_lin.toContinuousLinearEquivOfBounds (Real.sqrt (max Lam 0))
    (Real.sqrt lam)⁻¹ hD_to hD_inv
  let L : E ≃L[ℝ] E :=
    b.repr.toContinuousLinearEquiv.trans (D.trans b.repr.symm.toContinuousLinearEquiv)
  have hL_symm : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y => by
    have hs1 : ⟪L x, y⟫ = ⟪D (b.repr x), b.repr y⟫ := by
      change ⟪b.repr.symm (D (b.repr x)), y⟫ = _
      simpa using (b.repr.inner_map_map (b.repr.symm (D (b.repr x))) y).symm
    have hs2 : ⟪x, L y⟫ = ⟪b.repr x, D (b.repr y)⟫ := by
      change ⟪x, b.repr.symm (D (b.repr y))⟫ = _
      simpa using (b.repr.inner_map_map x (b.repr.symm (D (b.repr y)))).symm
    rw [hs1, hs2, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by
      change b.repr y k * (Real.sqrt (μ k) * b.repr x k) =
        (Real.sqrt (μ k) * b.repr y k) * b.repr x k; ring
  have hL_sq : ∀ x : E, (L (L x)).ofLp = A *ᵥ x.ofLp := fun x => by
    have hbk : ∀ k : Fin n, L (b k) = Real.sqrt (μ k) • b k := fun k => by
      change b.repr.symm (D (b.repr (b k))) = _; rw [b.repr_self k]
      have hDs : D (EuclideanSpace.single k (1 : ℝ)) =
          Real.sqrt (μ k) • EuclideanSpace.single k (1 : ℝ) := by
        ext j; change (Real.sqrt (μ j) * (EuclideanSpace.single k (1 : ℝ)) j) = _
        simp only [EuclideanSpace.single, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs with hj <;> [subst hj; skip] <;> [ring; simp]
      rw [hDs, map_smul, b.repr_symm_single k]
    have hbk2 : ∀ k : Fin n, (L (L (b k))).ofLp = A *ᵥ ⇑(b k) := fun k => by
      rw [hbk k, map_smul, hbk k, smul_smul, Real.mul_self_sqrt (le_trans hlam.le (hmu k).1),
        WithLp.ofLp_smul, ← hAh.mulVec_eigenvectorBasis k]
    have hrep := (b.sum_repr x).symm; conv_lhs => rw [hrep, map_sum, map_sum]
    rw [show x.ofLp = ∑ k : Fin n, b.repr x k • ⇑(b k) from by
        simpa using congrArg WithLp.ofLp hrep, Matrix.mulVec_sum, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, hbk2 k]
  have hsum_A : ∀ H : E →L[ℝ] E →L[ℝ] ℝ,
      ∑ k : Fin n, H (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single k 1)) =
      ∑ i : Fin n, ∑ j : Fin n,
        A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun H => by
    have hbilin : ∀ k : Fin n, H (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single k 1)) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((L (EuclideanSpace.single k 1)) i * (L (EuclideanSpace.single k 1)) j) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun k => by
      let v := L (EuclideanSpace.single k 1)
      have h2 : ∀ w : E, H w v = ∑ j : Fin n, v j * H w (EuclideanSpace.single j 1) :=
        fun w => by
        conv_lhs => rw [euclideanSpace_eq_sum_single v]
        simp only [map_sum, map_smul, smul_eq_mul]
      have h1 : H v v = ∑ i : Fin n, v i * H (EuclideanSpace.single i 1) v := by
        simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using
          congrArg (fun w => H w v) (euclideanSpace_eq_sum_single v)
      rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hbilin]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; congr 1
    have hinner : ∀ v : E, ∀ m : Fin n, ⟪v, EuclideanSpace.single m (1 : ℝ)⟫ = v m :=
      fun v m => by rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    have hcomm : ∀ a b : Fin n, (L (EuclideanSpace.single a 1)) b =
        (L (EuclideanSpace.single b 1)) a := fun a b => by
      rw [← hinner (L (EuclideanSpace.single a 1)) b, hL_symm, real_inner_comm,
        hinner (L (EuclideanSpace.single b 1)) a]
    calc ∑ k : Fin n, (L (EuclideanSpace.single k 1)) i * (L (EuclideanSpace.single k 1)) j
        = ∑ k : Fin n, (L (EuclideanSpace.single i 1)) k * (L (EuclideanSpace.single j 1)) k :=
          Finset.sum_congr rfl fun k _ => by rw [hcomm k i, hcomm k j]
      _ = ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ => by rw [Real.inner_apply, mul_comm]
      _ = (L (L (EuclideanSpace.single j 1))) i := by
          rw [hL_symm, real_inner_comm]; exact hinner _ i
      _ = A i j := by
          rw [congrFun (hL_sq _) i, Matrix.mulVec, dotProduct]; simp [EuclideanSpace.single]
  refine ⟨L, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_,
    fun u => holderSpace_ext fun p => ?_⟩
  · change ‖b.repr.symm (D (b.repr x))‖ ≤ _
    rw [b.repr.symm.norm_map]; exact (hD_to (b.repr x)).trans_eq (by rw [b.repr.norm_map])
  · change ‖b.repr.symm (D.symm (b.repr x))‖ ≤ _
    rw [b.repr.symm.norm_map]; exact (hD_inv (b.repr x)).trans_eq (by rw [b.repr.norm_map])
  · rw [constParabolicOp_one_apply, parabolicHolderSpace_compLinearEquiv_apply,
      constParabolicOp_apply]
    exact congrArg₂ (· - ·) rfl ((Finset.sum_congr rfl fun _ _ => rfl).trans
      (hsum_A (u.hess ⟨L p.space, p.time⟩)))

private lemma traceAt_compLinearEquiv {α : ℝ≥0} {E F : Type*} {t₀ t₁ : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (t : Icc t₀ t₁) (u : ParabolicC2HolderSpace α E t₀ t₁ F) :
    ParabolicC2HolderSpace.traceAt t (parabolicC2HolderSpace_compLinearEquiv α E t₀ t₁ F L u) =
      ckHolderSpace_compLinearEquiv α E F L (ParabolicC2HolderSpace.traceAt t u) :=
  CkHolderSpace.ext fun _ => rfl

/-- **Schauder a priori estimate for constant-coefficient uniformly parabolic equations:**
for `0 < α < 1`, ellipticity bounds `0 < lam`, `Lam`, and `T_max`, there exists `C ≥ 0`
depending only on `n`, `α`, `lam`, `Lam`, and `T_max` such that every symmetric `A` with
`lam ‖ξ‖² ≤ ξᵀ A ξ ≤ Lam ‖ξ‖²` and every
`u : ParabolicC2HolderSpace α E t₀ t₁ ℝ` (`t₀ < t₁`, `t₁ - t₀ ≤ T_max`) obeys
`‖u‖ ≤ C * (‖constParabolicOp A u‖ + ‖traceAt t₀ u‖)`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §§2.3.1, 2.3.3. -/
theorem constParabolic_schauder_apriori {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) (T_max : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
        ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.IsSymm →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp)) →
          (∀ ξ : EuclideanSpace ℝ (Fin n),
            dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) ≤ Lam * ‖ξ‖ ^ 2) →
          ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
            ‖u‖ ≤ C * (‖constParabolicOp A u‖ +
              ‖ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u‖) := by
  obtain ⟨C₀, hC₀, hap0⟩ := heat_parabolicC2Holder_apriori (n := n) hα0 hα1 T_max
  let r_inv := (Real.sqrt lam)⁻¹; let R := Real.sqrt (max Lam 0)
  let K_symm : ℝ := (1 + r_inv + r_inv ^ 2) * max 1 (r_inv ^ (α : ℝ))
  let K_f : ℝ := max 1 (R ^ (α : ℝ)); let K_g : ℝ := 1 + R + R ^ 2 + R ^ 2 * R ^ (α : ℝ)
  let C : ℝ := K_symm * C₀ * max K_f K_g
  refine ⟨C, by positivity, fun {t₀ t₁} ht hTmax {A} hAsymm hlow hup u => ?_⟩
  let S := buildSPDSqrtData hAsymm hlam hlow hup; let L := S.equiv
  let t₀Icc : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.mpr ht.le⟩
  let v := parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ L u
  have hu_norm : ‖u‖ ≤ K_symm * ‖v‖ := by
    have hu_eq : u = parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ L.symm v := by
      rw [← parabolicC2HolderSpace_compLinearEquiv_symm]
      exact ((parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ L).symm_apply_apply u).symm
    rw [hu_eq]; refine (norm_parabolicC2HolderSpace_compLinearEquiv_le L.symm v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have hs :
        ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ r_inv :=
      S.symm_opNorm_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    exact mul_le_mul (by linarith)
      (max_le_max le_rfl (Real.rpow_le_rpow (norm_nonneg _) hs α.coe_nonneg))
      (by positivity) (by positivity)
  have hf_norm : ‖constParabolicOp 1 v‖ ≤ K_f * ‖constParabolicOp A u‖ := by
    rw [S.intertwine_op u]; exact (norm_parabolicHolderSpace_compLinearEquiv_le L _).trans
      (mul_le_mul_of_nonneg_right (max_le_max le_rfl
        (Real.rpow_le_rpow (norm_nonneg _) S.opNorm_le α.coe_nonneg)) (norm_nonneg _))
  have hg_norm : ‖ParabolicC2HolderSpace.traceAt t₀Icc v‖ ≤
      K_g * ‖ParabolicC2HolderSpace.traceAt t₀Icc u‖ := by
    rw [traceAt_compLinearEquiv L t₀Icc u]
    refine (norm_ckHolderSpace_compLinearEquiv_le L _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hL : ‖(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ R := S.opNorm_le
    have hL2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hm := mul_le_mul hL2 (Real.rpow_le_rpow (norm_nonneg _) hL α.coe_nonneg)
      (by positivity) (sq_nonneg R)
    dsimp only [K_g]; linarith
  refine (hu_norm.trans (mul_le_mul_of_nonneg_left (hap0 ht hTmax v) (by positivity))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (hf_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hg_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))) hC₀)
    (by positivity)).trans_eq (by dsimp only [C]; ring)

/-- **Existence and uniqueness for the constant-coefficient uniformly parabolic Cauchy problem:**
for `0 < α < 1`, `t₀ < t₁`, symmetric `A : Matrix (Fin n) (Fin n) ℝ` with
`lam ‖ξ‖² ≤ ξᵀ A ξ` (`lam > 0`), `f : ParabolicHolderSpace α E t₀ t₁ ℝ`, and
`g : CkHolderSpace 2 α E ℝ`, there is a unique `u : ParabolicC2HolderSpace α E t₀ t₁ ℝ`
solving `constParabolicOp A u = f` and `traceAt t₀ u = g`.
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §§2.3.1, 2.3.3. -/
theorem constParabolic_cauchy_existsUnique {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm)
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp))
    (f : ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃! u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ,
      constParabolicOp A u = f ∧
      ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u = g := by
  obtain ⟨Lam, hup⟩ := exists_upper_bound_of_isSymm hAsymm
  let S := buildSPDSqrtData hAsymm hlam hlow hup
  let t₀Icc : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.mpr ht.le⟩
  obtain ⟨C, -, hex⟩ := heat_parabolicC2Holder_exists_estimate (n := n) hα0 hα1 (t₁ - t₀)
  obtain ⟨v, hv_pde, hv_init, -⟩ := hex ht le_rfl
    (parabolicHolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv f)
    (ckHolderSpace_compLinearEquiv α _ ℝ S.equiv g)
  let u := parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv.symm v
  have hv_eq : parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv u = v := by
    dsimp only [u]; rw [← parabolicC2HolderSpace_compLinearEquiv_symm]
    exact (parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv).apply_symm_apply v
  refine ⟨u, ⟨?_, ?_⟩, fun w ⟨hw_pde, hw_init⟩ => ?_⟩
  · exact (parabolicHolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv).injective
      (by rw [← S.intertwine_op u, hv_eq, hv_pde])
  · exact (ckHolderSpace_compLinearEquiv α _ ℝ S.equiv).injective
      (by rw [← traceAt_compLinearEquiv S.equiv t₀Icc u, hv_eq, hv_init])
  · exact (parabolicC2HolderSpace_compLinearEquiv α _ t₀ t₁ ℝ S.equiv).injective (by
      rw [hv_eq]
      exact heat_parabolicC2Holder_unique ht
        (by rw [S.intertwine_op w, hw_pde, ← hv_pde])
        (by rw [traceAt_compLinearEquiv S.equiv t₀Icc w, hw_init, ← hv_init]))

/-- Topological linear isomorphism `u ↦ (constParabolicOp A u, traceAt t₀ u)` from
`ParabolicC2HolderSpace α E t₀ t₁ ℝ` onto
`ParabolicHolderSpace α E t₀ t₁ ℝ × CkHolderSpace 2 α E ℝ`
for constant symmetric uniformly positive definite `A` (`0 < α < 1`, `t₀ < t₁`).
Source: `Lad` Ch. IV (no local PDF); `evansPartialDifferentialEquations2010` §§2.3.1, 2.3.3. -/
def constParabolicOpEquiv {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm)
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ ≃L[ℝ]
      ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ :=
  let t₀Icc : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.mpr ht.le⟩
  let Φ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ →L[ℝ]
      ParabolicHolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ :=
    (constParabolicOp A).prod (ParabolicC2HolderSpace.traceAt t₀Icc)
  have hbij : Function.Bijective Φ := ⟨fun u₁ u₂ heq => by
      obtain ⟨u, _, huniq⟩ := constParabolic_cauchy_existsUnique hα0 hα1 ht hAsymm hlam hlow
        (constParabolicOp A u₁) (ParabolicC2HolderSpace.traceAt t₀Icc u₁)
      exact (huniq u₁ ⟨rfl, rfl⟩).trans
        (huniq u₂ ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩).symm,
    fun y => let ⟨u, h, _⟩ :=
        constParabolic_cauchy_existsUnique hα0 hα1 ht hAsymm hlam hlow y.1 y.2
      ⟨u, Prod.ext h.1 h.2⟩⟩
  let e_lin := LinearEquiv.ofBijective Φ.toLinearMap hbij
  let Lam_ex := (exists_upper_bound_of_isSymm hAsymm).choose
  let hup := (exists_upper_bound_of_isSymm hAsymm).choose_spec
  let hap := constParabolic_schauder_apriori (n := n) hα0 hα1 hlam (Lam := Lam_ex) (t₁ - t₀)
  e_lin.toContinuousLinearEquivOfBounds ‖Φ‖ (2 * hap.choose)
    (fun u => Φ.le_opNorm u) fun y => by
      have heq : Φ (e_lin.symm y) = y := e_lin.apply_symm_apply y
      have h1 := hap.choose_spec.2 ht le_rfl hAsymm hlow hup (e_lin.symm y)
      rw [show constParabolicOp A (e_lin.symm y) = y.1 from congrArg Prod.fst heq,
        show ParabolicC2HolderSpace.traceAt t₀Icc (e_lin.symm y) = y.2 from
          congrArg Prod.snd heq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (by linarith [norm_fst_le y, norm_snd_le y] : ‖y.1‖ + ‖y.2‖ ≤ 2 * ‖y‖)
        hap.choose_spec.1).trans_eq (by ring))

/-- Action of `constParabolicOpEquiv` on `u`. -/
@[simp] theorem constParabolicOpEquiv_apply {n : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm)
    {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (A *ᵥ ξ.ofLp))
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) t₀ t₁ ℝ) :
    constParabolicOpEquiv hα0 hα1 ht hAsymm hlam hlow u =
      (constParabolicOp A u, ParabolicC2HolderSpace.traceAt ⟨t₀, left_mem_Icc.mpr ht.le⟩ u) :=
  rfl

end SPDSchauder

end PDEBase.Parabolic
