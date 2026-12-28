/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MollifierSequence

/-!
# Lipschitz Functions and Essentially Bounded Weak Derivatives

We establish the characterization of Lipschitz and locally Lipschitz functions on `ℝⁿ` in terms
of essentially bounded weak partial derivatives (Evans and Gariepy, *Measure Theory and Fine
Properties of Functions*, §4.2.3, Theorem 4.5; Evans, *Partial Differential Equations*, §5.8.2,
Theorem 4):

* `AnalysisBase.Sobolev.lipschitz_weak_gradient`: an `L`-Lipschitz function on `ℝⁿ` is almost
  everywhere differentiable, locally integrable, and its classical gradient is locally integrable,
  bounded by `L` almost everywhere in Euclidean norm, and serves as its weak gradient.
* `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz`: conversely, if a locally integrable
  function on `ℝⁿ` has a locally integrable weak gradient bounded by `L` almost everywhere in
  Euclidean norm, then it agrees almost everywhere with an `L`-Lipschitz function.
* `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`: on an open set
  `U ⊆ ℝⁿ`, a function agrees almost everywhere on `U` with a locally Lipschitz function on `U`
  if and only if it is locally integrable on `U` with a locally essentially bounded weak gradient.
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure Metric ContinuousLinearMap
open scoped Topology NNReal Convolution

namespace AnalysisBase.Sobolev

private lemma euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma norm_weakGradVec_le_opNorm {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin n => D (EuclideanSpace.single i 1))‖ ≤ ‖D‖ := by
  set w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n => D (EuclideanSpace.single i 1))
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact norm_nonneg D
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
  have hsq : ‖w‖ ^ 2 = D w := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    conv_rhs => rw [euclidean_eq_sum_single w, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, sq]
  have hle : ‖w‖ * ‖w‖ ≤ ‖D‖ * ‖w‖ := by
    calc
      ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
      _ = D w := hsq
      _ ≤ ‖D w‖ := le_abs_self (D w)
      _ ≤ ‖D‖ * ‖w‖ := D.le_opNorm w
  exact le_of_mul_le_mul_right hle hw_pos

private lemma locallyIntegrable_toLp_of_forall {n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i : Fin n, LocallyIntegrable (f i) volume) :
    LocallyIntegrable (fun x => WithLp.toLp 2 (fun i : Fin n => f i x)) volume := by
  have heq : (fun x => WithLp.toLp 2 (fun i : Fin n => f i x)) =
      fun x => ∑ i : Fin n, f i x • EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    simp [Pi.single_apply]
  rw [heq]
  refine locallyIntegrable_finsetSum Finset.univ fun i _ x => ?_
  exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ))).integrableAtFilter_comp (hf i x)

/-- **Evans–Gariepy, Theorem 4.5 (first half); Evans, §5.8.2, Theorem 4**:
An `L`-Lipschitz function `u : ℝⁿ → ℝ` is almost everywhere differentiable and locally
integrable, and its almost-everywhere classical gradient is locally integrable, bounded by `L`
almost everywhere in Euclidean norm, and is the weak gradient of `u`. -/
theorem lipschitz_weak_gradient {n : ℕ} {L : ℝ≥0} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith L u) :
    (∀ᵐ x ∂volume, DifferentiableAt ℝ u x) ∧
    LocallyIntegrable u volume ∧
    LocallyIntegrable
      (fun x => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u x (EuclideanSpace.single i 1)))
      volume ∧
    (∀ᵐ x ∂volume,
      ‖WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u x (EuclideanSpace.single i 1))‖ ≤ (L : ℝ)) ∧
    ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
          -∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x := by
  have hae : ∀ᵐ x ∂volume, DifferentiableAt ℝ u x := hu.ae_differentiableAt
  have hloc_coord : ∀ i : Fin n,
      LocallyIntegrable (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) volume := by
    intro i
    refine (hu.locallyIntegrable_lineDeriv (EuclideanSpace.single i 1)).congr ?_
    filter_upwards [hae] with x hx
    exact hx.lineDeriv_eq_fderiv
  refine ⟨hae, hu.continuous.locallyIntegrable, locallyIntegrable_toLp_of_forall hloc_coord,
    ?_, ?_⟩
  · refine ae_of_all volume fun x => ?_
    exact (norm_weakGradVec_le_opNorm (fderiv ℝ u x)).trans (norm_fderiv_le_of_lipschitz ℝ hu)
  · intro i φ hφ_diff hφ_comp
    obtain ⟨D, hφ_lip⟩ : ∃ D, LipschitzWith D φ :=
      ContDiff.lipschitzWith_of_hasCompactSupport hφ_comp hφ_diff one_ne_zero
    have hibp := hu.integral_lineDeriv_mul_eq (μ := volume) hφ_lip hφ_comp
      (EuclideanSpace.single i 1)
    have h1 : ∫ x, lineDeriv ℝ u x (EuclideanSpace.single i 1) * φ x =
        ∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx.lineDeriv_eq_fderiv]
    have h2 : ∫ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * u x =
        -∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      have hφ_d : ∀ x, DifferentiableAt ℝ φ x :=
        fun x => (hφ_diff.differentiable one_ne_zero).differentiableAt
      calc
        ∫ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * u x
          = ∫ x, -(u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
            refine integral_congr_ae (ae_of_all volume fun x => ?_)
            dsimp only
            rw [(hφ_d x).lineDeriv_eq_fderiv, map_neg]
            ring
        _ = -∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := integral_neg _
    linarith

private lemma contDiff_normed_sub {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun z => b.normed volume (x₀ - z)) :=
  b.contDiff_normed.comp (contDiff_const.sub contDiff_id)

private lemma tsupport_normed_sub_subset {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    tsupport (fun z => b.normed volume (x₀ - z)) ⊆ closedBall x₀ b.rOut := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  have hz' : x₀ - z ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq, mem_ball_zero_iff] at hz'
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact hz'.le

private lemma hasCompactSupport_normed_sub {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun z => b.normed volume (x₀ - z)) :=
  (isCompact_closedBall x₀ b.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_normed_sub_subset b x₀)

private lemma fderiv_normed_sub_apply {n : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (x₀ y v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => b.normed volume (x₀ - z)) y v =
      -fderiv ℝ (b.normed volume) (x₀ - y) v := by
  have h1 : HasFDerivAt (b.normed volume) (fderiv ℝ (b.normed volume) (x₀ - y)) (x₀ - y) :=
    ((b.contDiff_normed (n := 1)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun z => x₀ - z)
      (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_const x₀ y).sub (hasFDerivAt_id y)
  have h3 : HasFDerivAt (fun z => b.normed volume (x₀ - z))
      ((fderiv ℝ (b.normed volume) (x₀ - y)).comp
        (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
    h1.comp y h2
  rw [h3.fderiv]
  simp

private lemma fderiv_mollified_apply_single {n : ℕ}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu' : LocallyIntegrable u' volume)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hweak : ∫ y, u' y *
        fderiv ℝ (fun z => b.normed volume (x₀ - z)) y (EuclideanSpace.single i 1) =
      -∫ y, g y i * b.normed volume (x₀ - y)) :
    fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] u') x₀ (EuclideanSpace.single i 1) =
      ∫ y, g y i * b.normed volume (x₀ - y) := by
  have hconv : (b.normed volume ⋆[lsmul ℝ ℝ, volume] u') =
      (u' ⋆[(lsmul ℝ ℝ).flip, volume] b.normed volume) := by
    rw [convolution_flip]
  have hfderiv : HasFDerivAt (b.normed volume ⋆[lsmul ℝ ℝ, volume] u')
      ((u' ⋆[((lsmul ℝ ℝ).flip).precompR (EuclideanSpace ℝ (Fin n)), volume]
        fderiv ℝ (b.normed volume)) x₀) x₀ := by
    rw [hconv]
    exact b.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip
      hu' b.contDiff_normed x₀
  rw [hfderiv.fderiv, convolution_precompR_apply (lsmul ℝ ℝ).flip hu'
    (b.hasCompactSupport_normed.fderiv ℝ) (b.contDiff_normed.continuous_fderiv one_ne_zero)
    x₀ (EuclideanSpace.single i 1)]
  simp only [convolution_def, flip_apply, lsmul_apply, smul_eq_mul]
  have hsub : (fun t => fderiv ℝ (b.normed volume) (x₀ - t) (EuclideanSpace.single i 1) * u' t) =
      fun t => -(u' t *
        fderiv ℝ (fun z => b.normed volume (x₀ - z)) t (EuclideanSpace.single i 1)) := by
    ext t
    rw [fderiv_normed_sub_apply]
    ring
  rw [hsub, integral_neg, hweak, neg_neg]

private lemma integrable_coord_mul_normed_sub {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hgK : IntegrableOn g K volume)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hx₀K : closedBall x₀ b.rOut ⊆ K) (i : Fin n) :
    Integrable (fun y => g y i * b.normed volume (x₀ - y)) volume := by
  have hgB : IntegrableOn g (closedBall x₀ b.rOut) volume := hgK.mono_set hx₀K
  have hgiB : IntegrableOn (fun y => g y i) (closedBall x₀ b.rOut) volume :=
    ContinuousLinearMap.integrable_comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      hgB
  have hcont : Continuous (fun y => b.normed volume (x₀ - y)) :=
    b.continuous_normed.comp (continuous_const.sub continuous_id)
  have hintB : IntegrableOn (fun y => g y i * b.normed volume (x₀ - y))
      (closedBall x₀ b.rOut) volume :=
    hgiB.mul_continuousOn hcont.continuousOn (isCompact_closedBall x₀ b.rOut)
  rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall x₀ b.rOut)]
  · exact hintB
  · intro y hy
    rw [Function.mem_support] at hy
    have hy' : y ∈ Function.support (fun z => b.normed volume (x₀ - z)) :=
      right_ne_zero_of_mul hy
    exact tsupport_normed_sub_subset b x₀ (subset_tsupport _ hy')

private lemma norm_fderiv_mollified_le {n : ℕ} {L : ℝ≥0}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hu' : LocallyIntegrable u' volume)
    (hK : MeasurableSet K)
    (hgK : IntegrableOn g K volume)
    (hbdd : ∀ᵐ y ∂volume.restrict K, ‖g y‖ ≤ (L : ℝ))
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hx₀K : closedBall x₀ b.rOut ⊆ K)
    (hweak : ∀ i : Fin n,
      ∫ y, u' y * fderiv ℝ (fun z => b.normed volume (x₀ - z)) y (EuclideanSpace.single i 1) =
        -∫ y, g y i * b.normed volume (x₀ - y)) :
    ‖fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] u') x₀‖ ≤ (L : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg L) fun v => ?_
  set D := fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] u') x₀
  have hDv : D v = ∫ y, inner ℝ (g y) v * b.normed volume (x₀ - y) := by
    conv_lhs => rw [euclidean_eq_sum_single v, _root_.map_sum]
    have hsum : (∑ i : Fin n, D (v i • EuclideanSpace.single i 1)) =
        ∑ i : Fin n, ∫ y, v i * (g y i * b.normed volume (x₀ - y)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.map_smul, smul_eq_mul, fderiv_mollified_apply_single hu' b x₀ i (hweak i),
        ← integral_const_mul]
    rw [hsum, ← integral_finsetSum Finset.univ (fun i _ =>
      (integrable_coord_mul_normed_sub hgK b x₀ hx₀K i).const_mul (v i))]
    refine integral_congr_ae (ae_of_all volume fun y => ?_)
    dsimp only
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]
  rw [hDv]
  have h_ae_bound : ∀ᵐ y ∂volume,
      ‖inner ℝ (g y) v * b.normed volume (x₀ - y)‖ ≤
        ((L : ℝ) * ‖v‖) * b.normed volume (x₀ - y) := by
    have hbdd' : ∀ᵐ y ∂volume, y ∈ K → ‖g y‖ ≤ (L : ℝ) :=
      (ae_restrict_iff' hK).mp hbdd
    filter_upwards [hbdd'] with y hy
    have hnonneg : 0 ≤ b.normed volume (x₀ - y) := b.nonneg_normed (x₀ - y)
    by_cases hsupp : y ∈ Function.support (fun z => b.normed volume (x₀ - z))
    · have hyK : y ∈ K := hx₀K (tsupport_normed_sub_subset b x₀ (subset_tsupport _ hsupp))
      rw [norm_mul, Real.norm_of_nonneg hnonneg]
      refine mul_le_mul_of_nonneg_right ?_ hnonneg
      exact (norm_inner_le_norm (g y) v).trans (mul_le_mul_of_nonneg_right (hy hyK) (norm_nonneg v))
    · rw [Function.notMem_support] at hsupp
      simp [hsupp]
  have hint_rhs : Integrable (fun y => ((L : ℝ) * ‖v‖) * b.normed volume (x₀ - y)) volume := by
    have h1 : Integrable (fun y => b.normed volume (x₀ - y)) volume :=
      b.integrable_normed.comp_sub_left x₀
    exact h1.const_mul ((L : ℝ) * ‖v‖)
  have hint_int : ∫ y, b.normed volume (x₀ - y) = 1 := by
    rw [integral_sub_left_eq_self _ volume x₀]
    exact b.integral_normed
  calc
    ‖∫ y, inner ℝ (g y) v * b.normed volume (x₀ - y)‖
      ≤ ∫ y, ((L : ℝ) * ‖v‖) * b.normed volume (x₀ - y) :=
        norm_integral_le_of_norm_le hint_rhs h_ae_bound
    _ = ((L : ℝ) * ‖v‖) * ∫ y, b.normed volume (x₀ - y) := integral_const_mul _ _
    _ = (L : ℝ) * ‖v‖ := by rw [hint_int, mul_one]

private noncomputable abbrev stdBump (n : ℕ) (k : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  AnalysisBase.Lp.mollifierBump (EuclideanSpace ℝ (Fin n)) k

private lemma stdBump_rOut (n : ℕ) (k : ℕ) :
    (stdBump n k).rOut = 1 / ((k : ℝ) + 1) := rfl

private lemma stdBump_rOut_le_two_rIn (n : ℕ) (k : ℕ) :
    (stdBump n k).rOut ≤ 2 * (stdBump n k).rIn := by
  dsimp [stdBump, AnalysisBase.Lp.mollifierBump]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact le_of_eq (by field_simp [hk.ne'])

private lemma tendsto_stdBump_rOut (n : ℕ) :
    Tendsto (fun k => (stdBump n k).rOut) atTop (𝓝 0) := by
  simp only [stdBump_rOut]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Evans–Gariepy, Theorem 4.5 (second half); Evans, §5.8.2, Theorem 4**:
If `u : ℝⁿ → ℝ` is locally integrable with locally integrable weak gradient `g : ℝⁿ → ℝⁿ`
satisfying `‖g x‖ ≤ L` almost everywhere (in Euclidean norm), then `u` agrees almost
everywhere with an `L`-Lipschitz function `v : ℝⁿ → ℝ`. -/
theorem bounded_weak_gradient_lipschitz {n : ℕ} {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hbdd : ∀ᵐ x ∂volume, ‖g x‖ ≤ (L : ℝ))
    (hweak : ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith L v ∧ u =ᵐ[volume] v := by
  let u_moll : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k => (stdBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] u
  have h_lip_moll : ∀ k : ℕ, LipschitzWith L (u_moll k) := by
    intro k
    have hdiff : Differentiable ℝ (u_moll k) := by
      have hcd : ContDiff ℝ 1 (u_moll k) :=
        (stdBump n k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          (stdBump n k).contDiff_normed hu
      exact hcd.differentiable one_ne_zero
    refine lipschitzWith_of_nnnorm_fderiv_le hdiff fun x₀ => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact norm_fderiv_mollified_le hu isClosed_closedBall.measurableSet
      (hg.integrableOn_isCompact (isCompact_closedBall x₀ (stdBump n k).rOut))
      (ae_restrict_of_ae hbdd) (stdBump n k) x₀ Subset.rfl fun i =>
        hweak i _ (contDiff_normed_sub (stdBump n k) x₀)
          (hasCompactSupport_normed_sub (stdBump n k) x₀)
  have hae_conv : ∀ᵐ x ∂volume, Tendsto (fun k => u_moll k x) atTop (𝓝 (u x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (tendsto_stdBump_rOut n)
      (Eventually.of_forall (stdBump_rOut_le_two_rIn n)) hu
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Tendsto (fun k => u_moll k x) atTop (𝓝 (u x))}
  have hS_lip : LipschitzOnWith L u S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    exact le_of_tendsto (Filter.Tendsto.dist hx hy)
      (Eventually.of_forall fun k => (h_lip_moll k).dist_le_mul x y)
  obtain ⟨v, hv_lip, huv_S⟩ := hS_lip.extend_real
  refine ⟨v, hv_lip, ?_⟩
  filter_upwards [hae_conv] with x hx
  exact huv_S hx

private lemma ae_restrict_of_forall_ball {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ x ∈ U, ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball x r), p y) :
    ∀ᵐ x ∂volume.restrict U, p x := by
  rw [ae_restrict_iff' hU.measurableSet, eventually_iff, mem_ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin n) | x ∈ U → p x}ᶜ = U ∩ {x | ¬p x} := by
    ext x
    simp [not_imp]
  rw [hset]
  refine measure_null_of_locally_null (U ∩ {x | ¬p x}) fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := h x hx.1
  rw [ae_restrict_iff' isOpen_ball.measurableSet, eventually_iff, mem_ae_iff] at hball
  have hball' : volume (ball x r ∩ {y | ¬p y}) = 0 := by
    convert hball using 2
    ext y
    simp [not_imp]
  refine ⟨(U ∩ {y | ¬p y}) ∩ ball x r,
    inter_mem_nhdsWithin (U ∩ {y | ¬p y}) (ball_mem_nhds x hr), ?_⟩
  have hsub : (U ∩ {y | ¬p y}) ∩ ball x r ⊆ ball x r ∩ {y | ¬p y} :=
    fun y hy => ⟨hy.2, hy.1.2⟩
  exact measure_mono_null hsub hball'

private lemma mollified_eq_on_ball_of_indicator {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (hb : b.rOut < r) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball x₁ r) :
    (b.normed volume ⋆[lsmul ℝ ℝ, volume] u) x₀ =
      (b.normed volume ⋆[lsmul ℝ ℝ, volume] (closedBall x₁ (2 * r)).indicator u) x₀ := by
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  congr 1 with t
  by_cases ht : t ∈ Function.support (b.normed volume)
  · rw [b.support_normed_eq, mem_ball_zero_iff] at ht
    have hmem : x₀ - t ∈ closedBall x₁ (2 * r) := by
      rw [mem_closedBall, dist_eq_norm]
      have hx₀' : ‖x₀ - x₁‖ < r := by simpa [mem_ball, dist_eq_norm] using hx₀
      calc
        ‖x₀ - t - x₁‖ = ‖(x₀ - x₁) - t‖ := by abel_nf
        _ ≤ ‖x₀ - x₁‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ r + r := by linarith
        _ = 2 * r := by ring
    rw [indicator_of_mem hmem]
  · rw [Function.notMem_support] at ht
    simp [ht]

private lemma cauchySeq_of_eventually_lipschitzOnWith_of_ae_tendsto {n : ℕ}
    {L : ℝ≥0} {u_moll : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hlip : ∀ᶠ k in atTop, LipschitzOnWith L (u_moll k) (ball x₁ r))
    (hae : ∀ᵐ y ∂volume.restrict (ball x₁ r),
      Tendsto (fun k => u_moll k y) atTop (𝓝 (u y)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball x₁ r) :
    CauchySeq (fun k => u_moll k x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  let δ : ℝ := min (δ₁ / 2) (ε / (4 * ((L : ℝ) + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hδ₁_pos) ?_
    positivity
  have hδ_sub : ball x δ ⊆ ball x₁ r :=
    (ball_subset_ball ((min_le_left _ _).trans (half_le_self hδ₁_pos.le))).trans hδ₁_sub
  have h_ae_ball : ∀ᵐ y ∂volume.restrict (ball x δ),
      Tendsto (fun k => u_moll k y) atTop (𝓝 (u y)) :=
    hae.filter_mono (ae_mono (Measure.restrict_mono hδ_sub le_rfl))
  have hpos_meas : (volume.restrict (ball x δ)) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_ball_pos volume x hδ_pos).ne'
  have h_nonempty : (ball x δ ∩ {y | Tendsto (fun k => u_moll k y) atTop (𝓝 (u y))}).Nonempty := by
    have : (ae (volume.restrict (ball x δ))).NeBot :=
      ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hpos_meas)
    have hae' : ∀ᵐ y ∂volume.restrict (ball x δ),
        y ∈ ball x δ ∧ Tendsto (fun k => u_moll k y) atTop (𝓝 (u y)) :=
      (ae_restrict_mem isOpen_ball.measurableSet).and h_ae_ball
    exact Filter.nonempty_of_mem hae'
  obtain ⟨y, hy_ball, hy_tend⟩ := h_nonempty
  have hy_B : y ∈ ball x₁ r := hδ_sub hy_ball
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hy_tend.cauchySeq (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hlip
  refine ⟨max N₁ N₂, fun m hm k hk => ?_⟩
  have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hm₂ : N₂ ≤ m := (le_max_right _ _).trans hm
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  have hdist_xy : dist x y < δ := by simpa [mem_ball, dist_comm] using hy_ball
  have hL_δ : (L : ℝ) * dist x y < ε / 3 := by
    have h1 : (L : ℝ) * dist x y ≤ (L : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hdist_xy.le (NNReal.coe_nonneg L)
    have h2 : δ ≤ ε / (4 * ((L : ℝ) + 1)) := min_le_right _ _
    have h3 : (L : ℝ) * (ε / (4 * ((L : ℝ) + 1))) < ε / 3 := by
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hL_le : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
      calc
        (L : ℝ) * (ε / (4 * ((L : ℝ) + 1)))
          ≤ ((L : ℝ) + 1) * (ε / (4 * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hL_le (by positivity)
        _ = ε / 4 := by
          field_simp [hL1.ne']
        _ < ε / 3 := by linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))).trans_lt h3
  calc
    dist (u_moll m x) (u_moll k x)
      ≤ dist (u_moll m x) (u_moll m y) + dist (u_moll m y) (u_moll k y) +
          dist (u_moll k y) (u_moll k x) := dist_triangle4 _ _ _ _
    _ ≤ (L : ℝ) * dist x y + dist (u_moll m y) (u_moll k y) + (L : ℝ) * dist y x := by
      gcongr
      · exact (hN₂ m hm₂).dist_le_mul x hx y hy_B
      · exact (hN₂ k hk₂).dist_le_mul y hy_B x hx
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [dist_comm y x]
      linarith [hN₁ m hm₁ k hk₁]
    _ = ε := by ring

/-- **Evans–Gariepy, Theorem 4.5 (local form); Evans, §5.8.2, Remark after Theorem 4**:
On an open set `U ⊆ ℝⁿ`, a function `u : ℝⁿ → ℝ` agrees almost everywhere on `U` with a
function locally Lipschitz on `U` if and only if `u` is locally integrable on `U` and admits a
weak gradient `g` on `U` that is locally integrable and locally essentially bounded on `U`. -/
theorem local_lipschitz_iff_local_bounded_weak_gradient {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LocallyLipschitzOn U v ∧ u =ᵐ[volume.restrict U] v) ↔
    LocallyIntegrableOn u U volume ∧
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        LocallyIntegrableOn g U volume ∧
        (∀ K ⊆ U, IsCompact K → ∃ L : ℝ≥0, ∀ᵐ x ∂volume.restrict K, ‖g x‖ ≤ (L : ℝ)) ∧
        ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
            ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x := by
  constructor
  · rintro ⟨v, hv_lip, huv⟩
    have hv_loc : LocallyIntegrableOn v U volume :=
      hv_lip.continuousOn.locallyIntegrableOn hU.measurableSet
    have hu_loc : LocallyIntegrableOn u U volume := hv_loc.congr huv.symm
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ v x (EuclideanSpace.single i 1))
    have h_ext : ∀ K ⊆ U, IsCompact K →
        ∃ (L : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ),
          LipschitzWith L w ∧ EqOn v w K ∧ ∀ x ∈ K, fderiv ℝ v x = fderiv ℝ w x := by
      intro K hKU hK
      obtain ⟨K', hK'_comp, hKK'_int, hK'U⟩ := exists_compact_between hK hU hKU
      obtain ⟨L, hv_K'⟩ := (hv_lip.mono hK'U).exists_lipschitzOnWith_of_compact hK'_comp
      obtain ⟨w, hw_lip, hvw_K'⟩ := hv_K'.extend_real
      refine ⟨L, w, hw_lip, hvw_K'.mono (hKK'_int.trans interior_subset), fun x hx => ?_⟩
      have h_nhds : v =ᶠ[𝓝 x] w :=
        Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds (hKK'_int hx))
          (fun y hy => hvw_K' (interior_subset hy))
      exact h_nhds.fderiv_eq
    refine ⟨hu_loc, g, ?_, ?_, ?_⟩
    · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK
      obtain ⟨L, w, hw_lip, -, hvw_deriv⟩ := h_ext K hKU hK
      have hw_grad := (lipschitz_weak_gradient hw_lip).2.2.1.integrableOn_isCompact hK
      refine hw_grad.congr_fun (fun x hx => ?_) hK.measurableSet
      dsimp [g]
      congr 1 with i
      rw [hvw_deriv x hx]
    · intro K hKU hK
      obtain ⟨L, w, hw_lip, -, hvw_deriv⟩ := h_ext K hKU hK
      refine ⟨L, (ae_restrict_iff' hK.measurableSet).mpr (ae_of_all volume fun x hx => ?_)⟩
      have hgx : g x =
          WithLp.toLp 2 (fun i : Fin n => fderiv ℝ w x (EuclideanSpace.single i 1)) := by
        dsimp [g]
        congr 1 with i
        rw [hvw_deriv x hx]
      rw [hgx]
      exact (norm_weakGradVec_le_opNorm (fderiv ℝ w x)).trans (norm_fderiv_le_of_lipschitz ℝ hw_lip)
    · intro i φ hφ_diff hφ_comp hφ_supp
      obtain ⟨L, w, hw_lip, hvw_supp, hvw_deriv⟩ := h_ext (tsupport φ) hφ_supp hφ_comp
      have hw_ibp := (lipschitz_weak_gradient hw_lip).2.2.2.2 i φ hφ_diff hφ_comp
      have h_lhs : ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
          ∫ x, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        have huv' : ∀ᵐ x ∂volume, x ∈ U → u x = v x :=
          (ae_restrict_iff' hU.measurableSet).mp huv
        refine integral_congr_ae ?_
        filter_upwards [huv'] with x hx
        by_cases hx_supp : x ∈ tsupport φ
        · rw [hx (hφ_supp hx_supp), hvw_supp hx_supp]
        · have hderiv_zero : fderiv ℝ φ x = 0 :=
            image_eq_zero_of_notMem_tsupport
              (fun h => hx_supp (tsupport_fderiv_subset ℝ h))
          simp [hderiv_zero]
      have h_rhs : ∫ x, fderiv ℝ w x (EuclideanSpace.single i 1) * φ x =
          ∫ x, g x i * φ x := by
        refine integral_congr_ae (ae_of_all volume fun x => ?_)
        by_cases hx_supp : x ∈ tsupport φ
        · dsimp [g]
          rw [hvw_deriv x hx_supp]
        · have hφ_zero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
          simp [hφ_zero]
      rw [h_lhs, hw_ibp, h_rhs]
  · rintro ⟨hu_loc, g, hg_loc, hbdd, hweak⟩
    let u_moll : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun k => (stdBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] u
    let v : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => limUnder atTop (fun k => u_moll k x)
    have h_local : ∀ x₁ ∈ U, ∃ (r : ℝ) (L : ℝ≥0),
        0 < r ∧ closedBall x₁ (2 * r) ⊆ U ∧
        LipschitzOnWith L v (ball x₁ r) ∧
        u =ᵐ[volume.restrict (ball x₁ r)] v := by
      intro x₁ hx₁
      obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU x₁ hx₁
      let r : ℝ := R / 3
      have hr_pos : 0 < r := by positivity
      have hK_sub : closedBall x₁ (2 * r) ⊆ U := by
        refine (closedBall_subset_ball ?_).trans hR_sub
        dsimp only [r]
        linarith
      let K := closedBall x₁ (2 * r)
      have hK_comp : IsCompact K := isCompact_closedBall x₁ (2 * r)
      obtain ⟨L, hL_bdd⟩ := hbdd K hK_sub hK_comp
      let u' := K.indicator u
      have hu'_int : Integrable u' volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (hu_loc.integrableOn_compact_subset hK_sub hK_comp)
      have hu'_loc : LocallyIntegrable u' volume := hu'_int.locallyIntegrable
      have hgK : IntegrableOn g K volume :=
        hg_loc.integrableOn_compact_subset hK_sub hK_comp
      let u'_moll : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun k => (stdBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] u'
      have h_eq_ball : ∀ k : ℕ, (stdBump n k).rOut < r →
          EqOn (u_moll k) (u'_moll k) (ball x₁ r) :=
        fun k hk x₀ hx₀ => mollified_eq_on_ball_of_indicator (stdBump n k) hk hx₀
      have h_ev_rOut : ∀ᶠ k in atTop, (stdBump n k).rOut < r :=
        (tendsto_stdBump_rOut n).eventually (gt_mem_nhds hr_pos)
      have h_lip_k : ∀ᶠ k in atTop, LipschitzOnWith L (u_moll k) (ball x₁ r) := by
        filter_upwards [h_ev_rOut] with k hk
        have h_lip_u' : LipschitzOnWith L (u'_moll k) (ball x₁ r) := by
          have hdiff : Differentiable ℝ (u'_moll k) := by
            have hcd : ContDiff ℝ 1 (u'_moll k) :=
              (stdBump n k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
                (stdBump n k).contDiff_normed hu'_loc
            exact hcd.differentiable one_ne_zero
          refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x₀ _ => hdiff x₀)
            (fun x₀ hx₀ => ?_) (convex_ball x₁ r)
          rw [← NNReal.coe_le_coe, coe_nnnorm]
          have hx₀K : closedBall x₀ (stdBump n k).rOut ⊆ K := by
            intro y hy
            rw [mem_closedBall, dist_eq_norm] at hy ⊢
            have hx₀' : ‖x₀ - x₁‖ < r := by simpa [mem_ball, dist_eq_norm] using hx₀
            calc
              ‖y - x₁‖ = ‖(y - x₀) + (x₀ - x₁)‖ := by abel_nf
              _ ≤ ‖y - x₀‖ + ‖x₀ - x₁‖ := norm_add_le _ _
              _ ≤ (stdBump n k).rOut + r := by linarith
              _ ≤ 2 * r := by linarith
          refine norm_fderiv_mollified_le hu'_loc isClosed_closedBall.measurableSet hgK hL_bdd
            (stdBump n k) x₀ hx₀K fun i => ?_
          let φ := fun z => (stdBump n k).normed volume (x₀ - z)
          have hφ_supp : tsupport φ ⊆ K :=
            (tsupport_normed_sub_subset (stdBump n k) x₀).trans hx₀K
          have h_u'_eq : ∫ y, u' y * fderiv ℝ φ y (EuclideanSpace.single i 1) =
              ∫ y, u y * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
            refine integral_congr_ae (ae_of_all volume fun y => ?_)
            by_cases hy : y ∈ K
            · simp [u', indicator_of_mem hy]
            · have hy_supp : y ∉ tsupport φ := fun h => hy (hφ_supp h)
              have hderiv_zero : fderiv ℝ φ y = 0 :=
                image_eq_zero_of_notMem_tsupport
                  (fun h => hy_supp (tsupport_fderiv_subset ℝ h))
              simp [hderiv_zero]
          rw [h_u'_eq]
          exact hweak i φ (contDiff_normed_sub (stdBump n k) x₀)
            (hasCompactSupport_normed_sub (stdBump n k) x₀) (hφ_supp.trans hK_sub)
        intro x hx y hy
        rw [h_eq_ball k hk hx, h_eq_ball k hk hy]
        exact h_lip_u' hx hy
      have hae_u' : ∀ᵐ x ∂volume, Tendsto (fun k => u'_moll k x) atTop (𝓝 (u' x)) :=
        ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
          (tendsto_stdBump_rOut n)
          (Eventually.of_forall (stdBump_rOut_le_two_rIn n)) hu'_loc
      have hae_ball : ∀ᵐ x ∂volume.restrict (ball x₁ r),
          Tendsto (fun k => u_moll k x) atTop (𝓝 (u x)) := by
        rw [ae_restrict_iff' isOpen_ball.measurableSet]
        filter_upwards [hae_u'] with x hx hx_ball
        have hxK : x ∈ K := by
          rw [mem_closedBall]
          exact (mem_ball.mp hx_ball).le.trans (by linarith)
        have hu'x : u' x = u x := indicator_of_mem hxK u
        rw [← hu'x]
        refine hx.congr' ?_
        filter_upwards [h_ev_rOut] with k hk
        exact (h_eq_ball k hk hx_ball).symm
      have h_tendsto_v : ∀ x ∈ ball x₁ r, Tendsto (fun k => u_moll k x) atTop (𝓝 (v x)) := by
        intro x hx
        have hcauchy := cauchySeq_of_eventually_lipschitzOnWith_of_ae_tendsto h_lip_k hae_ball hx
        obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
        have hvc : v x = c := hc.limUnder_eq
        rwa [hvc]
      have h_lip_v : LipschitzOnWith L v (ball x₁ r) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        refine le_of_tendsto (Filter.Tendsto.dist (h_tendsto_v x hx) (h_tendsto_v y hy)) ?_
        filter_upwards [h_lip_k] with k hk
        exact hk.dist_le_mul x hx y hy
      have huv_ball : u =ᵐ[volume.restrict (ball x₁ r)] v := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_ball] with x hx_ball hx_tend
        exact tendsto_nhds_unique hx_tend (h_tendsto_v x hx_ball)
      exact ⟨r, L, hr_pos, hK_sub, h_lip_v, huv_ball⟩
    refine ⟨v, ?_, ?_⟩
    · intro x₁ hx₁
      obtain ⟨r, L, hr_pos, -, h_lip_v, -⟩ := h_local x₁ hx₁
      exact ⟨L, ball x₁ r, nhdsWithin_le_nhds (ball_mem_nhds x₁ hr_pos), h_lip_v⟩
    · refine ae_restrict_of_forall_ball hU fun x₁ hx₁ => ?_
      obtain ⟨r, _, hr_pos, -, -, huv_ball⟩ := h_local x₁ hx₁
      exact ⟨r, hr_pos, huv_ball⟩

end AnalysisBase.Sobolev
