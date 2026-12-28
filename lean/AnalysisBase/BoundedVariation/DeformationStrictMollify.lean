/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.DeformationCutoff
import AnalysisBase.BoundedVariation.DeformationC1Field

/-!
# Mollifying vector fields: small `L¹` errors with a common kernel

The scalar mollification lemmas of `SmoothVariationLemmas` choose the kernel from the function
being mollified. A strict approximation of a vector field needs one kernel for all components,
since the test tensors are mollified with the same kernel and must stay symmetric. This file
proves the vector-valued versions.

* `DeformationStrict.small_l1`: for an integrable field `w` there is a radius `δ` such that every
  kernel supported in the ball of radius `δ` moves `w` by at most `ε` in `L¹`.
* `DeformationStrict.l1_and_uniform`: one kernel controlling an `L¹` error and a uniform error.
* `DeformationStrict.partition_choice`: kernels, one for each cutoff of a partition, with
  summable errors that are small against the cutoff's gradient.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.DeformationStrict

variable {d : ℕ}

/-- **Vector mollification is `L¹`-small for small kernels.** -/
theorem small_l1 {w : E d → E d} (hw : Integrable w volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ContDiffBump (0 : E d), η.rOut < δ →
      (∫⁻ x : E d,
        ‖((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ) ≤
        ENNReal.ofReal ε := by
  have hw_mem : MemLp w 1 volume := memLp_one_iff_integrable.mpr hw
  let subMap : C(E d, C(E d, E d)) :=
    (ContinuousMap.mk (fun p : E d × E d => p.2 - p.1)
      (continuous_snd.sub continuous_fst)).curry
  let shiftLp : E d → Lp (E d) 1 (volume : Measure (E d)) := fun y =>
    Lp.compMeasurePreserving (subMap y) (measurePreserving_sub_right volume y) (hw_mem.toLp w)
  have h_cont : Continuous shiftLp :=
    continuous_const.compMeasurePreservingLp subMap.continuous
      (fun y => measurePreserving_sub_right volume y) ENNReal.one_ne_top
  have h_zero : shiftLp 0 = hw_mem.toLp w := by
    ext1
    refine (Lp.coeFn_compMeasurePreserving (hw_mem.toLp w)
      (measurePreserving_sub_right volume 0)).trans ?_
    filter_upwards with x
    change (hw_mem.toLp w) (x - 0) = (hw_mem.toLp w) x
    rw [sub_zero]
  have h_nhds : {y : E d | dist (shiftLp y) (hw_mem.toLp w) < ε} ∈ 𝓝 (0 : E d) := by
    have ht := h_cont.tendsto 0
    rw [h_zero] at ht
    exact ht (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  refine ⟨δ, hδ_pos, fun η hη => ?_⟩
  set w' : E d → E d := hw.aestronglyMeasurable.mk w
  have hw'_meas : Measurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw'_ae : w =ᵐ[volume] w' := hw.aestronglyMeasurable.ae_eq_mk
  have hw'_int : Integrable w' volume := hw.congr hw'_ae
  set φN : E d → ℝ := η.normed volume
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hptwise (x : E d) :
      ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ ≤
        ∫⁻ y : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ := by
    have hint1 : Integrable (fun y => φN y • w' (x - y)) volume :=
      hφN_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφN_cont
        hw'_int.locallyIntegrable x
    have hint2 : Integrable (fun y => φN y • w' x) volume :=
      η.integrable_normed.smul_const _
    have hsub : ((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x =
        ∫ y : E d, φN y • (w' (x - y) - w' x) := by
      have hRHS : (∫ y : E d, φN y • (w' (x - y) - w' x)) =
          (∫ y : E d, φN y • w' (x - y)) - ∫ y : E d, φN y • w' x := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun y => by simp [smul_sub])
      have hconst : (∫ y : E d, φN y • w' x) = w' x := by
        rw [integral_smul_const, show φN = η.normed volume from rfl, η.integral_normed, one_smul]
      rw [hRHS, convolution_def, hconst]
      rfl
    rw [hsub]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_smul, Real.enorm_eq_ofReal (η.nonneg_normed y)]
  have hg_meas : Measurable
      (fun p : E d × E d => ENNReal.ofReal (φN p.2) * ‖w' (p.1 - p.2) - w' p.1‖ₑ) :=
    ((ENNReal.measurable_ofReal.comp hφN_cont.measurable).comp measurable_snd).mul
      (((hw'_meas.comp (measurable_fst.sub measurable_snd)).sub
        (hw'_meas.comp measurable_fst)).enorm)
  have h_bd_y (y : E d) :
      ENNReal.ofReal (φN y) * (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) ≤
        ENNReal.ofReal (φN y) * ENNReal.ofReal ε := by
    by_cases hy : y ∈ Metric.ball (0 : E d) η.rOut
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hy_δ : y ∈ Metric.ball (0 : E d) δ := by
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        exact hy.trans hη
      have h_dist : dist (shiftLp y) (hw_mem.toLp w) < ε := hδ_sub hy_δ
      have h_ae_diff :
          ⇑(shiftLp y - hw_mem.toLp w) =ᵐ[volume] fun x => w' (x - y) - w' x := by
        have h_sh : ⇑(shiftLp y) =ᵐ[volume] fun x => w' (x - y) :=
          (Lp.coeFn_compMeasurePreserving (hw_mem.toLp w)
            (measurePreserving_sub_right volume y)).trans
            ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
              (hw_mem.coeFn_toLp.trans hw'_ae))
        filter_upwards [Lp.coeFn_sub (shiftLp y) (hw_mem.toLp w), h_sh,
          hw_mem.coeFn_toLp.trans hw'_ae] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have h_eq_l : (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) =
          eLpNorm ⇑(shiftLp y - hw_mem.toLp w) 1 volume := by
        have h_eq1 : (∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ) =
            eLpNorm (fun x => w' (x - y) - w' x) 1 volume :=
          (eLpNorm_one_eq_lintegral_enorm
            ((hw'_meas.comp (measurable_id.sub_const y)).sub hw'_meas).aestronglyMeasurable).symm
        rw [h_eq1, eLpNorm_congr_ae h_ae_diff.symm]
      rw [h_eq_l, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal h_dist.le
    · have hφN_zero : φN y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support φN := hne
        rw [η.support_normed_eq] at hmem
        exact hy hmem
      simp [hφN_zero]
  have hconv_eq :
      (φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) =
        (φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (ae_eq_refl φN) hw'_ae
  have h_ae_lhs :
      (fun x : E d => ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x) - w x‖ₑ) =ᵐ[volume]
        (fun x : E d => ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ) := by
    filter_upwards [hw'_ae] with x hx
    rw [hconv_eq, hx]
  have hint_one : (∫⁻ y : E d, ENNReal.ofReal (φN y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
      (Eventually.of_forall η.nonneg_normed), η.integral_normed, ENNReal.ofReal_one]
  rw [lintegral_congr_ae h_ae_lhs]
  calc (∫⁻ x : E d, ‖((φN ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w') x) - w' x‖ₑ)
      ≤ ∫⁻ x : E d, ∫⁻ y : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ :=
        lintegral_mono hptwise
    _ = ∫⁻ y : E d, ∫⁻ x : E d, ENNReal.ofReal (φN y) * ‖w' (x - y) - w' x‖ₑ := by
        rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    _ = ∫⁻ y : E d, ENNReal.ofReal (φN y) * ∫⁻ x : E d, ‖w' (x - y) - w' x‖ₑ := by
        refine lintegral_congr fun y => lintegral_const_mul _ ?_
        exact ((hw'_meas.comp (measurable_id.sub_const y)).sub hw'_meas).enorm
    _ ≤ ∫⁻ y : E d, ENNReal.ofReal (φN y) * ENNReal.ofReal ε :=
        lintegral_mono h_bd_y
    _ = (∫⁻ y : E d, ENNReal.ofReal (φN y)) * ENNReal.ofReal ε :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hφN_cont.measurable)
    _ = ENNReal.ofReal ε := by rw [hint_one, one_mul]

/-- A single small kernel controls an `L¹` error of a field and a uniform error of a function. -/
theorem l1_and_uniform {u : E d → E d} {ζ : E d → ℝ}
    (hu : Integrable u volume) (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ContDiffBump (0 : E d), η.rOut < r ∧
      (∫⁻ x, ‖((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x‖ₑ)
        ≤ ENNReal.ofReal ε ∧
      ∀ x, dist (((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) x)
        (ζ x) ≤ δ := by
  obtain ⟨s, hs, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hζc.uniformContinuous_of_continuous hζ) δ hδ
  obtain ⟨δ', hδ', hsm⟩ := small_l1 hu hε
  set R : ℝ := min (min r s) δ' / 2 with hR
  have hR_pos : 0 < R := by positivity
  let η : ContDiffBump (0 : E d) :=
    { rIn := R / 2
      rOut := R
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hRr : R < r := by
    have := min_le_left (min r s) δ'
    have := min_le_left r s
    simp only [hR]; linarith [lt_min (lt_min hr hs) hδ']
  have hRs : R < s := by
    have := min_le_left (min r s) δ'
    have := min_le_right r s
    simp only [hR]; linarith [lt_min (lt_min hr hs) hδ']
  have hRδ : R < δ' := by
    have := min_le_right (min r s) δ'
    simp only [hR]; linarith [lt_min (lt_min hr hs) hδ']
  refine ⟨η, hRr, hsm η hRδ, fun x => ?_⟩
  exact η.dist_normed_convolution_le hζ.aestronglyMeasurable fun y hy =>
    (hclose ((mem_ball.mp hy).trans hRs)).le

/-- A radius depending only on the cutoff keeps every averaged function supported in the cutoff's
support inside the domain. -/
theorem support_radius {Ω : Set (E d)} (hΩ : IsOpen Ω) {ζ : E d → ℝ}
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ContDiffBump (0 : E d), η.rOut < r →
      ∀ g : E d → ℝ, tsupport g ⊆ tsupport ζ →
        tsupport (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ Ω := by
  obtain ⟨r, hr, hrΩ⟩ := hζc.isCompact.exists_cthickening_subset_open hΩ hζΩ
  refine ⟨r, hr, fun η hη g hg => ?_⟩
  refine Subset.trans (b := cthickening r (tsupport ζ)) ?_ hrΩ
  apply closure_minimal ?_ isClosed_cthickening
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    Set.mem_add.mp (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  have hyζ : y ∈ tsupport ζ := hg (subset_tsupport _ hy)
  have hzη : z ∈ closedBall (0 : E d) η.rOut := by
    rw [← η.tsupport_normed_eq (μ := volume)]
    exact subset_tsupport _ hz
  apply mem_cthickening_of_dist_le (y + z) y r (tsupport ζ) hyζ
  simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using
    (mem_closedBall.mp hzη).trans hη.le

/-- Choose kernels with summable errors, small against each cutoff's gradient. -/
theorem partition_choice {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → E d} (hu : Integrable u volume) {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζΩ : ∀ i, tsupport (ζ i) ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℕ → ContDiffBump (0 : E d)) (q M : ℕ → ℝ),
      (∀ i, 0 < q i) ∧ HasSum q ε ∧
      (∑' i, ENNReal.ofReal (q i)) = ENNReal.ofReal ε ∧
      (∀ i, 0 ≤ M i ∧ ∀ x, √(∑ j, coordDeriv (ζ i) j x ^ 2) ≤ M i) ∧
      (∀ i (g : E d → ℝ), tsupport g ⊆ tsupport (ζ i) →
        tsupport ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ Ω) ∧
      (∀ i x, dist
        (((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ i) x)
        (ζ i x) ≤ q i) ∧
      ∀ i, (∫⁻ x, ‖((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] u) x - u x‖ₑ) ≤ ENNReal.ofReal (q i / (M i + 1)) ∧
        (∫⁻ x, ‖((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] u) x - u x‖ₑ) ≤ ENNReal.ofReal (q i) := by
  have hG (i : ℕ) : Continuous (fun x => √(∑ j, coordDeriv (ζ i) j x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      (continuous_coordDeriv_of_contDiff (hζ i) j).pow 2)
  have hGc (i : ℕ) : HasCompactSupport (fun x => √(∑ j, coordDeriv (ζ i) j x ^ 2)) :=
    HasCompactSupport.of_support_subset_isCompact (hζc i).isCompact fun x hx => by
      by_contra h
      apply hx
      simp [coordDeriv_eq_zero_of_notMem_tsupport h]
  choose M hM using fun i => (hGc i).exists_bound_of_continuous (hG i)
  have hMnonneg (i : ℕ) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  have hden (i : ℕ) : 0 < M i + 1 := by linarith [hMnonneg i]
  let q (i : ℕ) : ℝ := ε / 2 / 2 ^ i
  have hq (i : ℕ) : 0 < q i := by dsimp [q]; positivity
  have hqsum : HasSum q ε := hasSum_geometric_two' ε
  have hqsumE : (∑' i, ENNReal.ofReal (q i)) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hq i).le) hqsum.summable,
      hqsum.tsum_eq]
  choose r hr hs using fun i => support_radius hΩ (hζc i) (hζΩ i)
  choose η hηr hηL hηuniform using fun i =>
    l1_and_uniform hu (hζ i).continuous (hζc i) (hr i)
      (div_pos (hq i) (hden i)) (hq i)
  refine ⟨η, q, M, hq, hqsum, hqsumE,
    fun i => ⟨hMnonneg i, fun x => (le_abs_self _).trans (hM i x)⟩,
    fun i g hg => hs i (η i) (hηr i) g hg, hηuniform, fun i => ⟨hηL i, ?_⟩⟩
  refine (hηL i).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ (hden i)).mpr
  nlinarith [mul_nonneg (hq i).le (hMnonneg i)]

end AnalysisBase.BoundedVariation.DeformationStrict
