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
# The finite pairing identity for a mollified partition, one coordinate at a time

For a scalar function `u`, cutoffs `ζᵢ` with locally finite sum one, mollifiers `ηᵢ` and a
`C¹` function `f` with compact support, the pairing of `Σᵢ ζᵢ (ηᵢ ⋆ u)` with `∂ⱼ f` equals the
pairing of `u` with `∂ⱼ Σᵢ ηᵢ ⋆ (ζᵢ f)`, up to the cutoff errors `(ηᵢ ⋆ u - u) ∂ⱼζᵢ f`.
This is the coordinate form of the divergence identity used for `BV` in `SmoothVariation`.

* `DeformationStrict.coordDeriv_convolution`: `∂ⱼ (η ⋆ g) = η ⋆ ∂ⱼ g`.
* `DeformationStrict.single_pairing`: the identity for one cutoff.
* `DeformationStrict.finite_pairing`: the identity for a finite partition, in which the terms
  `u ∂ⱼζᵢ f` cancel.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.DeformationStrict

open SmoothVariationLemmas

variable {d : ℕ}

theorem hasCompactSupport_coordDeriv {f : E d → ℝ} (hc : HasCompactSupport f) (j : Fin d) :
    HasCompactSupport (coordDeriv f j) :=
  HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => by
    by_contra h
    exact hx (coordDeriv_eq_zero_of_notMem_tsupport h j)

theorem integrable_mul_cont {u f : E d → ℝ} (hu : Integrable u volume) (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable (fun x => u x * f x) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  exact hu.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hM)

/-- The coordinate derivative of a mollification is the mollification of the derivative. -/
theorem coordDeriv_convolution {g : E d → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (η : ContDiffBump (0 : E d)) (b : Fin d) (x : E d) :
    coordDeriv (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) b x =
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] coordDeriv g b) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let T : (E d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
  have hder := (hgc.hasFDerivAt_convolution_right (μ := volume) L
    η.integrable_normed.locallyIntegrable hg x).fderiv
  have hint := (hgc.fderiv ℝ).convolutionExists_right (μ := volume) (L.precompR (E d))
    η.integrable_normed.locallyIntegrable (hg.continuous_fderiv (by simp)) x
  have hscale (a : ℝ) (A : E d →L[ℝ] ℝ) : (L.precompR (E d)) a A = a • A := by
    ext z
    rfl
  change T (fderiv ℝ (η.normed volume ⋆[L, volume] g) x) = _
  rw [hder, convolution_def, ← T.integral_comp_comm hint, convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  rw [hscale, map_smul]
  rfl

/-- The pairing identity for one cutoff. -/
theorem single_pairing {u ζ f : E d → ℝ} (hu : Integrable u volume) (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (η : ContDiffBump (0 : E d)) (b : Fin d) :
    (∫ x, ζ x * (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x *
        coordDeriv f b x) =
      (∫ x, u x * coordDeriv (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => ζ y * f y)) b x) -
      ∫ x, (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x *
        (coordDeriv ζ b x * f x) := by
  let w := η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hw : Integrable w volume :=
    η.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu
  have hg : ContDiff ℝ 1 (fun y => ζ y * f y) := hζ.mul hf
  have hgc : HasCompactSupport (fun y => ζ y * f y) := hζc.mul_right
  have hA : Integrable (fun x => w x * (ζ x * coordDeriv f b x)) :=
    integrable_mul_cont hw (hζ.continuous.mul (continuous_coordDeriv_of_contDiff hf b))
      (hasCompactSupport_coordDeriv hfc b).mul_left
  have hB : Integrable (fun x => w x * (coordDeriv ζ b x * f x)) :=
    integrable_mul_cont hw ((continuous_coordDeriv_of_contDiff hζ b).mul hf.continuous)
      (hfc.mul_left)
  have hadj := mollify_adjoint hu (continuous_coordDeriv_of_contDiff hg b)
    (hasCompactSupport_coordDeriv hgc b) η
  simp_rw [← coordDeriv_convolution hg hgc η b] at hadj
  change (∫ x, w x * coordDeriv (fun y => ζ y * f y) b x) = _ at hadj
  simp_rw [coordDeriv_cutoff_mul hζ hf b, mul_add] at hadj
  change (∫ x, w x * (ζ x * coordDeriv f b x) + w x * (f x * coordDeriv ζ b x)) = _ at hadj
  rw [integral_add hA (hB.congr (Eventually.of_forall fun x => by dsimp only; ring))] at hadj
  rw [← hadj]
  have : (∫ x, w x * (coordDeriv ζ b x * f x)) = ∫ x, w x * (f x * coordDeriv ζ b x) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  rw [this, add_sub_cancel_right]
  apply integral_congr_ae
  filter_upwards with x
  change ζ x * w x * coordDeriv f b x = w x * (ζ x * coordDeriv f b x)
  ring

theorem coordDeriv_sum {N : ℕ} {F : ℕ → E d → ℝ} (hF : ∀ i, ContDiff ℝ 1 (F i)) (b : Fin d)
    (x : E d) :
    coordDeriv (fun y => ∑ i ∈ Finset.range N, F i y) b x =
      ∑ i ∈ Finset.range N, coordDeriv (F i) b x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun i _ => (hF i).differentiable (by simp) x)]
  simp

/-- The cutoff derivatives cancel on a function supported where the partition sums to one. -/
theorem sum_coordDeriv_mul_eq_zero {N : ℕ} {ζ : ℕ → E d → ℝ} (hζ : ∀ i, ContDiff ℝ 1 (ζ i))
    {f : E d → ℝ}
    (hN : ∀ᶠ y in 𝓝ˢ (tsupport f), (∑ i ∈ Finset.range N, ζ i y) = 1) (b : Fin d) (x : E d) :
    (∑ i ∈ Finset.range N, coordDeriv (ζ i) b x * f x) = 0 := by
  have hN' : ∀ᶠ y in 𝓝ˢ (tsupport (fun y => f y • (EuclideanSpace.single b (1 : ℝ) : E d))),
      (∑ i ∈ Finset.range N, ζ i y) = 1 :=
    Filter.Eventually.filter_mono (nhdsSet_mono (tsupport_smul_subset_left _ _)) hN
  have h := partition_derivative_cancellation hζ hN' x
  simp only [map_smul, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by simp [coordDeriv, mul_comm]

/-- The finite pairing identity, including the cancellation of the cutoff derivatives. -/
theorem finite_pairing {N : ℕ} {u : E d → ℝ} (hu : Integrable u volume) {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, ContDiff ℝ 1 (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (η : ℕ → ContDiffBump (0 : E d)) (b : Fin d)
    (hN : ∀ᶠ y in 𝓝ˢ (tsupport f),
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1) :
    (∫ x, (∑ᶠ i, ζ i x * ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) *
        coordDeriv f b x) =
      (∫ x, u x * coordDeriv (fun y => ∑ i ∈ Finset.range N,
        ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun z => ζ i z * f z)) y) b x) -
      ∑ i ∈ Finset.range N, ∫ x,
        (((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x) *
          (coordDeriv (ζ i) b x * f x) := by
  classical
  let w := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let F := fun i => (η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun z => ζ i z * f z)
  let D := fun i x => coordDeriv (ζ i) b x * f x
  have hw (i : ℕ) : Integrable (w i) volume :=
    (η i).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu
  have hg (i : ℕ) : ContDiff ℝ 1 (fun z => ζ i z * f z) := (hζ i).mul hf
  have hgc (i : ℕ) : HasCompactSupport (fun z => ζ i z * f z) := (hζc i).mul_right
  have hF (i : ℕ) : ContDiff ℝ 1 (F i) :=
    (hgc i).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (η i).integrable_normed.locallyIntegrable (hg i)
  have hFc (i : ℕ) : HasCompactSupport (F i) :=
    (η i).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hgc i)
  have hD (i : ℕ) : Continuous (D i) :=
    (continuous_coordDeriv_of_contDiff (hζ i) b).mul hf.continuous
  have hDc (i : ℕ) : HasCompactSupport (D i) := hfc.mul_left
  have hA (i : ℕ) : Integrable (fun x => ζ i x * w i x * coordDeriv f b x) :=
    (integrable_mul_cont (hw i)
      ((hζ i).continuous.mul (continuous_coordDeriv_of_contDiff hf b))
      (hasCompactSupport_coordDeriv hfc b).mul_left).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hB (i : ℕ) : Integrable (fun x => u x * coordDeriv (F i) b x) :=
    integrable_mul_cont hu (continuous_coordDeriv_of_contDiff (hF i) b)
      (hasCompactSupport_coordDeriv (hFc i) b)
  have hWD (i : ℕ) : Integrable (fun x => w i x * D i x) :=
    integrable_mul_cont (hw i) (hD i) (hDc i)
  have hUD (i : ℕ) : Integrable (fun x => u x * D i x) :=
    integrable_mul_cont hu (hD i) (hDc i)
  have hcancel : (∑ i ∈ Finset.range N, ∫ x, u x * D i x) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hUD i)]
    have hz (x : E d) : (∑ i ∈ Finset.range N, u x * D i x) = 0 := by
      rw [← Finset.mul_sum]
      have he := sum_coordDeriv_mul_eq_zero hζ (hN.mono fun _ hy => hy.2) b x
      change (∑ i ∈ Finset.range N, D i x) = 0 at he
      rw [he, mul_zero]
    simp_rw [hz, integral_zero]
  have herr : (∑ i ∈ Finset.range N, ∫ x, (w i x - u x) * D i x) =
      ∑ i ∈ Finset.range N, ∫ x, w i x * D i x := by
    simp_rw [sub_mul, integral_sub (hWD _) (hUD _)]
    rw [Finset.sum_sub_distrib, hcancel, sub_zero]
  change (∫ x, (∑ᶠ i, ζ i x * w i x) * coordDeriv f b x) =
    (∫ x, u x * coordDeriv (fun y => ∑ i ∈ Finset.range N, F i y) b x) -
      ∑ i ∈ Finset.range N, ∫ x, (w i x - u x) * D i x
  rw [herr]
  calc
    (∫ x, (∑ᶠ i, ζ i x * w i x) * coordDeriv f b x) =
        ∫ x, ∑ i ∈ Finset.range N, ζ i x * w i x * coordDeriv f b x := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← Finset.sum_mul]
          by_cases hx : x ∈ tsupport f
          · have hy := (eventually_nhdsSet_iff_forall.mp hN x hx).self_of_nhds
            congr 1
            apply finsum_eq_sum_of_support_subset
            intro i hi
            by_contra hn
            have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
            exact hi (by simp [hy.1 i hiN])
          · simp [coordDeriv_eq_zero_of_notMem_tsupport hx b]
    _ = ∑ i ∈ Finset.range N, ((∫ x, u x * coordDeriv (F i) b x) - ∫ x, w i x * D i x) := by
          rw [integral_finsetSum _ (fun i _ => hA i)]
          exact Finset.sum_congr rfl fun i _ =>
            single_pairing hu (hζ i) (hζc i) hf hfc (η i) b
    _ = (∫ x, u x * coordDeriv (fun y => ∑ i ∈ Finset.range N, F i y) b x) -
        ∑ i ∈ Finset.range N, ∫ x, w i x * D i x := by
          rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => hB i)]
          simp_rw [coordDeriv_sum hF, Finset.mul_sum]

end AnalysisBase.BoundedVariation.DeformationStrict
