/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTranslation
import AnalysisBase.BoundedVariation.DeformationKernel
import AnalysisBase.Lp.TranslationContinuity

/-! # The translation estimate for `d ≥ 2`, through a fundamental kernel

Step 3 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`. Let `K` be a fundamental kernel on
`E d` (`IsFundamental K`, from `exists_isFundamental` when `2 ≤ d`). For `ψ` smooth with compact
support put `Wᵢ = K ⋆ ψᵢ` and `Φ = strainTensor W`, so that `∑ⱼ ∂ⱼ Φᵢⱼ = ψᵢ`. The derivatives of
`Φ` are `∂ₐK ⋆ ψ`, so for `‖h‖ ≤ 1` and `x` in `closedBall 0 (R + 2)` they change under translation
by at most `∑ₐ ‖τ_h κₐ - κₐ‖_{L¹}`, where `κₐ` is `∂ₐK` truncated to `closedBall 0 (2R + 5)`.

* `translationModulus K R h`: that sum.
* `tendsto_translationModulus`: it tends to `0` as `h → 0`.
* `translation_le_modulus`: for `v` integrable, vanishing outside `closedBall 0 R`, with
  `|ε(v)|(ℝ^d) < ∞` and `‖h‖ ≤ 1`: `∫ ‖v(· + h) - v‖ ≤ d (d + 2) · translationModulus K R h ·
  |ε(v)|(ℝ^d)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The coordinate derivative `∂ₐK` of a kernel, truncated to `closedBall 0 (2R + 5)`. -/
noncomputable def kernelTrunc (K : E d → ℝ) (R : ℝ) (a : Fin d) : E d → ℝ :=
  (closedBall (0 : E d) (2 * R + 5)).indicator (coordDeriv K a)

theorem IsFundamental.integrable_kernelTrunc {K : E d → ℝ} (hK : IsFundamental K) (R : ℝ)
    (a : Fin d) : Integrable (kernelTrunc K R a) := by
  unfold kernelTrunc
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact (hK.locallyIntegrable_coordDeriv a).integrableOn_isCompact (isCompact_closedBall _ _)

/-- The `L¹` modulus of translation of the truncated kernel gradient, summed over the
coordinates: `∑ₐ ∫ ‖κₐ(z - h) - κₐ(z)‖ dz`. -/
noncomputable def translationModulus (K : E d → ℝ) (R : ℝ) (h : E d) : ℝ :=
  ∑ a, ∫ z, ‖kernelTrunc K R a (z - h) - kernelTrunc K R a z‖

theorem integral_norm_translate_nonneg (f : E d → ℝ) (h : E d) :
    0 ≤ ∫ z, ‖f (z - h) - f z‖ := integral_nonneg fun _ => norm_nonneg _

theorem translationModulus_nonneg (K : E d → ℝ) (R : ℝ) (h : E d) :
    0 ≤ translationModulus K R h :=
  Finset.sum_nonneg fun _ _ => integral_norm_translate_nonneg _ h

/-- Continuity of translation in `L¹`, in the form `∫ ‖f(· - h) - f‖ → 0`. -/
theorem tendsto_integral_norm_translate {f : E d → ℝ} (hf : Integrable f) :
    Tendsto (fun h : E d => ∫ z, ‖f (z - h) - f z‖) (𝓝 0) (𝓝 0) := by
  have h1 := AnalysisBase.Lp.tendsto_eLpNorm_translate_neg (μ := (volume : Measure (E d)))
    le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hf)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [ENNReal.toReal_zero] at h2
  refine h2.congr fun h => ?_
  have hi : Integrable (fun z => f (z - h) - f z) :=
    (hf.comp_sub_right h).sub hf
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm (f := fun z => f (z - h) - f z) hi.aestronglyMeasurable]

theorem IsFundamental.tendsto_translationModulus {K : E d → ℝ} (hK : IsFundamental K) (R : ℝ) :
    Tendsto (translationModulus K R) (𝓝 0) (𝓝 0) := by
  unfold translationModulus
  have : (0 : ℝ) = ∑ _a : Fin d, (0 : ℝ) := by simp
  rw [this]
  exact tendsto_finsetSum _ fun a _ =>
    tendsto_integral_norm_translate (hK.integrable_kernelTrunc R a)

/-- Translation of a coordinate derivative. -/
theorem coordDeriv_comp_sub (f : E d → ℝ) (h : E d) (j : Fin d) (x : E d) :
    coordDeriv (fun y => f (y - h)) j x = coordDeriv f j (x - h) := by
  unfold coordDeriv
  rw [fderiv_comp_sub]

/-- **Entry estimate.** For `ψ` smooth with compact support in `closedBall 0 (R + 2)` and
`|ψ| ≤ 1`, and `‖h‖ ≤ 1`, `‖x‖ ≤ R + 2`: the derivative of `K ⋆ ψ` changes under translation by
`h` by at most `∫ ‖κₐ(z - h) - κₐ(z)‖ dz`. -/
theorem IsFundamental.abs_coordDeriv_conv_sub_le {K : E d → ℝ} (hK : IsFundamental K) {R : ℝ}
    {ψ : E d → ℝ} (hψd : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ x, R + 2 < ‖x‖ → ψ x = 0) (hψ1 : ∀ x, |ψ x| ≤ 1) {h : E d} (hh : ‖h‖ ≤ 1)
    (a : Fin d) {x : E d} (hx : ‖x‖ ≤ R + 2) :
    |coordDeriv (K ⋆ ψ) a (x - h) - coordDeriv (K ⋆ ψ) a x| ≤
      ∫ z, ‖kernelTrunc K R a (z - h) - kernelTrunc K R a z‖ := by
  set k := coordDeriv K a with hk
  have hkl : LocallyIntegrable k := hK.locallyIntegrable_coordDeriv a
  have hcont : ∀ y, Continuous fun z : E d => ψ (y - z) := fun y =>
    hψd.continuous.comp (continuous_const.sub continuous_id)
  have hcs : ∀ y, HasCompactSupport fun z : E d => ψ (y - z) := fun y =>
    hψc.comp_homeomorph (Homeomorph.subLeft y)
  have hI : ∀ y, Integrable (fun z => k z * ψ (y - z)) := fun y => by
    have := hkl.integrable_smul_right_of_hasCompactSupport (hcont y) (hcs y)
    simpa using this
  have hI' : Integrable (fun z => k (z - h) * ψ (x - z)) := by
    have := (hI (x - h)).comp_sub_right h
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [sub_sub_sub_cancel_right]
  rw [hK.coordDeriv_conv hψd hψc, hK.coordDeriv_conv hψd hψc]
  have hshift : ∫ z, k z * ψ (x - h - z) = ∫ z, k (z - h) * ψ (x - z) := by
    have := integral_add_right_eq_self (μ := volume) (fun z => k (z - h) * ψ (x - z)) h
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [add_sub_cancel_right]
    rw [sub_add_eq_sub_sub, sub_right_comm]
  rw [hshift, ← integral_sub hI' (hI x)]
  have hpt : ∀ z, (k (z - h) * ψ (x - z) - k z * ψ (x - z)) =
      (kernelTrunc K R a (z - h) - kernelTrunc K R a z) * ψ (x - z) := fun z => by
    by_cases hz : ψ (x - z) = 0
    · simp [hz]
    · have hxz : ‖x - z‖ ≤ R + 2 := by
        by_contra hc
        exact hz (hψ0 _ (not_le.1 hc))
      have h1 : ‖z‖ ≤ 2 * R + 4 := by
        have := norm_sub_norm_le z x
        rw [norm_sub_rev] at this
        linarith
      have h2 : ‖z - h‖ ≤ 2 * R + 5 := (norm_sub_le _ _).trans (by linarith)
      have e1 : kernelTrunc K R a z = k z :=
        indicator_of_mem (by simp only [mem_closedBall_zero_iff]; linarith) _
      have e2 : kernelTrunc K R a (z - h) = k (z - h) :=
        indicator_of_mem (by simpa only [mem_closedBall_zero_iff] using h2) _
      rw [e1, e2]; ring
  simp_rw [hpt]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun z => ?_)
  · exact ((hK.integrable_kernelTrunc R a).comp_sub_right h |>.sub
      (hK.integrable_kernelTrunc R a)).norm
  · rw [norm_mul]
    calc ‖kernelTrunc K R a (z - h) - kernelTrunc K R a z‖ * ‖ψ (x - z)‖
        ≤ ‖kernelTrunc K R a (z - h) - kernelTrunc K R a z‖ * 1 :=
          mul_le_mul_of_nonneg_left (by simpa using hψ1 (x - z)) (norm_nonneg _)
      _ = _ := mul_one _

/-- **The translation estimate for a fundamental kernel.** Let `v` be integrable on `E d`,
vanishing outside `closedBall 0 R`, with `|ε(v)|(ℝ^d) < ∞`, and `‖h‖ ≤ 1`. Then
`∫ ‖v(· + h) - v‖ ≤ d (d + 2) · translationModulus K R h · |ε(v)|(ℝ^d)`. -/
theorem IsFundamental.translation_le_modulus {K : E d → ℝ} (hK : IsFundamental K)
    {v : E d → E d} (hv : Integrable v) {R : ℝ} (hR : 0 ≤ R) (hv0 : ∀ x, R < ‖x‖ → v x = 0)
    (hV : deformationVariation (univ : Set (E d)) v < ⊤) {h : E d} (hh : ‖h‖ ≤ 1) :
    ∫ x, ‖v (x + h) - v x‖ ≤
      d * (d + 2) * translationModulus K R h *
        (deformationVariation (univ : Set (E d)) v).toReal := by
  set η := translationModulus K R h with hη
  have hη0 : 0 ≤ η := translationModulus_nonneg K R h
  refine translation_le_of_tensors hv hR hv0 hV hh (by positivity) ?_
  intro ψ hψd hψc hψ0 hψ1
  set W : Fin d → E d → ℝ := fun i => K ⋆ ψ i with hW
  have hWd : ∀ i, ContDiff ℝ ∞ (W i) := fun i => hK.contDiff (hψd i) (hψc i)
  set S := strainTensor W with hS
  refine ⟨fun i j y => S i j (y - h) - S i j y, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((contDiff_strainTensor hWd i j).comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_strainTensor hWd i j)
  · intro i j
    funext y
    simp only [hS, strainTensor_symm W i j]
  · intro i x
    have hdiff : ∀ j, DifferentiableAt ℝ (S i j) x ∧ DifferentiableAt ℝ (S i j) (x - h) :=
      fun j => ⟨((contDiff_strainTensor hWd i j).differentiable (by simp)) x,
        ((contDiff_strainTensor hWd i j).differentiable (by simp)) _⟩
    have hterm : ∀ j, coordDeriv (fun y => S i j (y - h) - S i j y) j x =
        coordDeriv (S i j) j (x - h) - coordDeriv (S i j) j x := fun j => by
      have hc : DifferentiableAt ℝ (fun y => S i j (y - h)) x :=
        DifferentiableAt.comp (g := S i j) (f := fun y : E d => y - h) x (hdiff j).2
          (differentiableAt_id.sub_const h)
      rw [coordDeriv_sub (f := fun y => S i j (y - h)) (g := S i j) hc (hdiff j).1,
        coordDeriv_comp_sub]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [hS, sum_coordDeriv_strainTensor hWd, sum_coordDeriv_strainTensor hWd]
    have e1 := hK.neg_sum_coordDeriv_coordDeriv (hψd i) (hψc i) (x - h)
    have e2 := hK.neg_sum_coordDeriv_coordDeriv (hψd i) (hψc i) x
    simp only [hW] at *
    rw [e1, e2]
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    set G : Fin d → Fin d → ℝ := fun b a =>
      coordDeriv (W b) a (x - h) - coordDeriv (W b) a x with hG
    have hGη : ∀ b a, |G b a| ≤ η := fun b a => by
      refine (hK.abs_coordDeriv_conv_sub_le (hψd b) (hψc b) (hψ0 b) (hψ1 b) hh a hx).trans ?_
      exact Finset.single_le_sum (f := fun a' => ∫ z, ‖kernelTrunc K R a' (z - h) -
        kernelTrunc K R a' z‖) (fun a' _ => integral_norm_translate_nonneg _ h)
        (Finset.mem_univ a)
    have hsum : |∑ k, G k k| ≤ d * η :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hGη k k).trans
        (by simp))
    have hent : ∀ i j, |S i j (x - h) - S i j x| ≤ (d + 2) * η := fun i j => by
      have e : S i j (x - h) - S i j x =
          -(G i j + G j i - (if i = j then 1 else 0) * ∑ k, G k k) := by
        simp only [hS, strainTensor, hG, Finset.sum_sub_distrib]
        ring
      rw [e, abs_neg]
      have h1 : |(if i = j then (1 : ℝ) else 0) * ∑ k, G k k| ≤ d * η := by
        split_ifs
        · simpa using hsum
        · simpa using by positivity
      calc |G i j + G j i - (if i = j then 1 else 0) * ∑ k, G k k|
          ≤ |G i j + G j i| + |(if i = j then (1 : ℝ) else 0) * ∑ k, G k k| := abs_sub _ _
        _ ≤ (|G i j| + |G j i|) + d * η := add_le_add (abs_add_le _ _) h1
        _ ≤ (η + η) + d * η := by gcongr <;> exact hGη _ _
        _ = (d + 2) * η := by ring
    calc ∑ i, ∑ j, (S i j (x - h) - S i j x) ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((d + 2) * η) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
      _ = (d * (d + 2) * η) ^ 2 := by simp; ring

end AnalysisBase.BoundedVariation
