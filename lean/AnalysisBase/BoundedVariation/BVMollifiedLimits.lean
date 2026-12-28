/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Mollification
import AnalysisBase.BoundedVariation.BVMollifiedKernel

/-!
# Limits of mollifications and integration by parts against a field

Evans–Gariepy, revised edition, proof of Theorem 6.1, Step 3 (p. 259), the line
`g_ε(s) = -∫ f^ε div(φ(z/s) z) dz → -∫ f div(φ(z/s) z) dz` as `ε → 0`.

The mollifications used are `f ⋆ η_{1/(n+1)}`, `n → ∞`, for the kernels `molKer`.

## Main results

* `integral_fderiv_apply_eq_neg`: `∫ Du(z) · Ψ(z) dz = -∫ u div Ψ dz` for `u ∈ C¹` and a `C¹`
  field `Ψ` with compact support.
* `tendsto_integral_mul_convolution`: `∫ ζ (f ⋆ η_n) → ∫ ζ f` for continuous `ζ` with compact
  support and locally integrable `f`.
* `ae_tendsto_convolution`: `(f ⋆ η_n)(x) → f(x)` for almost every `x` (condition (a') of the
  proposal: the printed proof uses `f^ε(0) → f(0)` without saying so).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

theorem continuous_div {Ψ : E d → E d} (hΨ : ContDiff ℝ 1 Ψ) : Continuous (div Ψ) := by
  unfold div coordDeriv
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : ContDiff ℝ 1 (fun y => Ψ y i) :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff.comp hΨ
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_div {Ψ : E d → E d} (hΨ : HasCompactSupport Ψ) :
    HasCompactSupport (div Ψ) := by
  refine HasCompactSupport.intro hΨ (fun x hx => ?_)
  unfold div coordDeriv
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : (fun y => Ψ y i) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport Ψ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [h0.fderiv_eq]
  simp

/-- **Integration by parts** of a `C¹` function against a `C¹` field with compact support:
`∫ Du(z) · Ψ(z) dz = -∫ u div Ψ dz`. -/
theorem integral_fderiv_apply_eq_neg {u : E d → ℝ} (hu : ContDiff ℝ 1 u) {Ψ : E d → E d}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ∫ z, fderiv ℝ u z (Ψ z) = -∫ z, u z * div Ψ z := by
  have hcomp : ∀ i : Fin d, HasCompactSupport (fun y => Ψ y i) := fun i =>
    hΨc.comp_left (g := fun v : E d => v i) rfl
  have hci : ∀ i : Fin d, ContDiff ℝ 1 (fun y => Ψ y i) := fun i =>
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff.comp hΨ
  have hdu := hu.continuous_fderiv one_ne_zero
  have hexp : ∀ z, fderiv ℝ u z (Ψ z) = ∑ i, fderiv ℝ u z (EuclideanSpace.single i 1) * Ψ z i := by
    intro z
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (Ψ z)]
    simp [map_sum, mul_comm]
  have hdiv : ∀ z, u z * div Ψ z = ∑ i, u z *
      fderiv ℝ (fun y => Ψ y i) z (EuclideanSpace.single i 1) := by
    intro z
    unfold div coordDeriv
    rw [Finset.mul_sum]
  have i1 : ∀ i : Fin d, Integrable (fun x => fderiv ℝ u x (EuclideanSpace.single i 1) * Ψ x i)
      := by
    intro i
    exact
        (((hdu.clm_apply continuous_const).mul (hci i).continuous)).integrable_of_hasCompactSupport
      ((hcomp i).mul_left)
  have i2 : ∀ i : Fin d, Integrable
      (fun x => u x * fderiv ℝ (fun y => Ψ y i) x (EuclideanSpace.single i 1)) := by
    intro i
    have hv := (hci i).continuous_fderiv one_ne_zero
    exact ((hu.continuous.mul (hv.clm_apply continuous_const))).integrable_of_hasCompactSupport
      (((hcomp i).fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left)
  have i3 : ∀ i : Fin d, Integrable (fun x => u x * Ψ x i) := fun i =>
    (hu.continuous.mul (hci i).continuous).integrable_of_hasCompactSupport ((hcomp i).mul_left)
  simp_rw [hexp, hdiv]
  rw [integral_finsetSum _ (fun i _ => i1 i), integral_finsetSum _ (fun i _ => i2 i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := u) (g := fun y => Ψ y i) (v := EuclideanSpace.single i 1) (i1 i) (i2 i) (i3 i)
    (fun x _ => (hu.differentiable one_ne_zero) x)
    (fun x _ => ((hci i).differentiable one_ne_zero) x)
  rw [this, neg_neg]

/-- The mollifier sequence `η_{1/(n+1)}`. -/
noncomputable abbrev molSeq (d n : ℕ) : E d → ℝ := molKer d (1 / ((n : ℝ) + 1))

theorem convolution_comm_real (f g : E d → ℝ) :
    f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g =
        g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  rw [← convolution_flip]
  congr 1
  ext a b
  simp

/-- **`∫ ζ (f ⋆ η_n) → ∫ ζ f`** for locally integrable `f` and continuous `ζ` with compact
support: the convergence `f^ε → f` in `L¹_loc` of the printed proof, in the form it is used. -/
theorem tendsto_integral_mul_convolution {f : E d → ℝ} (hf : LocallyIntegrable f volume)
    {ζ : E d → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) :
    Tendsto (fun n : ℕ => ∫ z, ζ z * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z)
      atTop (𝓝 (∫ z, ζ z * f z)) := by
  obtain ⟨R, hR⟩ := hζc.isCompact.isBounded.subset_ball (0 : E d)
  set f₀ : E d → ℝ := (closedBall (0 : E d) (R + 1)).indicator f with hf₀
  have hf₀i : Integrable f₀ volume :=
    (hf.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hL := AnalysisBase.Lp.mollifier_tendsto_lp (d := d) (p := 1) le_rfl ENNReal.one_ne_top
    (ρ := fun n => molSeq d n) (fun n => contDiff_top_molKer _)
    (fun n => by
      rw [tsupport_molKer (by positivity)]) (fun n => integral_molKer _)
    (fun n => molKer_nonneg _) (f := f₀) (memLp_one_iff_integrable.2 hf₀i)
  obtain ⟨-, hmem, -, hlim⟩ := hL
  obtain ⟨C, hC⟩ := hζc.exists_bound_of_continuous hζ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hζR : ∀ z, z ∉ ball (0 : E d) R → ζ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hR h))
  have hf₀eq : ∀ z ∈ ball (0 : E d) R, f₀ z = f z := by
    intro z hz
    refine indicator_of_mem ?_ f
    have := mem_ball_zero_iff.1 hz
    rw [mem_closedBall_zero_iff]; linarith
  have hconv : ∀ n : ℕ, ∀ z ∈ ball (0 : E d) R,
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z =
        ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z := by
    intro n z hz
    rw [convolution_comm_real (molSeq d n) f₀, convolution_def, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : ‖z - t‖ < 1 / ((n : ℝ) + 1)
    · have h1 : ‖z - t‖ < 1 := ht.trans_le (by
        rw [div_le_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith)
      have : f₀ t = f t := by
        refine indicator_of_mem ?_ f
        have h2 := mem_ball_zero_iff.1 hz
        rw [mem_closedBall_zero_iff]
        calc ‖t‖ = ‖z - (z - t)‖ := by simp
          _ ≤ ‖z‖ + ‖z - t‖ := norm_sub_le _ _
          _ ≤ R + 1 := by linarith
      rw [this]
    · have : molSeq d n (z - t) = 0 := molKer_eq_zero (by positivity) (not_lt.1 ht)
      simp [this]
  have hrew : ∀ n : ℕ, ∫ z, ζ z * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) z =
      ∫ z, ζ z * ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z := by
    intro n
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball (0 : E d) R
    · simp only [hconv n z hz]
    · simp [hζR z hz]
  have hrew2 : ∫ z, ζ z * f z = ∫ z, ζ z * f₀ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball (0 : E d) R
    · simp only [hf₀eq z hz]
    · simp [hζR z hz]
  simp_rw [hrew]
  rw [hrew2]
  -- the `L¹` estimate
  have hbound : ∀ n : ℕ,
      ‖(∫ z, ζ z * ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z) -
      ∫ z, ζ z * f₀ z‖ ≤ C * (eLpNorm (fun x => ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] f₀) x - f₀ x) 1 volume).toReal := by
    intro n
    have hmi : Integrable ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) volume :=
      memLp_one_iff_integrable.1 (hmem n)
    have hdi : Integrable (fun x => ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) x -
        f₀ x) volume := hmi.sub hf₀i
    have h1 : Integrable (fun z => ζ z * ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] f₀) z) volume := hmi.bdd_mul hζ.aestronglyMeasurable (Eventually.of_forall hC)
    have h2 : Integrable (fun z => ζ z * f₀ z) volume :=
      hf₀i.bdd_mul hζ.aestronglyMeasurable (Eventually.of_forall hC)
    rw [← integral_sub h1 h2]
    have h3 : (fun z => ζ z * ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z -
        ζ z * f₀ z) = fun z => ζ z * (((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          f₀) z - f₀ z) := by ext z; ring
    rw [h3]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h4 : ∫ z, ‖ζ z * (((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z -
        f₀ z)‖ ≤ ∫ z, C * ‖((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z -
        f₀ z‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
        (hdi.norm.const_mul C) (Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
    refine h4.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hC0
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hdi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    all_goals exact hdi.aestronglyMeasurable
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have : Tendsto (fun n : ℕ => (eLpNorm (fun x => ((molSeq d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] f₀) x - f₀ x) 1 volume).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h
    exact h
  simpa using this.const_mul C

/-- **`f^ε(x) → f(x)` for almost every `x`** (the convergence the printed proof uses silently in
Step 4, where it writes `f^ε(0) → f(0)`). -/
theorem ae_tendsto_convolution {f : E d → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x : E d, Tendsto (fun n : ℕ =>
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq d n) x) atTop (𝓝 (f x)) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (E d))) (φ := fun n : ℕ => radiusBump d (1 / ((n : ℝ) + 1)))
    (l := atTop) (K := 2) ?_ ?_ hf
  · filter_upwards [h1] with x hx
    have := hx
    simp_rw [convolution_comm_real f] 
    exact this
  · have : (fun n : ℕ => (radiusBump d (1 / ((n : ℝ) + 1))).rOut) =
        fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n; exact radiusBump_rOut (hpos n)
    rw [this]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · refine Eventually.of_forall fun n => ?_
    rw [radiusBump_rOut (hpos n), radiusBump_rIn (hpos n)]
    linarith

end AnalysisBase.BoundedVariation
