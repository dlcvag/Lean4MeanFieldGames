/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # The primitive of a shift difference along a direction

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, first part. For a vector `ξ`, a
length `t ≥ 0` and a smooth compactly supported `ψ`, the segment average
`Θ(y) = -∫₀ᵗ ψ(y - sξ) ds` is smooth with compact support, and satisfies
`|Θ| ≤ t` when `|ψ| ≤ 1` and `D Θ(y) ξ = ψ(y - tξ) - ψ(y)`.

* `segmentPrimitive`: the function `Θ`.
* `contDiff_segmentPrimitive`: smoothness, through convolution with the measure carried by the
  segment `{sξ : 0 ≤ s ≤ t}`.
* `fderiv_segmentPrimitive`: the derivative along `ξ`.
* `segmentPrimitive_support`: the support lies in the union of the translates of `tsupport ψ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The segment average `Θ(y) = -∫₀ᵗ ψ(y - sξ) ds`. -/
noncomputable def segmentPrimitive (ξ : E d) (t : ℝ) (ψ : E d → ℝ) (y : E d) : ℝ :=
  -∫ s in (0 : ℝ)..t, ψ (y - s • ξ)

/-- The segment average of a smooth compactly supported function is smooth. -/
theorem contDiff_segmentPrimitive {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (segmentPrimitive ξ t ψ) := by
  set ν : Measure (E d) := (volume.restrict (Ioc (0 : ℝ) t)).map (fun s : ℝ => s • ξ) with hν
  have hmeas : Measurable (fun s : ℝ => s • ξ) := (continuous_id.smul continuous_const).measurable
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hconv : ∀ y, ((fun _ : E d => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] ψ) y =
      ∫ s in (0 : ℝ)..t, ψ (y - s • ξ) := by
    intro y
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, one_smul]
    have hf : AEStronglyMeasurable (fun z : E d => ψ (y - z)) ν :=
      (hψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [hν, integral_map hmeas.aemeasurable hf, intervalIntegral.integral_of_le ht]
  have hsm : ContDiff ℝ ∞ (fun y : E d =>
      ((fun _ : E d => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] ψ) y) := by
    have := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := ⊤) (μ := ν)
      (ContinuousLinearMap.lsmul ℝ ℝ) (s := (univ : Set (E d))) (v := fun y : E d => y)
      contDiffOn_id (f := fun _ : E d => (1 : ℝ)) (g := fun _ x => ψ x) (k := tsupport ψ)
      isOpen_univ hc (fun p x _ hx => image_eq_zero_of_notMem_tsupport hx)
      (locallyIntegrable_const 1) (hψ.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _))
    exact contDiffOn_univ.1 this
  have : segmentPrimitive ξ t ψ = fun y =>
      -((fun _ : E d => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] ψ) y := by
    funext y; rw [hconv]; rfl
  rw [this]
  exact hsm.neg

/-- `|Θ| ≤ t` when `|ψ| ≤ 1`. -/
theorem abs_segmentPrimitive_le {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ}
    (hψ : ∀ x, |ψ x| ≤ 1) (y : E d) : |segmentPrimitive ξ t ψ y| ≤ t := by
  unfold segmentPrimitive
  rw [abs_neg, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => ψ (y - s • ξ)) (C := 1) fun s _ => by simpa using hψ _
  simpa [abs_of_nonneg ht] using this

/-- The derivative of the segment average along `ξ` is the shift difference. -/
theorem fderiv_segmentPrimitive {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (y : E d) :
    fderiv ℝ (segmentPrimitive ξ t ψ) y ξ = ψ (y - t • ξ) - ψ y := by
  set Θ := segmentPrimitive ξ t ψ with hΘ
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_segmentPrimitive ht hψ hc
  have hl : HasDerivAt (fun r : ℝ => y + r • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add y
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ y) (y + (0 : ℝ) • ξ) := by
    simpa using (hΘs.differentiable (by simp) y).hasFDerivAt
  have h1 := hΘd.comp_hasDerivAt (0 : ℝ) hl
  -- the explicit formula
  set φ : ℝ → ℝ := fun u => ψ (y - u • ξ) with hφ
  have hφc : Continuous φ := hψ.continuous.comp (continuous_const.sub
    (continuous_id.smul continuous_const))
  set Φ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, φ u with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (φ x) x := fun x =>
    (hφc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hK : ∀ r : ℝ, Θ (y + r • ξ) = -(Φ (t - r) - Φ (-r)) := fun r => by
    have e1 : ∀ s : ℝ, ψ (y + r • ξ - s • ξ) = φ (s - r) := fun s => by
      simp only [hφ]
      congr 1
      rw [sub_smul]; abel
    simp only [hΘ, segmentPrimitive, e1]
    rw [intervalIntegral.integral_comp_sub_right (fun u => φ u) r]
    simp only [hΦ, zero_sub]
    rw [intervalIntegral.integral_interval_sub_left (hφc.intervalIntegrable _ _)
      (hφc.intervalIntegrable _ _)]
  have h2 : HasDerivAt (fun r : ℝ => -(Φ (t - r) - Φ (-r))) (φ t - φ 0) 0 := by
    have a1 : HasDerivAt (fun r : ℝ => Φ (t - r)) (-φ t) 0 := by
      have := (hΦd (t - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub t)
      convert this using 1 <;> first | rfl | simp
    have a2 : HasDerivAt (fun r : ℝ => Φ (-r)) (-φ 0) 0 := by
      have := (hΦd (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      convert this using 1 <;> first | rfl | simp
    have := (a1.sub a2).neg
    convert this using 1
    ring
  have h3 : HasDerivAt (fun r : ℝ => Θ (y + r • ξ)) (φ t - φ 0) 0 := by
    have : (fun r : ℝ => Θ (y + r • ξ)) = fun r : ℝ => -(Φ (t - r) - Φ (-r)) := funext hK
    rwa [this]
  have := h1.unique h3
  simpa [hφ] using this

/-- The set swept by translating `K` along the segment `[0, t] ξ`. -/
def segmentHull (ξ : E d) (t : ℝ) (K : Set (E d)) : Set (E d) :=
  (fun p : E d × ℝ => p.1 + p.2 • ξ) '' (K ×ˢ Icc 0 t)

theorem IsCompact.segmentHull {ξ : E d} {t : ℝ} {K : Set (E d)} (hK : IsCompact K) :
    IsCompact (segmentHull ξ t K) :=
  (hK.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))

/-- The segment average vanishes outside the swept set of `tsupport ψ`. -/
theorem segmentPrimitive_eq_zero {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ} {y : E d}
    (hy : y ∉ segmentHull ξ t (tsupport ψ)) : segmentPrimitive ξ t ψ y = 0 := by
  unfold segmentPrimitive
  rw [neg_eq_zero]
  have : ∀ s ∈ Set.uIcc (0 : ℝ) t, ψ (y - s • ξ) = 0 := fun s hs => by
    rw [Set.uIcc_of_le ht] at hs
    by_contra hne
    exact hy ⟨(y - s • ξ, s), ⟨subset_tsupport _ hne, hs⟩, by simp⟩
  rw [intervalIntegral.integral_congr this]
  simp

/-- The segment average has compact support inside the swept set of `tsupport ψ`. -/
theorem hasCompactSupport_segmentPrimitive {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ}
    (hc : HasCompactSupport ψ) : HasCompactSupport (segmentPrimitive ξ t ψ) :=
  HasCompactSupport.of_support_subset_isCompact (IsCompact.segmentHull hc) fun _ hy =>
    by_contra fun h => hy (segmentPrimitive_eq_zero ht h)

theorem tsupport_segmentPrimitive_subset {ξ : E d} {t : ℝ} (ht : 0 ≤ t) {ψ : E d → ℝ}
    (hc : HasCompactSupport ψ) :
    tsupport (segmentPrimitive ξ t ψ) ⊆ segmentHull ξ t (tsupport ψ) :=
  closure_minimal (fun _ hy => by_contra fun h => hy (segmentPrimitive_eq_zero ht h))
    (IsCompact.segmentHull hc).isClosed

end AnalysisBase.BoundedVariation
