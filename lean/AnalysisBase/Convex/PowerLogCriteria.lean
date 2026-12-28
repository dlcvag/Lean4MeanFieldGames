/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Convexity of powers and logarithms of a positive `C²` function

Let `F` be a positive `C²` function on an open set `I ⊇ [0, T]`.

* `AnalysisBase.Convex.deriv2_rpow_eq`: `(F ^ a)'' = a F ^ (a - 2) (F F'' + (a - 1) F'²)`.
* `AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge`: for `a ≥ 0` and
  `F F'' + (a - 1) F'² ≥ 0` on `(0, T)`, `F ^ a` is convex on `[0, T]`.
* `AnalysisBase.Convex.concaveOn_rpow_of_mul_deriv2_ge`: the same for `a ≤ 0` gives concavity.
* `AnalysisBase.Convex.convexOn_log_of_mul_deriv2_ge`: `F'² ≤ F F''` on `(0, T)` makes `log F`
  convex on `[0, T]`.

All proofs go through Mathlib's `convexOn_of_deriv2_nonneg` and `concaveOn_of_deriv2_nonpos`.
-/

open Set Filter
open scoped Topology

namespace AnalysisBase.Convex


/-- Exact second derivative of `t ↦ (F t) ^ a` for positive `C²` functions `F`:
`(F^a)'' = a * F^(a - 2) * (F * F'' + (a - 1) * (F')²)`. -/
theorem deriv2_rpow_eq {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t) (a : ℝ) :
    ∀ t ∈ I, deriv (deriv (fun τ ↦ (F τ) ^ a)) t =
      a * (F t) ^ (a - 2) * (F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) := by
  intro t ht
  have hI_nhds : I ∈ nhds t := hI.mem_nhds ht
  have hF_d1_cd : ContDiffOn ℝ 1 (deriv F) I := by
    refine (hF_cd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
    intro τ hτ
    exact (derivWithin_of_isOpen hI hτ).symm
  have hd1_ev : deriv (fun τ ↦ (F τ) ^ a) =ᶠ[nhds t]
      fun τ ↦ a * (F τ) ^ (a - 1) * deriv F τ := by
    filter_upwards [hI_nhds] with τ hτ
    have hF_at : HasDerivAt F (deriv F τ) τ :=
      ((hF_cd.differentiableOn (by decide) τ hτ).differentiableAt (hI.mem_nhds hτ)).hasDerivAt
    convert (hF_at.rpow_const (Or.inl (hF_pos τ hτ).ne')).deriv using 1
    ring
  have hF_at : HasDerivAt F (deriv F t) t :=
    ((hF_cd.differentiableOn (by decide) t ht).differentiableAt hI_nhds).hasDerivAt
  have hF2_at : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
    ((hF_d1_cd.differentiableOn one_ne_zero t ht).differentiableAt hI_nhds).hasDerivAt
  have hrpow_at : HasDerivAt (fun τ ↦ a * (F τ) ^ (a - 1))
      (a * ((a - 1) * (F t) ^ (a - 1 - 1) * deriv F t)) t := by
    convert (hF_at.rpow_const (Or.inl (hF_pos t ht).ne')).const_mul a using 1
    ring
  have hprod_at := hrpow_at.fun_mul hF2_at
  rw [hd1_ev.deriv_eq, hprod_at.deriv]
  have hpow : (F t) ^ (a - 1) = F t * (F t) ^ (a - 2) := by
    have h := Real.rpow_add (hF_pos t ht) 1 (a - 2)
    simp only [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hpow2 : a - 1 - 1 = a - 2 := by ring
  rw [hpow2, hpow]
  ring

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' + (a - 1) * (F')² ≥ 0` with `a ≤ 0`,
then `t ↦ (F t)^a` is concave on `[0, T]`. -/
theorem concaveOn_rpow_of_mul_deriv2_ge {T a : ℝ} (_hT : 0 ≤ T) (ha : a ≤ 0)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) :
    ConcaveOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a) := by
  have hcd : ContDiffOn ℝ 2 (fun t ↦ (F t) ^ a) I :=
    ContDiffOn.rpow hF_cd contDiffOn_const (fun t ht ↦ (hF_pos t ht).ne')
  have hcd1 : ContDiffOn ℝ 1 (deriv (fun t ↦ (F t) ^ a)) I := by
    refine (hcd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
    intro τ hτ
    exact (derivWithin_of_isOpen hI hτ).symm
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 T) (hcd.continuousOn.mono hIT) ?_ ?_ ?_
  · rw [interior_Icc]
    exact (hcd.differentiableOn (by decide)).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    exact (hcd1.differentiableOn one_ne_zero).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    intro t ht
    change deriv (deriv (fun τ ↦ (F τ) ^ a)) t ≤ 0
    rw [deriv2_rpow_eq hI hF_cd hF_pos a t (hIT (Ioo_subset_Icc_self ht))]
    have hpow_pos : 0 < (F t) ^ (a - 2) :=
      Real.rpow_pos_of_pos (hF_pos t (hIT (Ioo_subset_Icc_self ht))) _
    have hmul_neg : a * (F t) ^ (a - 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hpow_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg hmul_neg (hineq t ht)

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' + (a - 1) * (F')² ≥ 0` with `a ≥ 0`,
then `t ↦ (F t)^a` is convex on `[0, T]`. -/
theorem convexOn_rpow_of_mul_deriv2_ge {T a : ℝ} (_hT : 0 ≤ T) (ha : 0 ≤ a)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) :
    ConvexOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a) := by
  have hcd : ContDiffOn ℝ 2 (fun t ↦ (F t) ^ a) I :=
    ContDiffOn.rpow hF_cd contDiffOn_const (fun t ht ↦ (hF_pos t ht).ne')
  have hcd1 : ContDiffOn ℝ 1 (deriv (fun t ↦ (F t) ^ a)) I := by
    refine (hcd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
    intro τ hτ
    exact (derivWithin_of_isOpen hI hτ).symm
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 T) (hcd.continuousOn.mono hIT) ?_ ?_ ?_
  · rw [interior_Icc]
    exact (hcd.differentiableOn (by decide)).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    exact (hcd1.differentiableOn one_ne_zero).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    intro t ht
    change 0 ≤ deriv (deriv (fun τ ↦ (F τ) ^ a)) t
    rw [deriv2_rpow_eq hI hF_cd hF_pos a t (hIT (Ioo_subset_Icc_self ht))]
    have hpow_pos : 0 < (F t) ^ (a - 2) :=
      Real.rpow_pos_of_pos (hF_pos t (hIT (Ioo_subset_Icc_self ht))) _
    have hmul_pos : 0 ≤ a * (F t) ^ (a - 2) := mul_nonneg ha hpow_pos.le
    exact mul_nonneg hmul_pos (hineq t ht)

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' ≥ (F')²`, then `log ∘ F` is convex on `[0, T]`. -/
theorem convexOn_log_of_mul_deriv2_ge {T : ℝ} (_hT : 0 ≤ T)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, (deriv F t) ^ 2 ≤ F t * deriv (deriv F) t) :
    ConvexOn ℝ (Icc 0 T) (fun t ↦ Real.log (F t)) := by
  have hcd : ContDiffOn ℝ 2 (fun t ↦ Real.log (F t)) I :=
    ContDiffOn.log hF_cd (fun t ht ↦ (hF_pos t ht).ne')
  have hcd1 : ContDiffOn ℝ 1 (deriv (fun t ↦ Real.log (F t))) I := by
    refine (hcd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
    intro τ hτ
    exact (derivWithin_of_isOpen hI hτ).symm
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 T) (hcd.continuousOn.mono hIT) ?_ ?_ ?_
  · rw [interior_Icc]
    exact (hcd.differentiableOn (by decide)).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    exact (hcd1.differentiableOn one_ne_zero).mono (subset_trans Ioo_subset_Icc_self hIT)
  · rw [interior_Icc]
    intro t ht
    have htI : t ∈ I := hIT (Ioo_subset_Icc_self ht)
    have hI_nhds : I ∈ nhds t := hI.mem_nhds htI
    have hF_d1_cd : ContDiffOn ℝ 1 (deriv F) I := by
      refine (hF_cd.derivWithin hI.uniqueDiffOn (by decide)).congr ?_
      intro τ hτ
      exact (derivWithin_of_isOpen hI hτ).symm
    have hd1_ev : deriv (fun τ ↦ Real.log (F τ)) =ᶠ[nhds t] fun τ ↦ deriv F τ / F τ := by
      filter_upwards [hI_nhds] with τ hτ
      have hF_at : HasDerivAt F (deriv F τ) τ :=
        ((hF_cd.differentiableOn (by decide) τ hτ).differentiableAt (hI.mem_nhds hτ)).hasDerivAt
      exact (hF_at.log (hF_pos τ hτ).ne').deriv
    have hF_at : HasDerivAt F (deriv F t) t :=
      ((hF_cd.differentiableOn (by decide) t htI).differentiableAt hI_nhds).hasDerivAt
    have hF2_at : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
      ((hF_d1_cd.differentiableOn one_ne_zero t htI).differentiableAt hI_nhds).hasDerivAt
    change 0 ≤ deriv (deriv (fun τ ↦ Real.log (F τ))) t
    rw [hd1_ev.deriv_eq]
    change 0 ≤ deriv (deriv F / F) t
    rw [(hF2_at.div hF_at (hF_pos t htI).ne').deriv]
    exact div_nonneg (by linarith [hineq t ht]) (sq_nonneg _)

end AnalysisBase.Convex
