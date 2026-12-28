/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Convexity and strict convexity through the Gâteaux derivative

First-order characterizations of convexity and strict convexity for a Gâteaux-differentiable
real-valued function `F` on a convex subset `C` of a real normed space `E`, following Ekeland and
Témam, *Convex Analysis and Variational Problems* (1999), Chapter I, Section 5.2, printed
pp. 24–26:

* `AnalysisBase.Convex.convexOn_iff_tangent_le` (Proposition I.5.4, non-strict equivalence):
  `F` is convex on `C` if and only if `F u + ⟨F'(u), v - u⟩ ≤ F v` for all `u, v ∈ C`.
* `AnalysisBase.Convex.strictConvexOn_iff_tangent_lt` (Proposition I.5.4, strict equivalence):
  `F` is strictly convex on `C` if and only if `F u + ⟨F'(u), v - u⟩ < F v` for all `u, v ∈ C`
  with `u ≠ v`.
* `AnalysisBase.Convex.convexOn_iff_monotone_gateaux` (Proposition I.5.5):
  `F` is convex on `C` if and only if `F'` is monotone on `C`, i.e.,
  `0 ≤ ⟨F'(u) - F'(v), u - v⟩` for all `u, v ∈ C`.
* `AnalysisBase.Convex.strictConvexOn_iff_strictMono_gateaux` (addition complementing
  Proposition I.5.5, which in the book states only the non-strict case):
  `F` is strictly convex on `C` if and only if `F'` is strictly monotone on `C`, i.e.,
  `0 < ⟨F'(u) - F'(v), u - v⟩` for all `u, v ∈ C` with `u ≠ v`.

Gâteaux differentiability on `C` with derivative `F' : E → StrongDual ℝ E` is expressed as
`∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0`, matching
`AnalysisBase.Convex.EkelandTemamBasics`.
-/

open Set

namespace AnalysisBase.Convex

private theorem segment_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : u + s • (v - u) ∈ C := by
  have h := hC hu hv (sub_nonneg.2 hs.2) hs.1 (by ring)
  convert h using 1
  module

private theorem hasDerivAt_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {u v : E} (hu : u ∈ C) (hv : v ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => F (u + t • (v - u))) (F' (u + s • (v - u)) (v - u)) s := by
  have h := hderiv _ (segment_mem hC hu hv hs) (v - u)
  have h' : HasDerivAt (fun t : ℝ => F (u + s • (v - u) + t • (v - u)))
      (F' (u + s • (v - u)) (v - u)) (s - s) := by
    rwa [sub_self]
  have h'' := h'.comp_sub_const s s
  have hfun : (fun t : ℝ => F (u + t • (v - u))) =
      fun t => F (u + s • (v - u) + (t - s) • (v - u)) := by
    funext t
    congr 1
    module
  rwa [hfun]

private theorem convexOn_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {F : E → ℝ} (hF : ConvexOn ℝ C F) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => F (u + t • (v - u))) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
  have hmem := hF.2 (segment_mem hF.1 hu hv hs) (segment_mem hF.1 hu hv ht) ha hb hab
  have heq : u + (a • s + b • t) • (v - u) =
      a • (u + s • (v - u)) + b • (u + t • (v - u)) := by
    calc
      u + (a • s + b • t) • (v - u)
        = (a + b) • u + (a * s + b * t) • (v - u) := by
            rw [hab, one_smul]
            simp only [smul_eq_mul]
      _ = a • (u + s • (v - u)) + b • (u + t • (v - u)) := by module
  simpa only [heq] using hmem

/-- **Proposition I.5.4, non-strict equivalence** (Ekeland and Témam 1999, Chapter I, Section 5.2,
pp. 24–25, (5.12) ⇔ (5.13)): let `F : E → ℝ` be Gâteaux differentiable on a convex set `C` of a
real normed space `E`, with derivative `F' : E → E*`. Then `F` is convex on `C` if and only if
`F u + ⟨F'(u), v - u⟩ ≤ F v` for all `u, v ∈ C`. -/
theorem convexOn_iff_tangent_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, F u + F' u (v - u) ≤ F v := by
  constructor
  · intro hF u hu v hv
    have hseg := convexOn_segment hF hu hv
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hsl := hseg.le_slope_of_hasDerivAt h0 h1 zero_lt_one (hderiv u hu (v - u))
    rw [slope_def_field] at hsl
    have hu1 : u + (1 : ℝ) • (v - u) = v := by module
    have hu0 : u + (0 : ℝ) • (v - u) = u := by module
    rw [hu1, hu0] at hsl
    linarith
  · intro htan
    refine ⟨hC, fun u hu v hv a b ha hb hab => ?_⟩
    set z : E := a • u + b • v
    have hz : z ∈ C := hC hu hv ha hb hab
    have hzu := mul_le_mul_of_nonneg_left (htan z hz u hu) ha
    have hzv := mul_le_mul_of_nonneg_left (htan z hz v hv) hb
    have hcomb : a • (u - z) + b • (v - z) = 0 := by
      calc
        a • (u - z) + b • (v - z) = (a • u + b • v) - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hlin : a * F' z (u - z) + b * F' z (v - z) = 0 := by
      calc
        a * F' z (u - z) + b * F' z (v - z)
          = F' z (a • (u - z) + b • (v - z)) := by simp [map_add, map_smul]
        _ = 0 := by rw [hcomb, map_zero]
    have hsum : a * F z + b * F z = F z := by
      calc
        a * F z + b * F z = (a + b) * F z := by ring
        _ = F z := by rw [hab, one_mul]
    rw [mul_add] at hzu hzv
    simp only [smul_eq_mul]
    linarith

/-- **Proposition I.5.4, strict equivalence** (Ekeland and Témam 1999, Chapter I, Section 5.2,
p. 25, (5.14) ⇔ (5.15)): let `F : E → ℝ` be Gâteaux differentiable on a convex set `C` of a real
normed space `E`, with derivative `F' : E → E*`. Then `F` is strictly convex on `C` if and only if
`F u + ⟨F'(u), v - u⟩ < F v` for all `u, v ∈ C` with `u ≠ v`. -/
theorem strictConvexOn_iff_tangent_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → F u + F' u (v - u) < F v := by
  constructor
  · intro hF u hu v hv huv
    have hconv := (convexOn_iff_tangent_le hC hderiv).mp hF.convexOn
    set m : E := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm : m ∈ C := hC hu hv (by norm_num) (by norm_num) (by norm_num)
    have htan_m : F u + F' u (m - u) ≤ F m := hconv u hu m hm
    have hdiff : m - u = (1 / 2 : ℝ) • (v - u) := by
      simp only [m]
      module
    rw [hdiff, map_smul, smul_eq_mul] at htan_m
    have hmid : F m < (1 / 2 : ℝ) * F u + (1 / 2 : ℝ) * F v := by
      simpa only [smul_eq_mul] using
        hF.2 hu hv huv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num)
    linarith
  · intro htan
    refine ⟨hC, fun u hu v hv huv a b ha hb hab => ?_⟩
    set z : E := a • u + b • v
    have hz : z ∈ C := hC hu hv ha.le hb.le hab
    have hzu_ne : z ≠ u := by
      intro h
      have hsub : z - u = b • (v - u) := by
        calc
          z - u = a • u + b • v - (a + b) • u := by rw [hab, one_smul]
          _ = b • (v - u) := by module
      rw [h, sub_self] at hsub
      rcases smul_eq_zero.mp hsub.symm with hb0 | hvu
      · exact hb.ne' hb0
      · exact huv (sub_eq_zero.mp hvu).symm
    have hzv_ne : z ≠ v := by
      intro h
      have hsub : z - v = a • (u - v) := by
        calc
          z - v = a • u + b • v - (a + b) • v := by rw [hab, one_smul]
          _ = a • (u - v) := by module
      rw [h, sub_self] at hsub
      rcases smul_eq_zero.mp hsub.symm with ha0 | huv0
      · exact ha.ne' ha0
      · exact huv (sub_eq_zero.mp huv0)
    have hzu := mul_lt_mul_of_pos_left (htan z hz u hu hzu_ne) ha
    have hzv := mul_lt_mul_of_pos_left (htan z hz v hv hzv_ne) hb
    have hcomb : a • (u - z) + b • (v - z) = 0 := by
      calc
        a • (u - z) + b • (v - z) = (a • u + b • v) - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hlin : a * F' z (u - z) + b * F' z (v - z) = 0 := by
      calc
        a * F' z (u - z) + b * F' z (v - z)
          = F' z (a • (u - z) + b • (v - z)) := by simp [map_add, map_smul]
        _ = 0 := by rw [hcomb, map_zero]
    have hsum : a * F z + b * F z = F z := by
      calc
        a * F z + b * F z = (a + b) * F z := by ring
        _ = F z := by rw [hab, one_mul]
    rw [mul_add] at hzu hzv
    simp only [smul_eq_mul]
    linarith

/-- **Proposition I.5.5** (Ekeland and Témam 1999, Chapter I, Section 5.2, pp. 25–26, (5.20)):
let `F : E → ℝ` be Gâteaux differentiable on a convex set `C` of a real normed space `E`, with
derivative `F' : E → E*`. Then `F` is convex on `C` if and only if `F'` is monotone on `C`, i.e.,
`0 ≤ ⟨F'(u) - F'(v), u - v⟩` for all `u, v ∈ C` (the printed equation (5.20) writes `u₁, u₂ ∈ V`,
whereas `F` and `F'` are assumed defined only on the convex subset `C`). -/
theorem convexOn_iff_monotone_gateaux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F' u - F' v) (u - v) := by
  constructor
  · intro hF u hu v hv
    have h1 := (convexOn_iff_tangent_le hC hderiv).mp hF u hu v hv
    have h2 := (convexOn_iff_tangent_le hC hderiv).mp hF v hv u hu
    have hpair : (F' u - F' v) (u - v) = -F' u (v - u) - F' v (u - v) := by
      simp only [sub_apply]
      have hu_neg : F' u (u - v) = -F' u (v - u) := by rw [← map_neg, neg_sub]
      linarith
    linarith
  · intro hmono
    refine ⟨hC, fun u hu v hv a b ha hb hab => ?_⟩
    let φ : ℝ → ℝ := fun t => F (u + t • (v - u))
    let d : ℝ → ℝ := fun t => F' (u + t • (v - u)) (v - u)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (d t) t :=
      fun t ht => hasDerivAt_segment hC hderiv hu hv ht
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      exact fun t ht =>
        (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hφ_mono : MonotoneOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      intro s hs t ht hst
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      rw [(hφ_deriv s (Ioo_subset_Icc_self hs)).deriv,
        (hφ_deriv t (Ioo_subset_Icc_self ht)).deriv]
      have hm := hmono _ (segment_mem hC hu hv (Ioo_subset_Icc_self ht))
        _ (segment_mem hC hu hv (Ioo_subset_Icc_self hs))
      have hdiff : (u + t • (v - u)) - (u + s • (v - u)) = (t - s) • (v - u) := by module
      rw [hdiff, map_smul, smul_eq_mul, sub_apply] at hm
      have hsub := nonneg_of_mul_nonneg_right hm (sub_pos.mpr hlt)
      linarith
    have hconv_φ : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
      hφ_mono.convexOn_of_deriv (convex_Icc 0 1) hφ_cont hφ_diff
    have h01 := hconv_φ.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    have hpt : u + (a • (0 : ℝ) + b • (1 : ℝ)) • (v - u) = a • u + b • v := by
      calc
        u + (a • (0 : ℝ) + b • (1 : ℝ)) • (v - u)
          = (a + b) • u + b • (v - u) := by
              rw [hab, one_smul]
              simp
        _ = a • u + b • v := by module
    have hu0 : φ 0 = F u := by simp [φ]
    have hv1 : φ 1 = F v := by
      simp only [φ, one_smul]
      congr 1
      abel
    simpa only [φ, hpt, hu0, hv1] using h01

/-- **Strict companion to Proposition I.5.5 (addition)**: Ekeland and Témam (1999, Chapter I,
Section 5.2, pp. 25–26) state Proposition I.5.5 only for convexity and monotonicity, without a
strict version. Both directions of the strict counterpart hold under the same hypotheses: a
Gâteaux-differentiable function `F : E → ℝ` on a convex set `C` is strictly convex on `C` if and
only if its Gâteaux derivative `F'` is strictly monotone on `C`, i.e.,
`0 < ⟨F'(u) - F'(v), u - v⟩` for all `u, v ∈ C` with `u ≠ v`. -/
theorem strictConvexOn_iff_strictMono_gateaux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
    (hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0) :
    StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < (F' u - F' v) (u - v) := by
  constructor
  · intro hF u hu v hv huv
    have h1 := (strictConvexOn_iff_tangent_lt hC hderiv).mp hF u hu v hv huv
    have h2 := (strictConvexOn_iff_tangent_lt hC hderiv).mp hF v hv u hu huv.symm
    have hpair : (F' u - F' v) (u - v) = -F' u (v - u) - F' v (u - v) := by
      simp only [sub_apply]
      have hu_neg : F' u (u - v) = -F' u (v - u) := by rw [← map_neg, neg_sub]
      linarith
    linarith
  · intro hstrict
    refine ⟨hC, fun u hu v hv huv a b ha hb hab => ?_⟩
    let φ : ℝ → ℝ := fun t => F (u + t • (v - u))
    let d : ℝ → ℝ := fun t => F' (u + t • (v - u)) (v - u)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (d t) t :=
      fun t ht => hasDerivAt_segment hC hderiv hu hv ht
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_strict : StrictMonoOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc]
      intro s hs t ht hlt
      rw [(hφ_deriv s (Ioo_subset_Icc_self hs)).deriv,
        (hφ_deriv t (Ioo_subset_Icc_self ht)).deriv]
      have hdiff : (u + t • (v - u)) - (u + s • (v - u)) = (t - s) • (v - u) := by module
      have hne : u + t • (v - u) ≠ u + s • (v - u) := by
        intro heq
        have hzero : (t - s) • (v - u) = 0 := by rw [← hdiff, heq, sub_self]
        rcases smul_eq_zero.mp hzero with hts | hvu
        · exact (sub_pos.mpr hlt).ne' hts
        · exact huv (sub_eq_zero.mp hvu).symm
      have hm := hstrict _ (segment_mem hC hu hv (Ioo_subset_Icc_self ht))
        _ (segment_mem hC hu hv (Ioo_subset_Icc_self hs)) hne
      rw [hdiff, map_smul, smul_eq_mul, sub_apply] at hm
      have hsub := pos_of_mul_pos_right hm (sub_pos.mpr hlt).le
      linarith
    have hconv_φ : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
      hφ_strict.strictConvexOn_of_deriv (convex_Icc 0 1) hφ_cont
    have h01 := hconv_φ.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one ha hb hab
    have hpt : u + (a • (0 : ℝ) + b • (1 : ℝ)) • (v - u) = a • u + b • v := by
      calc
        u + (a • (0 : ℝ) + b • (1 : ℝ)) • (v - u)
          = (a + b) • u + b • (v - u) := by
              rw [hab, one_smul]
              simp
        _ = a • u + b • v := by module
    have hu0 : φ 0 = F u := by simp [φ]
    have hv1 : φ 1 = F v := by
      simp only [φ, one_smul]
      congr 1
      abel
    simpa only [φ, hpt, hu0, hv1] using h01

end AnalysisBase.Convex
