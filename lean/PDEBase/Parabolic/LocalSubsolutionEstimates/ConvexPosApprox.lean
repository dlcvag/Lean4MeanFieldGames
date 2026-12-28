/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic

/-!
# `C²` convex approximation of the positive part and a causal `C¹` time mollifier

The `C²` convex function `convexPosApprox ε` that approximates `s ↦ max s 0` within `ε / 2` and
vanishes on `(-∞, 0]`, the bound `Δ (φ ∘ u) ≤ φ' (u) Δ u` for convex `φ`, and a compactly supported
`C¹` mollifier `mollC1` on `(0, 1)` used to average in time.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- `C²` smooth approximation of the positive-part ramp `u ↦ max u 0`. -/
def rampC2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then u ^ 3 - u ^ 4 / 2 else u - 1 / 2

/-- First derivative of `rampC2`. -/
def rampC2' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 3 * u ^ 2 - 2 * u ^ 3 else 1

/-- Second derivative of `rampC2`. -/
def rampC2'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 6 * u * (1 - u) else 0

lemma rampC2_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : rampC2 u = 0 := by
  simp [rampC2, hu]

lemma rampC2_bounds (u : ℝ) : max u 0 - 1 / 2 ≤ rampC2 u ∧ rampC2 u ≤ max u 0 := by
  by_cases h0 : u ≤ 0
  · simp only [rampC2, h0, ↓reduceIte, max_eq_right h0]
    norm_num
  · have hu_pos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [rampC2, h0, h1, ↓reduceIte, max_eq_left hu_pos.le]
      have h1a : 0 ≤ u - (u ^ 3 - u ^ 4 / 2) := by
        nlinarith [sq_nonneg u, sq_nonneg (1 - u)]
      have h1b : u - 1 / 2 ≤ u ^ 3 - u ^ 4 / 2 := by
        nlinarith [sq_nonneg u, sq_nonneg (1 - u), mul_nonneg hu_pos.le (sub_nonneg.mpr h1)]
      exact ⟨h1b, by linarith⟩
    · have hu_gt : 1 < u := not_le.mp h1
      simp only [rampC2, h0, h1, ↓reduceIte, max_eq_left hu_pos.le]
      exact ⟨le_rfl, by linarith⟩

lemma rampC2'_bounds (u : ℝ) : 0 ≤ rampC2' u ∧ rampC2' u ≤ 1 := by
  by_cases h0 : u ≤ 0
  · simp [rampC2', h0]
  · have hu_pos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [rampC2', h0, h1, ↓reduceIte]
      have ha : 0 ≤ 3 * u ^ 2 - 2 * u ^ 3 := by
        nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)]
      have hb : 3 * u ^ 2 - 2 * u ^ 3 ≤ 1 := by
        have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (1 + 2 * u) := by ring
        nlinarith [sq_nonneg (1 - u), mul_nonneg (sq_nonneg (1 - u)) (by linarith : 0 ≤ 1 + 2 * u)]
      exact ⟨ha, hb⟩
    · simp [rampC2', h0, h1]

lemma rampC2''_nonneg (u : ℝ) : 0 ≤ rampC2'' u := by
  by_cases h0 : u ≤ 0
  · simp [rampC2'', h0]
  · by_cases h1 : u ≤ 1
    · simp only [rampC2'', h0, h1, ↓reduceIte]
      have : 0 < u := not_le.mp h0
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
    · simp [rampC2'', h0, h1]

lemma rampC2'_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : rampC2' u = 0 := by
  simp [rampC2', hu]

lemma rampC2''_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : rampC2'' u = 0 := by
  simp [rampC2'', hu]

lemma hasDerivAt_rampC2 (u : ℝ) : HasDerivAt rampC2 (rampC2' u) u := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 - s ^ 4 / 2) (3 * t ^ 2 - 2 * t ^ 3) t := by
    intro t
    convert (((hasDerivAt_id' t).pow 3).sub (((hasDerivAt_id' t).pow 4).div_const 2)) using 1
    ring
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · have hev : rampC2 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by simp [rampC2, (mem_Iio.mp ht).le]
    convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [rampC2', hlt0.le]
  · have hleft : HasDerivWithinAt rampC2 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun t ht ↦ by simp [rampC2, show t ≤ 0 from ht]) (by simp [rampC2])
    have hright : HasDerivWithinAt rampC2 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 3 - s ^ 4 / 2) 0 (Ici 0) 0 := by
        simpa using (hp 0).hasDerivWithinAt
      have hev : (fun t ↦ rampC2 t) =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s ↦ s ^ 3 - s ^ 4 / 2 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [rampC2]
        · simp [rampC2, not_le.mpr hpos, ht.2.le]
      exact hd.congr_of_eventuallyEq hev (by simp [rampC2])
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [rampC2'] using hun
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hev : rampC2 =ᶠ[𝓝 u] fun s ↦ s ^ 3 - s ^ 4 / 2 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦ by
          simp [rampC2, not_le.mpr ht.1, ht.2.le]
      convert (hp u).congr_of_eventuallyEq hev using 1
      simp [rampC2', not_le.mpr hgt0, hlt1.le]
    · have hleft : HasDerivWithinAt rampC2 1 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 3 - s ^ 4 / 2) 1 (Iic 1) 1 := by
          convert (hp 1).hasDerivWithinAt using 1; norm_num
        have hev : rampC2 =ᶠ[𝓝[Iic (1 : ℝ)] 1] fun s ↦ s ^ 3 - s ^ 4 / 2 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
          simp [rampC2, not_le.mpr ht.1, ht.2]
        exact hd.congr_of_eventuallyEq hev (by simp [rampC2])
      have hright : HasDerivWithinAt rampC2 1 (Ici 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ s - 1 / 2) 1 (Ici 1) 1 := by
          simpa using ((hasDerivAt_id' 1).sub_const (1 / 2 : ℝ)).hasDerivWithinAt
        refine hd.congr (fun t ht ↦ ?_) (by simp [rampC2])
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
        · simp [rampC2]
        · simp [rampC2, not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      have hr : rampC2' 1 = 1 := by simp [rampC2']; norm_num
      rwa [hr]
    · have hev : rampC2 =ᶠ[𝓝 u] fun s ↦ s - 1 / 2 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [rampC2, not_le.mpr (zero_lt_one.trans (mem_Ioi.mp ht)), not_le.mpr (mem_Ioi.mp ht)]
      convert ((hasDerivAt_id' u).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq hev using 1
      simp [rampC2', not_le.mpr hgt0, not_le.mpr hgt1]

lemma hasDerivAt_rampC2' (u : ℝ) : HasDerivAt rampC2' (rampC2'' u) u := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
    intro t
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).sub
      (((hasDerivAt_id' t).pow 3).const_mul 2)) using 1
    ring
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · have hev : rampC2' =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by
        simp [rampC2', (mem_Iio.mp ht).le]
    convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [rampC2'', hlt0.le]
  · have hleft : HasDerivWithinAt rampC2' 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun t ht ↦ by simp [rampC2', show t ≤ 0 from ht]) (by simp [rampC2'])
    have hright : HasDerivWithinAt rampC2' 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Ici 0) 0 := by
        simpa using (hp 0).hasDerivWithinAt
      have hev : rampC2' =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [rampC2']
        · simp [rampC2', not_le.mpr hpos, ht.2.le]
      exact hd.congr_of_eventuallyEq hev (by simp [rampC2'])
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [rampC2''] using hun
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hev : rampC2' =ᶠ[𝓝 u] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦ by
          simp [rampC2', not_le.mpr ht.1, ht.2.le]
      convert (hp u).congr_of_eventuallyEq hev using 1
      simp [rampC2'', not_le.mpr hgt0, hlt1.le]
    · have hleft : HasDerivWithinAt rampC2' 0 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Iic 1) 1 := by
          convert (hp 1).hasDerivWithinAt using 1; norm_num
        have hev : rampC2' =ᶠ[𝓝[Iic (1 : ℝ)] 1] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
          simp [rampC2', not_le.mpr ht.1, ht.2]
        exact hd.congr_of_eventuallyEq hev (by simp [rampC2'])
      have hright : HasDerivWithinAt rampC2' 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun t ht ↦ ?_)
          (by simp [rampC2']; norm_num)
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
        · simp [rampC2']; norm_num
        · simp [rampC2', not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      simpa [rampC2''] using hun
    · have hev : rampC2' =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [rampC2', not_le.mpr (zero_lt_one.trans (mem_Ioi.mp ht)), not_le.mpr (mem_Ioi.mp ht)]
      convert (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev using 1
      simp [rampC2'', not_le.mpr hgt0, not_le.mpr hgt1]


lemma continuous_rampC2'' : Continuous rampC2'' := by
  have heq : rampC2'' = fun u ↦ 6 * unitClamp u * (1 - unitClamp u) := by
    ext u
    by_cases h0 : u ≤ 0
    · have hmin : min u 1 ≤ 0 := min_le_of_left_le h0
      simp [rampC2'', unitClamp, h0, hmin]
    · have hpos : 0 < u := not_le.mp h0
      by_cases h1 : u ≤ 1
      · simp [rampC2'', unitClamp, h0, h1, max_eq_left hpos.le]
      · have hgt : 1 < u := not_le.mp h1
        simp [rampC2'', unitClamp, h0, h1, min_eq_right hgt.le]
  rw [heq]
  unfold unitClamp
  fun_prop

lemma contDiff_rampC2 : ContDiff ℝ 2 rampC2 := by
  have hd2 : ContDiff ℝ 0 (deriv rampC2') := by
    have hfun : deriv rampC2' = rampC2'' := funext fun u ↦ (hasDerivAt_rampC2' u).deriv
    rw [hfun]
    exact contDiff_zero.mpr continuous_rampC2''
  have hd1 : ContDiff ℝ 1 (deriv rampC2) := by
    have hfun : deriv rampC2 = rampC2' := funext fun u ↦ (hasDerivAt_rampC2 u).deriv
    rw [hfun, show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hasDerivAt_rampC2' u).differentiableAt, fun h ↦ by simp at h, hd2⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_rampC2 u).differentiableAt, fun h ↦ by simp at h, hd1⟩

/-- Scaled `C²` convex regularization `ε * rampC2 (s / ε)` of `s ↦ max s 0`. -/
def convexPosApprox (ε s : ℝ) : ℝ := ε * rampC2 (s / ε)

lemma contDiff_convexPosApprox (ε : ℝ) : ContDiff ℝ 2 (convexPosApprox ε) :=
  contDiff_const.mul (contDiff_rampC2.comp (contDiff_id.div_const ε))

lemma convexPosApprox_zero_of_nonpos {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 0) :
    convexPosApprox ε s = 0 := by
  simp [convexPosApprox, rampC2_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le)]

lemma convexPosApprox_bounds {ε s : ℝ} (hε : 0 < ε) :
    max s 0 - ε / 2 ≤ convexPosApprox ε s ∧ convexPosApprox ε s ≤ max s 0 := by
  have hb := rampC2_bounds (s / ε)
  have h1 := mul_le_mul_of_nonneg_left hb.1 hε.le
  have h2 := mul_le_mul_of_nonneg_left hb.2 hε.le
  have hmax : ε * max (s / ε) 0 = max s 0 := by
    by_cases hs : 0 ≤ s
    · rw [max_eq_left (div_nonneg hs hε.le), max_eq_left hs]
      field_simp [hε.ne']
    · have hs' : s ≤ 0 := (not_le.mp hs).le
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hs' hε.le), max_eq_right hs', mul_zero]
  dsimp only [convexPosApprox]
  rw [mul_sub, hmax] at h1
  rw [hmax] at h2
  exact ⟨by linarith, h2⟩

lemma hasDerivAt_convexPosApprox {ε s : ℝ} (hε : 0 < ε) :
    HasDerivAt (convexPosApprox ε) (rampC2' (s / ε)) s := by
  refine (((hasDerivAt_rampC2 (s / ε)).comp s ((hasDerivAt_id' s).div_const ε)).const_mul
    ε).congr_deriv ?_
  field_simp [hε.ne']

lemma hasDerivAt_deriv_convexPosApprox (ε s : ℝ) :
    HasDerivAt (fun t ↦ rampC2' (t / ε)) (ε⁻¹ * rampC2'' (s / ε)) s := by
  refine ((hasDerivAt_rampC2' (s / ε)).comp s ((hasDerivAt_id' s).div_const ε)).congr_deriv ?_
  rw [mul_comm, one_div]

lemma spatialLaplacian_comp_convex_le {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ'' : ∀ s, 0 ≤ deriv (deriv φ) s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    deriv φ (u x) * Laplacian.laplacian u x ≤ Laplacian.laplacian (φ ∘ u) x := by
  have hcd_comp : ContDiffAt ℝ 2 (φ ∘ u) x := hφ.contDiffAt.comp x hu
  have hdiff_u : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdiff2_u : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff_comp : DifferentiableAt ℝ (fderiv ℝ (φ ∘ u)) x :=
    (hcd_comp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hev_fderiv : fderiv ℝ (φ ∘ u) =ᶠ[𝓝 x] fun y ↦ deriv φ (u y) • fderiv ℝ u y := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    have huy : DifferentiableAt ℝ u y :=
      ((hU_cd.mono hVU y hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt (by norm_num)
    exact ((hφ.differentiable (by decide) (u y)).hasDerivAt.comp_hasFDerivAt y
      huy.hasFDerivAt).fderiv
  have hφ' : ContDiff ℝ 1 (deriv φ) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv] at hφ
    exact hφ.2.2
  have hs_scal : HasFDerivAt (fun y ↦ deriv φ (u y))
      (deriv (deriv φ) (u x) • fderiv ℝ u x) x :=
    (hφ'.differentiable (by decide) (u x)).hasDerivAt.comp_hasFDerivAt x hdiff_u.hasFDerivAt
  let hs_prod := (hs_scal.smul hdiff2_u.hasFDerivAt).congr_of_eventuallyEq hev_fderiv
  rw [laplacian_eq_sum_fderiv_fderiv hdiff_comp,
    laplacian_eq_sum_fderiv_fderiv hdiff2_u, hs_prod.fderiv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsq : 0 ≤ deriv (deriv φ) (u x) *
      (fderiv ℝ u x (EuclideanSpace.single i 1) * fderiv ℝ u x (EuclideanSpace.single i 1)) :=
    mul_nonneg (hφ'' (u x)) (mul_self_nonneg _)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  linarith

lemma second_fderiv_convexPosApprox_comp {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fderiv ℝ fun y ↦ convexPosApprox ε (u y)) x =
      ((ε⁻¹ * rampC2'' (u x / ε)) • fderiv ℝ u x).smulRight (fderiv ℝ u x) +
        rampC2' (u x / ε) • fderiv ℝ (fderiv ℝ u) x := by
  have hdiff_u : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdiff2_u : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hev_fderiv : fderiv ℝ (fun y ↦ convexPosApprox ε (u y)) =ᶠ[𝓝 x]
      fun y ↦ rampC2' (u y / ε) • fderiv ℝ u y := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    have huy : DifferentiableAt ℝ u y :=
      ((hU_cd.mono hVU y hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt (by norm_num)
    exact ((hasDerivAt_convexPosApprox hε).comp_hasFDerivAt y huy.hasFDerivAt).fderiv
  have hs_scal : HasFDerivAt (fun y ↦ rampC2' (u y / ε))
      ((ε⁻¹ * rampC2'' (u x / ε)) • fderiv ℝ u x) x :=
    (hasDerivAt_deriv_convexPosApprox ε (u x)).comp_hasFDerivAt x hdiff_u.hasFDerivAt
  let hs_prod := (hs_scal.smul hdiff2_u.hasFDerivAt).congr_of_eventuallyEq hev_fderiv
  rw [hs_prod.fderiv]
  ext v w
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma spatialLaplacian_convexPosApprox_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    rampC2' (u x / ε) * Laplacian.laplacian u x ≤
      Laplacian.laplacian (fun y ↦ convexPosApprox ε (u y)) x := by
  have hd_eq : deriv (convexPosApprox ε) (u x) = rampC2' (u x / ε) :=
    (hasDerivAt_convexPosApprox hε).deriv
  have hd2 : ∀ s, 0 ≤ deriv (deriv (convexPosApprox ε)) s := by
    intro s
    have hfun : deriv (convexPosApprox ε) = fun t ↦ rampC2' (t / ε) :=
      funext fun t ↦ (hasDerivAt_convexPosApprox hε).deriv
    rw [hfun, (hasDerivAt_deriv_convexPosApprox ε s).deriv]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (rampC2''_nonneg _)
  simpa [Function.comp_def, hd_eq] using
    spatialLaplacian_comp_convex_le (contDiff_convexPosApprox ε) hd2 hu

/-! ### 1b. Compactly Supported `C¹` Time Mollifier -/

/-- Normalized `C¹` mollifier supported on `[0, 1]`. -/
def mollC1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 30 * u ^ 2 * (1 - u) ^ 2 else 0

/-- Derivative of `mollC1`. -/
def mollC1' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 60 * u * (1 - u) * (1 - 2 * u) else 0

lemma mollC1_nonneg (u : ℝ) : 0 ≤ mollC1 u := by
  by_cases h0 : u ≤ 0
  · simp [mollC1, h0]
  · by_cases h1 : u ≤ 1
    · simp only [mollC1, h0, h1, ↓reduceIte]; positivity
    · simp [mollC1, h0, h1]

lemma mollC1_eq_zero_of_not_mem {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) : mollC1 u = 0 := by
  rcases hu with h0 | h1
  · simp [mollC1, h0]
  · rcases h1.eq_or_lt with rfl | hgt
    · simp [mollC1]
    · simp [mollC1, not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]

lemma continuous_mollC1' : Continuous mollC1' := by
  have heq : mollC1' = fun u ↦ 60 * unitClamp u * (1 - unitClamp u) * (1 - 2 * unitClamp u) := by
    ext u
    by_cases h0 : u ≤ 0
    · have hmin : min u 1 ≤ 0 := min_le_of_left_le h0
      simp [mollC1', unitClamp, h0, hmin]
    · have hpos : 0 < u := not_le.mp h0
      by_cases h1 : u ≤ 1
      · simp [mollC1', unitClamp, h0, h1, max_eq_left hpos.le]
      · have hgt : 1 < u := not_le.mp h1
        simp [mollC1', unitClamp, h0, h1, min_eq_right hgt.le]
  rw [heq]
  unfold unitClamp
  fun_prop

lemma hasDerivAt_mollC1 (u : ℝ) : HasDerivAt mollC1 (mollC1' u) u := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2)
      (60 * t * (1 - t) * (1 - 2 * t)) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).pow 2).const_mul 30
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2
    convert h1.mul h2 using 1
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · have hev : mollC1 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by
        simp [mollC1, (mem_Iio.mp ht).le]
    convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [mollC1', hlt0.le]
  · have hleft : HasDerivWithinAt mollC1 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun t ht ↦ by simp [mollC1, show t ≤ 0 from ht]) (by simp [mollC1])
    have hright : HasDerivWithinAt mollC1 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 (Ici 0) 0 := by
        simpa using (hp 0).hasDerivWithinAt
      have hev : mollC1 =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [mollC1]
        · simp [mollC1, not_le.mpr hpos, ht.2.le]
      exact hd.congr_of_eventuallyEq hev (by simp [mollC1])
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [mollC1'] using hun
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hev : mollC1 =ᶠ[𝓝 u] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦ by
          simp [mollC1, not_le.mpr ht.1, ht.2.le]
      convert (hp u).congr_of_eventuallyEq hev using 1
      simp [mollC1', not_le.mpr hgt0, hlt1.le]
    · have hleft : HasDerivWithinAt mollC1 0 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 (Iic 1) 1 := by
          convert (hp 1).hasDerivWithinAt using 1; norm_num
        have hev : mollC1 =ᶠ[𝓝[Iic (1 : ℝ)] 1] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
          simp [mollC1, not_le.mpr ht.1, ht.2]
        exact hd.congr_of_eventuallyEq hev (by simp [mollC1])
      have hright : HasDerivWithinAt mollC1 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun t ht ↦ ?_)
          (by simp [mollC1])
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
        · simp [mollC1]
        · simp [mollC1, not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      simpa [mollC1'] using hun
    · have hev : mollC1 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [mollC1, not_le.mpr (zero_lt_one.trans (mem_Ioi.mp ht)), not_le.mpr (mem_Ioi.mp ht)]
      convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
      simp [mollC1', not_le.mpr hgt0, not_le.mpr hgt1]

lemma continuous_mollC1 : Continuous mollC1 :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_mollC1 u).continuousAt

lemma integral_mollC1 : ∫ u in (0 : ℝ)..1, mollC1 u = 1 := by
  have heq : EqOn mollC1 (fun u : ℝ ↦ 30 * u ^ 2 * (1 - u) ^ 2) (Icc 0 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hpos
    · simp [mollC1]
    · simp [mollC1, not_le.mpr hpos, hu.2]
  rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le zero_le_one] using heq)]
  let P : ℝ → ℝ := fun u ↦ 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5
  have hP : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P (30 * u ^ 2 * (1 - u) ^ 2) u := by
    intro u _
    have hp := ((((hasDerivAt_id' u).pow 3).const_mul 10).sub
      (((hasDerivAt_id' u).pow 4).const_mul 15)).add (((hasDerivAt_id' u).pow 5).const_mul 6)
    convert hp using 1
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((by fun_prop : Continuous fun u : ℝ ↦ 30 * u ^ 2 * (1 - u) ^ 2).intervalIntegrable 0 1)
  rw [hint]
  norm_num [P]

lemma intervalIntegral_eq_zero_of_eqOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ r ∈ uIcc a b, f r = 0) : ∫ r in a..b, f r = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hf, intervalIntegral.integral_zero]

lemma integral_inv_delta_mollC1_le {τ_lo τ₀ t δ : ℝ} (hδ : 0 < δ) :
    ∫ r in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - r) / δ) ≤ 1 := by
  rcases le_or_gt τ_lo τ₀ with hle | hgt
  · have hcont : Continuous fun r ↦ δ⁻¹ * mollC1 ((t - r) / δ) :=
      continuous_const.mul
        (continuous_mollC1.comp ((continuous_const.sub continuous_id).div_const δ))
    have hnonneg : ∀ r : ℝ, 0 ≤ δ⁻¹ * mollC1 ((t - r) / δ) :=
      fun r ↦ mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
    have hmono : ∫ r in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - r) / δ) ≤
        ∫ r in (min τ_lo (t - δ))..(max τ₀ t), δ⁻¹ * mollC1 ((t - r) / δ) := by
      rw [intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_of_le ((min_le_left _ _).trans (hle.trans (le_max_left _ _)))]
      exact setIntegral_mono_set
        (hcont.integrableOn_Ioc) (Eventually.of_forall hnonneg)
        (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc (min_le_left _ _) (le_max_left _ _) h)
    refine hmono.trans_eq ?_
    have ha : ∫ r in (min τ_lo (t - δ))..(t - δ), δ⁻¹ * mollC1 ((t - r) / δ) = 0 := by
      refine intervalIntegral_eq_zero_of_eqOn fun r hr ↦ ?_
      rw [uIcc_of_le (min_le_right _ _)] at hr
      have hge1 : 1 ≤ (t - r) / δ := by rw [le_div_iff₀ hδ]; linarith [hr.2]
      simp [mollC1_eq_zero_of_not_mem (Or.inr hge1)]
    have hc : ∫ r in t..(max τ₀ t), δ⁻¹ * mollC1 ((t - r) / δ) = 0 := by
      refine intervalIntegral_eq_zero_of_eqOn fun r hr ↦ ?_
      rw [uIcc_of_le (le_max_right _ _)] at hr
      have hle0 : (t - r) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hδ.le
      simp [mollC1_eq_zero_of_not_mem (Or.inl hle0)]
    have hb : ∫ r in (t - δ)..t, δ⁻¹ * mollC1 ((t - r) / δ) = 1 := by
      have hc0 : ∫ r in (t - δ)..t, δ⁻¹ * mollC1 ((t - r) / δ) =
          δ⁻¹ * ∫ r in (t - δ)..t, mollC1 ((t - r) / δ) := intervalIntegral.integral_const_mul _ _
      rw [hc0]
      have hsub : ∫ r in (t - δ)..t, mollC1 ((t - r) / δ) = ∫ u in (0 : ℝ)..δ, mollC1 (u / δ) := by
        have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ mollC1 (u / δ)) t
          (a := t - δ) (b := t)
        simpa [sub_sub_cancel] using hc
      rw [hsub]
      have hdiv : ∫ u in (0 : ℝ)..δ, mollC1 (u / δ) = δ * ∫ u in (0 : ℝ)..1, mollC1 u := by
        have h := intervalIntegral.integral_comp_div mollC1 hδ.ne' (a := (0 : ℝ)) (b := δ)
        simpa [div_self hδ.ne'] using h
      rw [hdiv, integral_mollC1]
      field_simp [hδ.ne']
    have hI : ∀ a b, IntervalIntegrable (fun r ↦ δ⁻¹ * mollC1 ((t - r) / δ)) volume a b :=
      fun a b ↦ hcont.intervalIntegrable a b
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hI (min τ_lo (t - δ)) (t - δ)) (hI (t - δ) t)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hI (min τ_lo (t - δ)) t) (hI t (max τ₀ t))
    linarith
  · rw [intervalIntegral.integral_symm]
    have hnonneg : 0 ≤ ∫ r in τ₀..τ_lo, δ⁻¹ * mollC1 ((t - r) / δ) :=
      intervalIntegral.integral_nonneg hgt.le fun r _ ↦
        mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
    linarith

lemma integral_inv_delta_mollC1_eq_one {τ_lo τ₀ t δ : ℝ} (hδ : 0 < δ)
    (hlo : τ_lo + δ ≤ t) (hhi : t ≤ τ₀) :
    ∫ r in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - r) / δ) = 1 := by
  have hcont : Continuous fun r ↦ δ⁻¹ * mollC1 ((t - r) / δ) :=
    continuous_const.mul (continuous_mollC1.comp ((continuous_const.sub continuous_id).div_const δ))
  have ha : ∫ r in τ_lo..(t - δ), δ⁻¹ * mollC1 ((t - r) / δ) = 0 := by
    refine intervalIntegral_eq_zero_of_eqOn fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr
    have hge1 : 1 ≤ (t - r) / δ := by rw [le_div_iff₀ hδ]; linarith [hr.2]
    simp [mollC1_eq_zero_of_not_mem (Or.inr hge1)]
  have hc : ∫ r in t..τ₀, δ⁻¹ * mollC1 ((t - r) / δ) = 0 := by
    refine intervalIntegral_eq_zero_of_eqOn fun r hr ↦ ?_
    rw [uIcc_of_le hhi] at hr
    have hle0 : (t - r) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hδ.le
    simp [mollC1_eq_zero_of_not_mem (Or.inl hle0)]
  have hb : ∫ r in (t - δ)..t, δ⁻¹ * mollC1 ((t - r) / δ) = 1 := by
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∫ r in (t - δ)..t, mollC1 ((t - r) / δ) = ∫ u in (0 : ℝ)..δ, mollC1 (u / δ) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ mollC1 (u / δ)) t
        (a := t - δ) (b := t)
      simpa [sub_sub_cancel] using hc
    rw [hsub]
    have hdiv : ∫ u in (0 : ℝ)..δ, mollC1 (u / δ) = δ * ∫ u in (0 : ℝ)..1, mollC1 u := by
      have h := intervalIntegral.integral_comp_div mollC1 hδ.ne' (a := (0 : ℝ)) (b := δ)
      simpa [div_self hδ.ne'] using h
    rw [hdiv, integral_mollC1]
    field_simp [hδ.ne']
  have hI : ∀ a b, IntervalIntegrable (fun r ↦ δ⁻¹ * mollC1 ((t - r) / δ)) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hI τ_lo (t - δ)) (hI (t - δ) t)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hI τ_lo t) (hI t τ₀)
  linarith


end PDEBase.Parabolic.LocalSubsolutionEstimates

end
