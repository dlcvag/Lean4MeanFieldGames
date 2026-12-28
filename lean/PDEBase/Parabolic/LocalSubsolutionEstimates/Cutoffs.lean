/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic
import PDEBase.Parabolic.LocalSubsolutionEstimates.CenteredCube

/-!
# Smooth `C²` cutoffs for local parabolic estimates

Compactly supported `C²` spatial cutoffs on axis-aligned cubes of `ℝⁿ`, and `C²` time cutoffs,
with quantitative bounds on gradient, Laplacian and time derivative.  They localize the
mean-value inequality for subsolutions of the heat equation.

## Main declarations

* `PDEBase.Parabolic.LocalSubsolutionEstimates.spatialCutoff`: a `C²` cutoff equal to `1` on the
  cube of half-side `L / 2` and supported in the cube of half-side `3 L / 4`.
* `PDEBase.Parabolic.LocalSubsolutionEstimates.timeCutoff`: a `C²` cutoff in time.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Quintic smooth step from `0` to `1` on `[0, 1]`. -/
def stepC2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 else 1

/-- Derivative of `stepC2`. -/
def stepC2' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 30 * u ^ 2 * (1 - u) ^ 2 else 0

/-- Second derivative of `stepC2`. -/
def stepC2'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 60 * u * (1 - u) * (1 - 2 * u) else 0

lemma stepC2_zero {u : ℝ} (hu : u ≤ 0) : stepC2 u = 0 := by simp [stepC2, hu]

lemma stepC2_one {u : ℝ} (hu : 1 ≤ u) : stepC2 u = 1 := by
  rcases hu.eq_or_lt with rfl | hgt
  · simp [stepC2]; norm_num
  · simp [stepC2, not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]

lemma stepC2'_zero_outer {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) : stepC2' u = 0 := by
  rcases hu with h0 | h1
  · simp [stepC2', h0]
  · rcases h1.eq_or_lt with rfl | hgt
    · simp [stepC2']
    · simp [stepC2', not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]

lemma stepC2_bounds (u : ℝ) : 0 ≤ stepC2 u ∧ stepC2 u ≤ 1 := by
  by_cases h0 : u ≤ 0
  · simp [stepC2, h0]
  · have hpos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [stepC2, h0, h1, ↓reduceIte]
      have hlo : 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 =
          u ^ 3 * (6 * (u - 5 / 4) ^ 2 + 5 / 8) := by ring
      have hhi : 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) =
          (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
      have h1a : 0 ≤ 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by rw [hlo]; positivity
      have h1b : 0 ≤ 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) := by
        rw [hhi]
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) 3) (by positivity)
      exact ⟨h1a, by linarith⟩
    · simp [stepC2, h0, h1]

lemma stepC2'_bounds (u : ℝ) : 0 ≤ stepC2' u ∧ stepC2' u ≤ 30 := by
  by_cases h0 : u ≤ 0
  · simp [stepC2', h0]
  · have hpos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [stepC2', h0, h1, ↓reduceIte]
      have hsq1 : u ^ 2 ≤ 1 := by nlinarith
      have hsq2 : (1 - u) ^ 2 ≤ 1 := by nlinarith
      exact ⟨by positivity, by nlinarith⟩
    · simp [stepC2', h0, h1]

lemma continuous_stepC2'' : Continuous stepC2'' := by
  have heq : stepC2'' =
      fun u ↦ 60 * unitClamp u * (1 - unitClamp u) * (1 - 2 * unitClamp u) := by
    ext u
    by_cases h0 : u ≤ 0
    · simp [stepC2'', unitClamp, h0, min_le_of_left_le h0]
    · have hpos : 0 < u := not_le.mp h0
      by_cases h1 : u ≤ 1
      · simp [stepC2'', unitClamp, h0, h1, max_eq_left hpos.le]
      · have hgt : 1 < u := not_le.mp h1
        simp [stepC2'', unitClamp, h0, h1, min_eq_right hgt.le]
  rw [heq]
  exact ((continuous_const.mul continuous_unitClamp).mul
    (continuous_const.sub continuous_unitClamp)).mul
    (continuous_const.sub (continuous_const.mul continuous_unitClamp))

lemma hasDerivAt_stepC2 (u : ℝ) : HasDerivAt stepC2 (stepC2' u) u := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
      (30 * t ^ 2 * (1 - t) ^ 2) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t :=
      (ht.mul ht).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; ring)
    have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((1 * t + t * 1) * t + t ^ 2 * 1) t :=
      (ht2.mul ht).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; ring)
    have ht4 : HasDerivAt (fun s : ℝ ↦ s ^ 4)
        (((1 * t + t * 1) * t + t ^ 2 * 1) * t + t ^ 3 * 1) t :=
      (ht3.mul ht).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; ring)
    have ht5 : HasDerivAt (fun s : ℝ ↦ s ^ 5)
        ((((1 * t + t * 1) * t + t ^ 2 * 1) * t + t ^ 3 * 1) * t + t ^ 4 * 1) t :=
      (ht4.mul ht).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; ring)
    have hd := ((ht3.const_mul 10).sub (ht4.const_mul 15)).add (ht5.const_mul 6)
    convert hd using 1; ring
  have hstep1 : stepC2 1 = 1 := stepC2_one le_rfl
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · have hev : stepC2 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by simp [stepC2, (mem_Iio.mp ht).le]
    convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [stepC2', hlt0.le]
  · have hleft : HasDerivWithinAt stepC2 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun t ht ↦ by simp [stepC2, show t ≤ 0 from ht]) (by simp [stepC2])
    have hright : HasDerivWithinAt stepC2 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) 0
          (Ici 0) 0 := by simpa using (hp 0).hasDerivWithinAt
      have hev : stepC2 =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [stepC2]
        · simp [stepC2, not_le.mpr hpos, ht.2.le]
      exact hd.congr_of_eventuallyEq hev (by simp [stepC2])
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [stepC2'] using hun
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hev : stepC2 =ᶠ[𝓝 u] fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦ by
          simp [stepC2, not_le.mpr ht.1, ht.2.le]
      convert (hp u).congr_of_eventuallyEq hev using 1
      simp [stepC2', not_le.mpr hgt0, hlt1.le]
    · have hleft : HasDerivWithinAt stepC2 0 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) 0
            (Iic 1) 1 := by convert (hp 1).hasDerivWithinAt using 1; norm_num
        have hev : stepC2 =ᶠ[𝓝[Iic (1 : ℝ)] 1] fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
          simp [stepC2, not_le.mpr ht.1, ht.2]
        exact hd.congr_of_eventuallyEq hev (by rw [hstep1]; norm_num)
      have hright : HasDerivWithinAt stepC2 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun t ht ↦ ?_) hstep1
        exact stepC2_one ht
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      simpa [stepC2'] using hun
    · have hev : stepC2 =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [stepC2, not_le.mpr (zero_lt_one.trans (mem_Ioi.mp ht)), not_le.mpr (mem_Ioi.mp ht)]
      convert (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev using 1
      simp [stepC2', not_le.mpr hgt0, not_le.mpr hgt1]

lemma hasDerivAt_stepC2' (u : ℝ) : HasDerivAt stepC2' (stepC2'' u) u := by
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2)
      (60 * t * (1 - t) * (1 - 2 * t)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t :=
      (ht.mul ht).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; ring)
    have h1 := ht2.const_mul 30
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub ht
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) ((0 - 1) * (1 - t) + (1 - t) * (0 - 1)) t :=
      (hsub.mul hsub).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply]; ring)
    convert h1.mul h2 using 1
    ring
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · have hev : stepC2' =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun t ht ↦ by
        simp [stepC2', (mem_Iio.mp ht).le]
    convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [stepC2'', hlt0.le]
  · have hleft : HasDerivWithinAt stepC2' 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun t ht ↦ by simp [stepC2', show t ≤ 0 from ht]) (by simp [stepC2'])
    have hright : HasDerivWithinAt stepC2' 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 (Ici 0) 0 := by
        simpa using (hp 0).hasDerivWithinAt
      have hev : stepC2' =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
        filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [stepC2']
        · simp [stepC2', not_le.mpr hpos, ht.2.le]
      exact hd.congr_of_eventuallyEq hev (by simp [stepC2'])
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [stepC2''] using hun
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hev : stepC2' =ᶠ[𝓝 u] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt0 hlt1) fun t ht ↦ by
          simp [stepC2', not_le.mpr ht.1, ht.2.le]
      convert (hp u).congr_of_eventuallyEq hev using 1
      simp [stepC2'', not_le.mpr hgt0, hlt1.le]
    · have hleft : HasDerivWithinAt stepC2' 0 (Iic 1) 1 := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ 30 * s ^ 2 * (1 - s) ^ 2) 0 (Iic 1) 1 := by
          convert (hp 1).hasDerivWithinAt using 1; norm_num
        have hev : stepC2' =ᶠ[𝓝[Iic (1 : ℝ)] 1] fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2 := by
          filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
          simp [stepC2', not_le.mpr ht.1, ht.2]
        exact hd.congr_of_eventuallyEq hev (by simp [stepC2'])
      have hright : HasDerivWithinAt stepC2' 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun t ht ↦ ?_)
          (by simp [stepC2'])
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
        · simp [stepC2']
        · simp [stepC2', not_le.mpr (zero_lt_one.trans hgt), not_le.mpr hgt]
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      simpa [stepC2''] using hun
    · have hev : stepC2' =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [stepC2', not_le.mpr (zero_lt_one.trans (mem_Ioi.mp ht)), not_le.mpr (mem_Ioi.mp ht)]
      convert (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev using 1
      simp [stepC2'', not_le.mpr hgt0, not_le.mpr hgt1]

lemma contDiff_stepC2 : ContDiff ℝ 2 stepC2 := by
  have hd2 : ContDiff ℝ 0 (deriv stepC2') := by
    have hfun : deriv stepC2' = stepC2'' := funext fun u ↦ (hasDerivAt_stepC2' u).deriv
    rw [hfun]
    exact contDiff_zero.mpr continuous_stepC2''
  have hd1 : ContDiff ℝ 1 (deriv stepC2) := by
    have hfun : deriv stepC2 = stepC2' := funext fun u ↦ (hasDerivAt_stepC2 u).deriv
    rw [hfun, show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hasDerivAt_stepC2' u).differentiableAt, fun h ↦ by simp at h, hd2⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_stepC2 u).differentiableAt, fun h ↦ by simp at h, hd1⟩

/-- A smooth one-dimensional bump, `1` near the origin. -/
def flatBump1D (u : ℝ) : ℝ :=
  stepC2 (4 * u + 3) * stepC2 (3 - 4 * u)

lemma contDiff_flatBump1D : ContDiff ℝ 2 flatBump1D :=
  (contDiff_stepC2.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_stepC2.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma flatBump1D_bounds (u : ℝ) : 0 ≤ flatBump1D u ∧ flatBump1D u ≤ 1 :=
  ⟨mul_nonneg (stepC2_bounds _).1 (stepC2_bounds _).1,
    calc flatBump1D u = stepC2 (4 * u + 3) * stepC2 (3 - 4 * u) := rfl
      _ ≤ 1 * 1 := mul_le_mul (stepC2_bounds _).2 (stepC2_bounds _).2 (stepC2_bounds _).1
          zero_le_one
      _ = 1 := one_mul 1⟩

lemma flatBump1D_one {u : ℝ} (hu : |u| ≤ 1 / 2) : flatBump1D u = 1 := by
  have hab := abs_le.mp hu
  dsimp only [flatBump1D]
  rw [stepC2_one (by linarith), stepC2_one (by linarith), mul_one]

lemma flatBump1D_zero {u : ℝ} (hu : 3 / 4 ≤ |u|) : flatBump1D u = 0 := by
  dsimp only [flatBump1D]
  rcases le_or_gt 0 u with hnn | hneg
  · rw [abs_of_nonneg hnn] at hu
    rw [show stepC2 (3 - 4 * u) = 0 from stepC2_zero (by linarith), mul_zero]
  · rw [abs_of_neg hneg] at hu
    rw [show stepC2 (4 * u + 3) = 0 from stepC2_zero (by linarith), zero_mul]

/-- The unit smooth cutoff of the centered cube. -/
def unitSpatialCutoff (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, flatBump1D (z i)

lemma contDiff_unitSpatialCutoff (n : ℕ) : ContDiff ℝ 2 (unitSpatialCutoff n) := by
  unfold unitSpatialCutoff
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, flatBump1D (z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s has ih =>
      simp only [Finset.prod_insert has]
      exact (contDiff_flatBump1D.comp (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff).mul ih
  exact hprod Finset.univ

lemma unitSpatialCutoff_bounds (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ unitSpatialCutoff n z ∧ unitSpatialCutoff n z ≤ 1 := by
  unfold unitSpatialCutoff
  refine ⟨Finset.prod_nonneg fun i _ ↦ (flatBump1D_bounds _).1, ?_⟩
  have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, flatBump1D (z i)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact (mul_le_mul (flatBump1D_bounds (z a)).2 ih
        (Finset.prod_nonneg fun i _ ↦ (flatBump1D_bounds _).1) zero_le_one).trans (by norm_num)
  exact hprod Finset.univ

lemma unitSpatialCutoff_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∀ i : Fin n, |z i| ≤ 1 / 2) :
    unitSpatialCutoff n z = 1 :=
  Finset.prod_eq_one fun i _ ↦ flatBump1D_one (hz i)

lemma unitSpatialCutoff_zero {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∃ i : Fin n, 3 / 4 ≤ |z i|) :
    unitSpatialCutoff n z = 0 := by
  obtain ⟨i, hi⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (flatBump1D_zero hi)

lemma contDiff_grad_laplacian_comp_affine {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (c • y + v₀)) :
    ContDiffAt ℝ 2 (fun z ↦ g (c • z + v₀)) y ∧
      gradient (fun z ↦ g (c • z + v₀)) y = c • gradient g (c • y + v₀) ∧
      Laplacian.laplacian (fun z ↦ g (c • z + v₀)) y = c ^ 2 *
          Laplacian.laplacian g (c • y + v₀) := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ c • z + v₀
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_id.const_smul c).add contDiff_const
  have hcomp_cd : ContDiffAt ℝ 2 (fun z ↦ g (φ z)) y := hg.comp y hφ_cd.contDiffAt
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hφ_fd : ∀ z, HasFDerivAt φ A z := fun z ↦ by
    simpa [A, φ] using ((hasFDerivAt_id z).const_smul c).add_const v₀
  have hgrad : gradient (fun z ↦ g (φ z)) y = c • gradient g (φ y) := by
    have hfd := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp y (hφ_fd y)).fderiv
    change fderiv ℝ (fun z ↦ g (φ z)) y = _ at hfd
    have hsm : fderiv ℝ (fun z ↦ g (φ z)) y = c • fderiv ℝ g (φ y) := by
      rw [hfd]
      ext v
      simp [A, φ]
    rw [gradient, gradient, hsm, map_smul]
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hV_pre : φ ⁻¹' V ∈ 𝓝 y :=
    hφ_cd.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hyV)
  have hev : fderiv ℝ (fun w ↦ g (φ w)) =ᶠ[𝓝 y] fun w ↦ c • fderiv ℝ g (φ w) := by
    filter_upwards [hV_pre] with w hw
    have hgw : DifferentiableAt ℝ g (φ w) :=
      ((hU_cd.mono hVU (φ w) hw).contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by norm_num)
    have hcmp := hgw.hasFDerivAt.comp w (hφ_fd w)
    change fderiv ℝ (g ∘ φ) w = _
    rw [hcmp.fderiv]
    ext v
    simp [A]
  have hdf_g : DifferentiableAt ℝ (fderiv ℝ g) (φ y) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsec := ((hdf_g.hasFDerivAt.comp y (hφ_fd y)).const_smul c).congr_of_eventuallyEq hev
  have hdiff2_comp : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ g (φ z))) y :=
    (hcomp_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨hcomp_cd, hgrad, ?_⟩
  rw [laplacian_eq_sum_fderiv_fderiv hdiff2_comp,
    laplacian_eq_sum_fderiv_fderiv hdf_g, hsec.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_comp,
    Function.comp_apply, Pi.smul_apply, smul_eq_mul, A, ContinuousLinearMap.id_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

lemma unitSpatialCutoff_deriv_bounds (n : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖gradient (unitSpatialCutoff n) z‖ ≤ M₁) ∧
      (∀ z : EuclideanSpace ℝ (Fin n), |Laplacian.laplacian (unitSpatialCutoff n) z| ≤ M₂) := by
  have hcd := contDiff_unitSpatialCutoff n
  have hgrad_cont : Continuous (gradient (unitSpatialCutoff n)) := by
    have heq : gradient (unitSpatialCutoff n) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
            fderiv ℝ (unitSpatialCutoff n) :=
      funext fun z ↦ by simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hcd.continuous_fderiv (by norm_num))
  have hlap_cont : Continuous (Laplacian.laplacian (unitSpatialCutoff n)) := by
    have hdiff : ∀ z, DifferentiableAt ℝ (fderiv ℝ (unitSpatialCutoff n)) z :=
      fun z ↦ (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) z
    have heq : Laplacian.laplacian (unitSpatialCutoff n) =
        ∑ i : Fin n, fun z ↦ fderiv ℝ (fderiv ℝ (unitSpatialCutoff n)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      ext z; rw [laplacian_eq_sum_fderiv_fderiv (hdiff z)]; simp
    rw [heq]
    refine Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
      continuous_const fun i _ ↦ ?_
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    exact (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ei).continuous.comp
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)))
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_centeredCube (0 : EuclideanSpace ℝ (Fin n)) 1).bddAbove_image
        hgrad_cont.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_centeredCube (0 : EuclideanSpace ℝ (Fin n)) 1).bddAbove_image
        hlap_cont.abs.continuousOn
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      centeredCube n (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_centeredCube_iff]; intro i; norm_num
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ ⟨0, h0_mem, rfl⟩)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ ⟨0, h0_mem, rfl⟩)
  have houter : ∀ z : EuclideanSpace ℝ (Fin n), z ∉ centeredCube n (0 : EuclideanSpace ℝ (Fin n)) 1
      →
      unitSpatialCutoff n =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    rw [mem_centeredCube_iff] at hz
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    simp only [PiLp.zero_apply, zero_sub, zero_add] at hi
    have hgt : (3 / 4 : ℝ) < |z i| := by
      rcases lt_or_ge (z i) (-1) with hlt | hge
      · have : 1 < |z i| := by rw [abs_of_neg (by linarith)]; linarith
        linarith
      · have hgt1 : 1 < z i := hi hge
        have : 1 < |z i| := by rw [abs_of_pos (by linarith)]; linarith
        linarith
    have hopen : IsOpen {u : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) < |u i|} :=
      isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
    filter_upwards [hopen.mem_nhds hgt] with u hu
    exact unitSpatialCutoff_zero ⟨i, hu.le⟩
  refine ⟨M₁, M₂, hM₁_nn, hM₂_nn, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ centeredCube n (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact hM₁ ⟨z, hz, rfl⟩
    · rw [gradient_eq_zero_of_eventually_zero (houter z hz), norm_zero]; exact hM₁_nn
  · by_cases hz : z ∈ centeredCube n (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact hM₂ ⟨z, hz, rfl⟩
    · rw [laplacian_eq_zero_of_eventually_zero (houter z hz), abs_zero]; exact hM₂_nn

/-- Smooth `C²` spatial cutoff supported in `centeredCube n x₀ ((3 / 4) * L)` and `= 1` on
`centeredCube n x₀ (L / 2)`. -/
def spatialCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ
    :=
  unitSpatialCutoff n (L⁻¹ • (y - x₀))

lemma contDiff_spatialCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    ContDiff ℝ 2 (spatialCutoff x₀ L) :=
  (contDiff_unitSpatialCutoff n).comp ((contDiff_id.sub contDiff_const).const_smul L⁻¹)

lemma spatialCutoff_bounds {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialCutoff x₀ L y ∧ spatialCutoff x₀ L y ≤ 1 :=
  unitSpatialCutoff_bounds n _

lemma spatialCutoff_one_inner {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 < L)
    (hy : ∀ i : Fin n, |y i - x₀ i| ≤ L / 2) : spatialCutoff x₀ L y = 1 := by
  refine unitSpatialCutoff_one fun i ↦ ?_
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  rw [← div_eq_inv_mul, div_le_iff₀ hL]
  linarith [hy i]

lemma spatialCutoff_zero_outer {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 < L)
    (hy : ∃ i : Fin n, (3 / 4 : ℝ) * L ≤ |y i - x₀ i|) : spatialCutoff x₀ L y = 0 := by
  obtain ⟨i, hi⟩ := hy
  refine unitSpatialCutoff_zero ⟨i, ?_⟩
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  rw [← div_eq_inv_mul, le_div_iff₀ hL]
  exact hi

lemma spatialCutoff_zero_deriv_inner {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 < L)
    (hy : ∀ i : Fin n, |y i - x₀ i| < L / 2) :
    gradient (spatialCutoff x₀ L) y = 0 ∧ Laplacian.laplacian (spatialCutoff x₀ L) y = 0 := by
  have hev : spatialCutoff x₀ L =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |z i - x₀ i| < L / 2} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub
          continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact spatialCutoff_one_inner hL fun i ↦ (hz i).le
  have h0 : (fun z ↦ spatialCutoff x₀ L z - 1) =ᶠ[𝓝 y] 0 := hev.mono fun z hz ↦ by simp [hz]
  have h1 : ∀ z, spatialCutoff x₀ L z = (spatialCutoff x₀ L z - 1) + 1 := fun z ↦ by ring
  refine ⟨?_, ?_⟩
  · have hfd : fderiv ℝ (spatialCutoff x₀ L) y = 0 := by
      have hsub := fderiv_eq_zero_of_eventually_zero h0
      rw [show spatialCutoff x₀ L = fun z ↦ (spatialCutoff x₀ L z - 1) + 1 from funext h1]
      rw [fderiv_add_const, hsub]
    rw [gradient, hfd, map_zero]
  · have hfd : fderiv ℝ (spatialCutoff x₀ L) =ᶠ[𝓝 y] 0 := by
      obtain ⟨U, hU, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp h0
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      have hz0 : (fun u ↦ spatialCutoff x₀ L u - 1) =ᶠ[𝓝 z] 0 :=
        eventually_of_mem (hU_open.mem_nhds hz) hU
      rw [show spatialCutoff x₀ L = fun u ↦ (spatialCutoff x₀ L u - 1) + 1 from funext h1,
        fderiv_add_const]
      exact fderiv_eq_zero_of_eventually_zero hz0
    have hfd2 : fderiv ℝ (fderiv ℝ (spatialCutoff x₀ L)) y = 0 := by
      rw [hfd.fderiv_eq]
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y
          = 0
      simp
    rw [laplacian_eq_sum_fderiv_fderiv
      ((contDiff_spatialCutoff x₀ L).fderiv_right (m := 1) (by norm_num) |>.differentiable
        (by decide) y)]
    simp [hfd2]

lemma spatialCutoff_deriv_bounds (n : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ {L : ℝ}, 0 < L → ∀ (x₀ y : EuclideanSpace ℝ (Fin n)),
        ‖gradient (spatialCutoff x₀ L) y‖ ≤ L⁻¹ * M₁ ∧
        |Laplacian.laplacian (spatialCutoff x₀ L) y| ≤ L⁻¹ ^ 2 * M₂ := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hgrad_bd, hlap_bd⟩ := unitSpatialCutoff_deriv_bounds n
  refine ⟨M₁, M₂, hM₁, hM₂, fun {L} hL x₀ y ↦ ?_⟩
  have hη_aff := contDiff_grad_laplacian_comp_affine (g := unitSpatialCutoff n) L⁻¹
    (-(L⁻¹ • x₀)) (y := y) ((contDiff_unitSpatialCutoff n).contDiffAt)
  have hη_eq : spatialCutoff x₀ L = fun z ↦ unitSpatialCutoff n (L⁻¹ • z + -(L⁻¹ • x₀)) := by
    ext z; simp [spatialCutoff, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hη_eq, hη_aff.2.1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact mul_le_mul_of_nonneg_left (hgrad_bd _) (inv_nonneg.mpr hL.le)
  · rw [hη_eq, hη_aff.2.2, abs_mul, abs_of_nonneg (sq_nonneg L⁻¹)]
    exact mul_le_mul_of_nonneg_left (hlap_bd _) (sq_nonneg L⁻¹)

/-- Smooth `C²` time cutoff equal to `0` at `t₀ - ρ_t` and `1` on `[t₀ - ρ_t / 2, ∞)`. -/
def timeCutoff (t₀ ρ_t t : ℝ) : ℝ :=
  stepC2 (2 * (t - (t₀ - ρ_t)) / ρ_t)

/-- Explicit time derivative of `timeCutoff t₀ ρ_t`. -/
def timeCutoffDeriv (t₀ ρ_t t : ℝ) : ℝ :=
  (2 / ρ_t) * stepC2' (2 * (t - (t₀ - ρ_t)) / ρ_t)

lemma continuous_timeCutoff (t₀ ρ_t : ℝ) : Continuous (timeCutoff t₀ ρ_t) :=
  contDiff_stepC2.continuous.comp
    (((continuous_id.sub continuous_const).const_mul 2).div_const ρ_t)

lemma continuous_timeCutoffDeriv (t₀ ρ_t : ℝ) : Continuous (timeCutoffDeriv t₀ ρ_t) := by
  have hcont' : Continuous stepC2' :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_stepC2' u).continuousAt
  exact continuous_const.mul
    (hcont'.comp (((continuous_id.sub continuous_const).const_mul 2).div_const ρ_t))

lemma timeCutoff_bounds (t₀ ρ_t t : ℝ) :
    0 ≤ timeCutoff t₀ ρ_t t ∧ timeCutoff t₀ ρ_t t ≤ 1 :=
  stepC2_bounds _

lemma timeCutoff_zero_left {t₀ ρ_t : ℝ} :
    timeCutoff t₀ ρ_t (t₀ - ρ_t) = 0 := by
  simp [timeCutoff, stepC2_zero]

lemma timeCutoff_one_right {t₀ ρ_t t : ℝ} (hρ : 0 < ρ_t) (ht : t₀ - ρ_t / 2 ≤ t) :
    timeCutoff t₀ ρ_t t = 1 := by
  refine stepC2_one ?_
  rw [le_div_iff₀ hρ]; linarith

lemma timeCutoffDeriv_zero_right {t₀ ρ_t t : ℝ} (hρ : 0 < ρ_t) (ht : t₀ - ρ_t / 2 ≤ t) :
    timeCutoffDeriv t₀ ρ_t t = 0 := by
  dsimp only [timeCutoffDeriv]
  rw [stepC2'_zero_outer (Or.inr ((le_div_iff₀ hρ).mpr (by linarith))), mul_zero]

lemma timeCutoffDeriv_bounds {t₀ ρ_t : ℝ} (hρ : 0 < ρ_t) (t : ℝ) :
    0 ≤ timeCutoffDeriv t₀ ρ_t t ∧ timeCutoffDeriv t₀ ρ_t t ≤ 60 / ρ_t := by
  have hb := stepC2'_bounds (2 * (t - (t₀ - ρ_t)) / ρ_t)
  dsimp only [timeCutoffDeriv]
  refine ⟨mul_nonneg (by positivity) hb.1, ?_⟩
  calc (2 / ρ_t) * stepC2' _ ≤ (2 / ρ_t) * 30 := mul_le_mul_of_nonneg_left hb.2 (by positivity)
    _ = 60 / ρ_t := by ring

lemma hasDerivAt_timeCutoff {t₀ ρ_t : ℝ} (t : ℝ) :
    HasDerivAt (timeCutoff t₀ ρ_t) (timeCutoffDeriv t₀ ρ_t t) t := by
  have harg : HasDerivAt (fun s ↦ 2 * (s - (t₀ - ρ_t)) / ρ_t) (2 / ρ_t) t := by
    convert (((hasDerivAt_id' t).sub_const _).const_mul 2).div_const ρ_t using 1
    ring
  refine ((hasDerivAt_stepC2 _).comp t harg).congr_deriv ?_
  dsimp only [timeCutoffDeriv]; ring


end PDEBase.Parabolic.LocalSubsolutionEstimates

end
