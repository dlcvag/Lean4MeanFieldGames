/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The derivative of a map that is bi-Lipschitz on a set, at a density point

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 1, Claim #1 (p. 135 to 136). The book passes from
`t⁻¹ |u - w| ≤ |φ u - φ w| ≤ t |u - w|` for `u, w ∈ D`, where `D = D_k` is the Borel set of
Lemma 3.6 and `φ = S_k⁻¹ ∘ h`, to the same bounds for the derivative `C = Dφ(x)` at `x ∈ G_k`.
This holds at a Lebesgue density point of `D` (not at every point of `D`: `D` may have an isolated
point), hence at `ℒⁿ`-a.e. point of `D`. This file proves that step, which the book leaves
implicit.

* `ae_exists_mem_near_of_density`: for `ℒⁿ`-a.e. `x ∈ D` and every `v` and `ε > 0`, for all
  small `s > 0` the set `D` has a point within `ε s` of `x + s v` (Lebesgue's density theorem,
  as Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`).
* `norm_fderiv_apply_bounds_of_density`: the consequence for the derivative.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric Topology
open scoped ENNReal NNReal

/-- **Density points have nearby points of `D` in every direction.** For `ℒⁿ`-a.e. `x ∈ D`, for
every vector `v` and `ε > 0`, for all small `s > 0` there is `u ∈ D` with
`|u - (x + s v)| ≤ ε s`. -/
theorem ae_exists_mem_near_of_density {N : ℕ} (D : Set (EuclideanSpace ℝ (Fin N))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).restrict D,
      ∀ (v : EuclideanSpace ℝ (Fin N)) (ε : ℝ), 0 < ε →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u ∈ D, dist u (x + s • v) ≤ ε * s := by
  have h := ae_all_iff.2 fun k : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (EuclideanSpace ℝ (Fin N))) D (k : ℝ)
  filter_upwards [h] with x hx v ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (‖v‖ / ε)
  have hδ : Tendsto (fun s : ℝ => ε * s) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => ε * s) (𝓝 0) (𝓝 (ε * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hε hs
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      x ∈ closedBall (x + s • v) ((k : ℝ) * (ε * s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    rw [mem_closedBall, dist_eq_norm]
    have : x - (x + s • v) = -(s • v) := by abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    have h1 : ‖v‖ ≤ k * ε := by
      have := (div_le_iff₀ hε).1 hk
      linarith
    nlinarith
  have hlim := hx k (l := 𝓝[>] (0 : ℝ)) (fun s => x + s • v) (fun s => ε * s) hδ hmem
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < volume (D ∩ closedBall (x + s • v) (ε * s)) / volume (closedBall (x + s • v) (ε * s)) :=
    hlim.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos] with s hs
  have hne : volume (D ∩ closedBall (x + s • v) (ε * s)) ≠ 0 := (ENNReal.div_pos_iff.1 hs).1
  have hne' : (D ∩ closedBall (x + s • v) (ε * s)).Nonempty :=
    nonempty_iff_ne_empty.2 (fun h => hne (by rw [h]; simp))
  obtain ⟨u, hu⟩ := hne'
  exact ⟨u, hu.1, mem_closedBall.1 hu.2⟩

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivative at a density point has the two bounds.** Let `φ` be differentiable at `x ∈ D`,
let `D` have points near `x + s v` for every `v` and all small `s` (as at a density point,
`ae_exists_mem_near_of_density`), and suppose
`a |u - x| ≤ |φ u - φ x| ≤ b |u - x|` for `u ∈ D`. Then `a |v| ≤ |Dφ(x) v| ≤ b |v|`. -/
theorem norm_fderiv_apply_bounds_of_density {φ : E → F} {x : E} {D : Set E}
    (hφ : DifferentiableAt ℝ φ x) {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb : ∀ u ∈ D, a * ‖u - x‖ ≤ ‖φ u - φ x‖ ∧ ‖φ u - φ x‖ ≤ b * ‖u - x‖)
    (hden : ∀ (v : E) (ε : ℝ), 0 < ε →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u ∈ D, dist u (x + s • v) ≤ ε * s) (v : E) :
    a * ‖v‖ ≤ ‖fderiv ℝ φ x v‖ ∧ ‖fderiv ℝ φ x v‖ ≤ b * ‖v‖ := by
  set L := fderiv ℝ φ x with hL
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      a * ‖v‖ - ε * (a + ‖v‖ + 1 + ‖L‖) ≤ ‖L v‖ ∧ ‖L v‖ ≤ b * ‖v‖ + ε * (b + ‖v‖ + 1 + ‖L‖) := by
    intro ε hε hε1
    have ho : ∀ᶠ h in 𝓝 (0 : E), ‖φ (x + h) - φ x - L h‖ ≤ ε * ‖h‖ := by
      have h2 := hφ.hasFDerivAt.isLittleO.def hε
      have h3 : Tendsto (fun h : E => x + h) (𝓝 0) (𝓝 x) := by
        exact (continuous_const.add continuous_id : Continuous fun h : E => x + h).tendsto' 0 x
          (by simp)
      exact (h3.eventually h2).mono fun h hh => by simpa [L] using hh
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 ho
    have hs1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s * (‖v‖ + ε) < r := by
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (‖v‖ + ε) < r := by
        have : Tendsto (fun s : ℝ => s * (‖v‖ + ε)) (𝓝 0) (𝓝 (0 * (‖v‖ + ε))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact (this.eventually (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
      exact (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and h1
    obtain ⟨s, ⟨hs, hsr⟩, u, hu, hdist⟩ := ((hs1.and (hden v ε hε)).exists)
    set h := u - x with hh
    have hxu : x + h = u := by rw [hh]; abel
    have hdist' : ‖h - s • v‖ ≤ ε * s := by
      have : u - (x + s • v) = h - s • v := by rw [hh]; abel
      rwa [dist_eq_norm, this] at hdist
    have hhn : ‖h‖ ≤ s * (‖v‖ + ε) := by
      have : ‖h‖ ≤ ‖s • v‖ + ‖h - s • v‖ := by
        calc ‖h‖ = ‖s • v + (h - s • v)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hs.le] at this
      nlinarith
    have hhlo : s * (‖v‖ - ε) ≤ ‖h‖ := by
      have : ‖s • v‖ ≤ ‖h‖ + ‖h - s • v‖ := by
        calc ‖s • v‖ = ‖h - (h - s • v)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg hs.le] at this
      nlinarith
    have hsmall : ‖h‖ < r := by
      have : ‖h‖ < r := lt_of_le_of_lt hhn hsr
      exact this
    have hrem := hrb (y := h) (by simpa [dist_zero_right] using hsmall)
    rw [hxu] at hrem
    obtain ⟨hlo, hhi⟩ := hb u hu
    rw [← hh] at hlo hhi
    -- `‖L (s v)‖` against `‖L h‖`
    have hLh : ‖L (s • v) - L h‖ ≤ ‖L‖ * (ε * s) := by
      rw [← map_sub]
      calc ‖L (s • v - h)‖ ≤ ‖L‖ * ‖s • v - h‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (ε * s) := by
          gcongr
          rw [norm_sub_rev]; exact hdist'
    have hLs : ‖L (s • v)‖ = s * ‖L v‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hs.le]
    have e1 : ‖L h‖ ≤ ‖φ u - φ x‖ + ε * ‖h‖ := by
      have : L h = (φ u - φ x) - (φ u - φ x - L h) := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      gcongr
    have e2 : ‖φ u - φ x‖ ≤ ‖L h‖ + ε * ‖h‖ := by
      have : φ u - φ x = L h + (φ u - φ x - L h) := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      gcongr
    have n1 : s * ‖L v‖ ≤ ‖L h‖ + ‖L‖ * (ε * s) := by
      rw [← hLs]
      calc ‖L (s • v)‖ = ‖(L (s • v) - L h) + L h‖ := by congr 1; abel
        _ ≤ ‖L (s • v) - L h‖ + ‖L h‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have n2 : ‖L h‖ ≤ s * ‖L v‖ + ‖L‖ * (ε * s) := by
      calc ‖L h‖ = ‖L (s • v) + (L h - L (s • v))‖ := by congr 1; abel
        _ ≤ ‖L (s • v)‖ + ‖L h - L (s • v)‖ := norm_add_le _ _
        _ ≤ _ := by rw [hLs, norm_sub_rev]; linarith
    have hs0 : 0 < s := hs
    have hnL := norm_nonneg L
    have hnv := norm_nonneg v
    constructor
    · -- lower bound
      have : s * (a * ‖v‖ - ε * (a + ‖v‖ + 1 + ‖L‖)) ≤ s * ‖L v‖ := by
        nlinarith [mul_nonneg ha hε.le, mul_nonneg hε.le hnv, mul_nonneg hnL hε.le,
          mul_le_mul_of_nonneg_left hhlo ha, mul_nonneg hs0.le hε.le,
          mul_nonneg (mul_nonneg hs0.le hε.le) hnL, mul_nonneg (mul_nonneg hs0.le hε.le) hnv,
          mul_nonneg (mul_nonneg hs0.le hε.le) ha, mul_nonneg (mul_nonneg hs0.le hε.le) hε.le]
      exact le_of_mul_le_mul_left this hs0
    · have : s * ‖L v‖ ≤ s * (b * ‖v‖ + ε * (b + ‖v‖ + 1 + ‖L‖)) := by
        nlinarith [mul_nonneg hb0 hε.le, mul_nonneg hε.le hnv, mul_nonneg hnL hε.le,
          mul_le_mul_of_nonneg_left hhn hb0, mul_nonneg hs0.le hε.le,
          mul_nonneg (mul_nonneg hs0.le hε.le) hnL, mul_nonneg (mul_nonneg hs0.le hε.le) hnv,
          mul_nonneg (mul_nonneg hs0.le hε.le) hb0, mul_nonneg (mul_nonneg hs0.le hε.le) hε.le]
      exact le_of_mul_le_mul_left this hs0
  have fin : ∀ (S δ : ℝ), 0 ≤ S → 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * S ≤ δ := by
    intro S δ hS hδ
    refine ⟨min 1 (δ / (S + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : min 1 (δ / (S + 1)) * (S + 1) ≤ δ := by
      calc min 1 (δ / (S + 1)) * (S + 1) ≤ δ / (S + 1) * (S + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = δ := by field_simp
    have h2 : 0 < min 1 (δ / (S + 1)) := lt_min one_pos (by positivity)
    nlinarith
  have hnL := norm_nonneg L
  have hnv := norm_nonneg v
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε, hε1, hεδ⟩ := fin (a + ‖v‖ + 1 + ‖L‖) δ (by positivity) hδ
    have := (key ε hε hε1).1
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε, hε1, hεδ⟩ := fin (b + ‖v‖ + 1 + ‖L‖) δ (by positivity) hδ
    have := (key ε hε hε1).2
    linarith

end Derivative

end AnalysisBase.GeometricMeasure
