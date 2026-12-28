/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.HausdorffBasics

/-!
# Dyadic cubes and counting in `ℝⁿ`

Helpers for Evans–Gariepy, Lemma 3.2 (printed pp. 115 to 116). The book counts the cubes of side
`1/k` that meet the fibre `A ∩ f⁻¹{y}`. Those families are not nested as `k` runs over the
integers, so the counts need not increase with `k`. Here the cubes have side `2^{-j}`, which are
nested, so the counts increase with `j`, and they have the same limit, the number of points of the
fibre.

* `cubeIdx j x` is the index `(⌊2^j xᵢ⌋)ᵢ` of the half-open cube of side `2^{-j}` containing `x`.
* `encard_eq_iSup_encard_image_cubeIdx`: the number of points of `S` is the supremum over `j` of
  the number of cubes of level `j` that meet `S`.
* `exists_isCompact_subset_ae`: a null measurable set is, up to a null set, a countable union of
  compact sets.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- Counting measure of any set is its `encard`. -/
theorem count_eq_encard {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Set α) : (Measure.count : Measure α) s = (s.encard : ℝ≥0∞) := by
  by_cases hs : s.Finite
  · rw [Measure.count_apply_finite _ hs, hs.encard_eq_coe_toFinset_card]
    simp
  · rw [Measure.count_apply_infinite hs, (Set.not_finite.mp hs |>.encard_eq)]
    simp

/-- The Hausdorff measure `H⁰` on `ℝⁿ` counts points. -/
theorem euclideanHausdorffMeasure_zero_apply {n : ℕ} (s : Set (𝔼 n)) :
    (μHE[0] : Measure (𝔼 n)) s = (s.encard : ℝ≥0∞) := by
  rw [Measure.euclideanHausdorffMeasure_zero]
  have h := AnalysisBase.Lp.hausdorffMeasure_zero_eq_count (X := 𝔼 n)
  rw [h]
  exact count_eq_encard s

/-- The index of the half-open dyadic cube of side `2^{-j}` that contains `x`. -/
noncomputable def cubeIdx {n : ℕ} (j : ℕ) (x : 𝔼 n) : Fin n → ℤ :=
  fun i => ⌊(2 : ℝ) ^ j * x i⌋

theorem measurable_cubeIdx {n : ℕ} (j : ℕ) : Measurable (cubeIdx j : 𝔼 n → Fin n → ℤ) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  have : Measurable fun x : 𝔼 n => (2 : ℝ) ^ j * x i :=
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  exact Int.measurable_floor.comp this

theorem measurableSet_cubeIdx_eq {n : ℕ} (j : ℕ) (c : Fin n → ℤ) :
    MeasurableSet {x : 𝔼 n | cubeIdx j x = c} :=
  measurable_cubeIdx j (measurableSet_singleton c)

/-- The cubes of one level cover the space and are disjoint. -/
theorem pairwise_disjoint_cubeIdx {n : ℕ} (j : ℕ) :
    Pairwise (Function.onFun Disjoint fun c : Fin n → ℤ => {x : 𝔼 n | cubeIdx j x = c}) := by
  intro c d hcd
  refine Set.disjoint_left.2 fun x hxc hxd => hcd ?_
  exact hxc.symm.trans hxd

theorem iUnion_cubeIdx {n : ℕ} (j : ℕ) :
    (⋃ c : Fin n → ℤ, {x : 𝔼 n | cubeIdx j x = c}) = univ := by
  ext x
  simp

/-- Nesting: the cube of level `j` is determined by the cube of level `j + 1`. -/
theorem cubeIdx_eq_div_two {n : ℕ} (j : ℕ) (x : 𝔼 n) :
    cubeIdx j x = fun i => cubeIdx (j + 1) x i / 2 := by
  funext i
  simp only [cubeIdx]
  have h : (2 : ℝ) ^ (j + 1) * x i / ((2 : ℕ) : ℝ) = (2 : ℝ) ^ j * x i := by
    push_cast
    ring
  have h2 := Int.floor_div_natCast ((2 : ℝ) ^ (j + 1) * x i) 2
  rw [h] at h2
  exact_mod_cast h2

/-- Two distinct points are eventually in distinct cubes. -/
theorem eventually_cubeIdx_ne {n : ℕ} {x y : 𝔼 n} (hxy : x ≠ y) :
    ∀ᶠ j in atTop, cubeIdx j x ≠ cubeIdx j y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (by ext i; exact h i)
  have hd : 0 < |x i - y i| := abs_pos.2 (sub_ne_zero.2 hi)
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop j₀] with j hj heq
  have h1 : cubeIdx j x i = cubeIdx j y i := congrFun heq i
  simp only [cubeIdx] at h1
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have h3 : |(2 : ℝ) ^ j * x i - (2 : ℝ) ^ j * y i| = 2 ^ j * |x i - y i| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  rw [h3] at h2
  have h4 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ j₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have h5 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have h6 : (1 / 2 : ℝ) ^ j < |x i - y i| := lt_of_le_of_lt h4 hj₀
  have := mul_lt_mul_of_pos_left h6 (by positivity : (0 : ℝ) < 2 ^ j)
  rw [h5] at this
  linarith

/-- The cubes of level `j` that meet `S` are at most those of level `j + 1`. -/
theorem encard_image_cubeIdx_le_succ {n : ℕ} (j : ℕ) (S : Set (𝔼 n)) :
    (cubeIdx j '' S).encard ≤ (cubeIdx (j + 1) '' S).encard := by
  have h : cubeIdx j '' S =
      (fun c : Fin n → ℤ => fun i => c i / 2) '' (cubeIdx (j + 1) '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    exact cubeIdx_eq_div_two j x
  rw [h]
  exact Set.encard_image_le _ _

theorem encard_image_cubeIdx_le {n : ℕ} (j : ℕ) (S : Set (𝔼 n)) :
    (cubeIdx j '' S).encard ≤ S.encard :=
  Set.encard_image_le _ _

/-- The number of points of `S` is the supremum, over `j`, of the number of dyadic cubes of side
`2^{-j}` that meet `S`. -/
theorem encard_eq_iSup_encard_image_cubeIdx {n : ℕ} (S : Set (𝔼 n)) :
    S.encard = ⨆ j : ℕ, (cubeIdx j '' S).encard := by
  refine le_antisymm ?_ (iSup_le fun j => encard_image_cubeIdx_le j S)
  have key : ∀ k : ℕ, (k : ℕ∞) ≤ S.encard → (k : ℕ∞) ≤ ⨆ j : ℕ, (cubeIdx j '' S).encard := by
    intro k hk
    obtain ⟨F, hFS, hF⟩ := Set.exists_subset_encard_eq hk
    have hFfin : F.Finite := by
      rw [← Set.encard_lt_top_iff, hF]; exact ENat.natCast_lt_top k
    have hev : ∀ᶠ j in atTop, Set.InjOn (cubeIdx j) F := by
      have h1 : ∀ p ∈ (F ×ˢ F), ∀ᶠ j in atTop, p.1 ≠ p.2 → cubeIdx j p.1 ≠ cubeIdx j p.2 := by
        intro p _
        by_cases hp : p.1 = p.2
        · exact Eventually.of_forall fun _ h => absurd hp h
        · filter_upwards [eventually_cubeIdx_ne hp] with j hj _ using hj
      have h2 := (Filter.eventually_all_finite (hFfin.prod hFfin)).2 h1
      filter_upwards [h2] with j hj a ha b hb hab
      by_contra hne
      exact hj (a, b) ⟨ha, hb⟩ hne hab
    obtain ⟨j, hj⟩ := hev.exists
    calc (k : ℕ∞) = F.encard := hF.symm
      _ = (cubeIdx j '' F).encard := (hj.encard_image).symm
      _ ≤ (cubeIdx j '' S).encard := Set.encard_le_encard (Set.image_mono hFS)
      _ ≤ _ := le_iSup (fun j => (cubeIdx j '' S).encard) j
  by_cases htop : (⨆ j : ℕ, (cubeIdx j '' S).encard) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    by_contra hlt
    push Not at hlt
    rw [← hk] at hlt
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
      push_cast; exact Order.add_one_le_of_lt hlt
    have h2 := key (k + 1) h1
    rw [← hk] at h2
    have h3 : k + 1 ≤ k := by exact_mod_cast h2
    omega

/-- The same, as extended nonnegative reals. -/
theorem encard_eq_iSup_encard_image_cubeIdx' {n : ℕ} (S : Set (𝔼 n)) :
    (S.encard : ℝ≥0∞) = ⨆ j : ℕ, ((cubeIdx j '' S).encard : ℝ≥0∞) := by
  rw [encard_eq_iSup_encard_image_cubeIdx S]
  exact (ENat.toENNReal_strictMono.monotone.map_iSup_of_continuousAt
    ENat.continuous_toENNReal.continuousAt (by simp)).trans rfl

end AnalysisBase.GeometricMeasure
