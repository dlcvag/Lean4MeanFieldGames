/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Gluing absolutely continuous paths and straight segments

Path constructions for the representation formulas of Section 2.7 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 1704–1985): the
dynamic programming principle that the book states in Step 2 of the proof of Theorem 2.47
(lines 1771–1800) glues a path to a straight segment.

## Main declarations

* `PDEBase.HamiltonJacobi.absolutelyContinuousOnInterval_trans`: a function absolutely
  continuous on `[0, b]` and on `[b, c]` is absolutely continuous on `[0, c]`.
* `PDEBase.HamiltonJacobi.segPath`: the straight segment from `y` to `x` in time `T`, run from
  time `t₁`.
* `PDEBase.HamiltonJacobi.concatPath`: a path run until `t₁`, then another path.
* `PDEBase.HamiltonJacobi.integral_concatPath`: the integral of `Φ(γ, γ')` over a glued path is
  the sum of the integrals over the two pieces.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- A function absolutely continuous on `[0, b]` and on `[b, c]` is absolutely continuous on
`[0, c]` (for `0 ≤ b ≤ c`): split every interval of a disjoint family at `b`. -/
theorem absolutelyContinuousOnInterval_trans {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (h₁ : AbsolutelyContinuousOnInterval f 0 b)
    (h₂ : AbsolutelyContinuousOnInterval f b c) : AbsolutelyContinuousOnInterval f 0 c := by
  rw [absolutelyContinuousOnInterval_iff] at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨n, I⟩ hE hlen
  simp only at hE hlen
  have hlen1 : ∑ i ∈ Finset.range n, dist (min (I i).1 b) (min (I i).2 b) ≤
      ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have := abs_min_sub_min_le_max (I i).1 b (I i).2 b
    simpa using this
  have hlen2 : ∑ i ∈ Finset.range n, dist (max (I i).1 b) (max (I i).2 b) ≤
      ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have := abs_max_sub_max_le_max (I i).1 b (I i).2 b
    simpa using this
  have hmem : ∀ i ∈ Finset.range n, (I i).1 ∈ Icc 0 c ∧ (I i).2 ∈ Icc 0 c := by
    intro i hi
    have := hE.1 i hi
    rwa [uIcc_of_le (hb.trans hbc)] at this
  have hE1 : (n, fun i => (min (I i).1 b, min (I i).2 b)) ∈
      AbsolutelyContinuousOnInterval.disjWithin 0 b := by
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem i hi
      rw [uIcc_of_le hb]
      exact ⟨⟨le_min h1 hb, min_le_right _ _⟩, ⟨le_min h3 hb, min_le_right _ _⟩⟩
    · refine hE.2.mono ?_
      intro i z hz
      simp only [mem_uIoc] at hz ⊢
      simp only [min_def] at hz
      split_ifs at hz <;> grind
  have hE2 : (n, fun i => (max (I i).1 b, max (I i).2 b)) ∈
      AbsolutelyContinuousOnInterval.disjWithin b c := by
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem i hi
      rw [uIcc_of_le hbc]
      exact ⟨⟨le_max_right _ _, max_le h2 hbc⟩, ⟨le_max_right _ _, max_le h4 hbc⟩⟩
    · refine hE.2.mono ?_
      intro i z hz
      simp only [mem_uIoc] at hz ⊢
      simp only [max_def] at hz
      split_ifs at hz <;> grind
  have hs1 := H₁ _ hE1 (lt_of_le_of_lt hlen1 (lt_of_lt_of_le hlen (min_le_left _ _)))
  have hs2 := H₂ _ hE2 (lt_of_le_of_lt hlen2 (lt_of_lt_of_le hlen (min_le_right _ _)))
  simp only at hs1 hs2
  have hterm : ∀ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) ≤
      dist (f (min (I i).1 b)) (f (min (I i).2 b)) +
        dist (f (max (I i).1 b)) (f (max (I i).2 b)) := by
    intro i _
    rcases le_total (I i).1 b with h1 | h1 <;> rcases le_total (I i).2 b with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2]
    · simp only [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2]
      exact dist_triangle _ _ _
    · simp only [min_eq_right h1, min_eq_left h2, max_eq_left h1, max_eq_right h2]
      rw [add_comm]
      exact dist_triangle _ _ _
    · simp [min_eq_right h1, min_eq_right h2, max_eq_left h1, max_eq_left h2]
  calc ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2)
      ≤ ∑ i ∈ Finset.range n, (dist (f (min (I i).1 b)) (f (min (I i).2 b)) +
        dist (f (max (I i).1 b)) (f (max (I i).2 b))) := Finset.sum_le_sum hterm
    _ = _ := Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 := add_lt_add hs1 hs2
    _ = ε := by ring

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The straight segment from `y` to `x` in time `T`, started at time `t₁`:
`s ↦ y + ((s - t₁) / T) • (x - y)`. -/
def segPath {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) (t₁ T : ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  y + ((s - t₁) / T) • (x - y)

theorem segPath_hasDerivAt {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) (t₁ T s : ℝ) :
    HasDerivAt (segPath y x t₁ T) ((1 / T) • (x - y)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s - t₁) / T) (1 / T) s := by
    have := ((hasDerivAt_id s).sub_const t₁).div_const T
    simpa using this
  exact (h1.smul_const (x - y)).const_add y

theorem deriv_segPath {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) (t₁ T s : ℝ) :
    deriv (segPath y x t₁ T) s = (1 / T) • (x - y) :=
  (segPath_hasDerivAt y x t₁ T s).deriv

theorem segPath_start {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) (t₁ T : ℝ) :
    segPath y x t₁ T t₁ = y := by simp [segPath]

theorem segPath_end {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) {t₁ T : ℝ} (hT : T ≠ 0) :
    segPath y x t₁ T (t₁ + T) = x := by
  simp [segPath, hT]

theorem exists_lipschitzWith_segPath {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) (t₁ T : ℝ) :
    ∃ M : ℝ≥0, LipschitzWith M (segPath y x t₁ T) := by
  refine ⟨‖(1 / T) • (x - y)‖₊, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  simp only [dist_eq_norm, segPath, coe_nnnorm]
  have : y + ((s - t₁) / T) • (x - y) - (y + ((s' - t₁) / T) • (x - y)) =
      (s - s') • ((1 / T) • (x - y)) := by
    rw [smul_smul, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  rw [this, norm_smul, Real.norm_eq_abs, mul_comm]

theorem absolutelyContinuousOnInterval_segPath {n : ℕ} (y x : EuclideanSpace ℝ (Fin n))
    (t₁ T a b : ℝ) : AbsolutelyContinuousOnInterval (segPath y x t₁ T) a b := by
  obtain ⟨M, hM⟩ := exists_lipschitzWith_segPath y x t₁ T
  exact hM.lipschitzOnWith.absolutelyContinuousOnInterval

/-- A path run until time `t₁`, then another path. -/
def concatPath {n : ℕ} (γ σ : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ : ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if s ≤ t₁ then γ s else σ s

theorem absolutelyContinuousOnInterval_concatPath {n : ℕ} {γ σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₁ T : ℝ} (ht₁ : 0 ≤ t₁) (hT : 0 ≤ T) (hγ : AbsolutelyContinuousOnInterval γ 0 t₁)
    (hσ : AbsolutelyContinuousOnInterval σ t₁ (t₁ + T)) (hjoin : γ t₁ = σ t₁) :
    AbsolutelyContinuousOnInterval (concatPath γ σ t₁) 0 (t₁ + T) := by
  refine absolutelyContinuousOnInterval_trans ht₁ (by linarith) ?_ ?_
  · refine hγ.congr fun s hs => ?_
    rw [uIcc_of_le ht₁] at hs
    simp [concatPath, hs.2]
  · refine hσ.congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    by_cases h : s ≤ t₁
    · have : s = t₁ := le_antisymm h hs.1
      subst this
      simp [concatPath, hjoin]
    · simp [concatPath, h]

theorem concatPath_apply_left {n : ℕ} (γ σ : ℝ → EuclideanSpace ℝ (Fin n)) {t₁ s : ℝ}
    (h : s ≤ t₁) : concatPath γ σ t₁ s = γ s := by simp [concatPath, h]

theorem concatPath_apply_right {n : ℕ} (γ σ : ℝ → EuclideanSpace ℝ (Fin n)) {t₁ s : ℝ}
    (h : t₁ < s) : concatPath γ σ t₁ s = σ s := by simp [concatPath, not_le.mpr h]

theorem deriv_concatPath_left {n : ℕ} (γ σ : ℝ → EuclideanSpace ℝ (Fin n)) {t₁ s : ℝ}
    (h : s < t₁) : deriv (concatPath γ σ t₁) s = deriv γ s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds h] with r hr
  exact concatPath_apply_left γ σ (le_of_lt hr)

theorem deriv_concatPath_right {n : ℕ} (γ σ : ℝ → EuclideanSpace ℝ (Fin n)) {t₁ s : ℝ}
    (h : t₁ < s) : deriv (concatPath γ σ t₁) s = deriv σ s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds h] with r hr
  exact concatPath_apply_right γ σ hr

/-- **The integral over a glued path** (the dynamic programming principle of Tran, proof of
Theorem 2.47, Step 2, `chapter2-HJ.tex`, lines 1771–1780): for any integrand `Φ(γ, γ')`, the
integral over `[0, t₁ + T]` of the path `γ` followed by `σ` is the sum of the integrals over the
two pieces, and it is interval integrable when both pieces are. -/
theorem integral_concatPath {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {γ σ : ℝ → EuclideanSpace ℝ (Fin n)} {t₁ T : ℝ} (ht₁ : 0 ≤ t₁) (hT : 0 ≤ T)
    (h₁ : IntervalIntegrable (fun s => Φ (γ s) (deriv γ s)) volume 0 t₁)
    (h₂ : IntervalIntegrable (fun s => Φ (σ s) (deriv σ s)) volume t₁ (t₁ + T)) :
    IntervalIntegrable (fun s => Φ (concatPath γ σ t₁ s) (deriv (concatPath γ σ t₁) s))
      volume 0 (t₁ + T) ∧
    ∫ s in (0 : ℝ)..(t₁ + T), Φ (concatPath γ σ t₁ s) (deriv (concatPath γ σ t₁) s) =
      (∫ s in (0 : ℝ)..t₁, Φ (γ s) (deriv γ s)) +
        ∫ s in t₁..(t₁ + T), Φ (σ s) (deriv σ s) := by
  set G : ℝ → ℝ := fun s => Φ (concatPath γ σ t₁ s) (deriv (concatPath γ σ t₁) s) with hG
  have hae1 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι (0 : ℝ) t₁ →
      Φ (γ s) (deriv γ s) = G s := by
    filter_upwards [(measure_singleton t₁ : volume {t₁} = 0) |> fun h =>
      (ae_iff.mpr (by simpa using h) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₁)] with s hs hmem
    rw [uIoc_of_le ht₁] at hmem
    have hlt : s < t₁ := lt_of_le_of_ne hmem.2 hs
    simp only [hG, concatPath_apply_left γ σ hlt.le, deriv_concatPath_left γ σ hlt]
  have hae2 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι t₁ (t₁ + T) →
      Φ (σ s) (deriv σ s) = G s := by
    refine Filter.Eventually.of_forall fun s hmem => ?_
    rw [uIoc_of_le (by linarith)] at hmem
    simp only [hG, concatPath_apply_right γ σ hmem.1, deriv_concatPath_right γ σ hmem.1]
  have hG1 : IntervalIntegrable G volume 0 t₁ :=
    h₁.congr_ae (by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
      filter_upwards [hae1] with s hs hmem using hs hmem)
  have hG2 : IntervalIntegrable G volume t₁ (t₁ + T) :=
    h₂.congr_ae (by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
      filter_upwards [hae2] with s hs hmem using hs hmem)
  refine ⟨hG1.trans hG2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hG1 hG2]
  congr 1
  · exact (intervalIntegral.integral_congr_ae hae1).symm
  · exact (intervalIntegral.integral_congr_ae hae2).symm

end PDEBase.HamiltonJacobi

end
