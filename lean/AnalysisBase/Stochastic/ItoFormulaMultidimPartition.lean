/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaMultidimCalculus

/-! # Taylor expansions along partitions, for the multidimensional Itô formula

Deterministic groundwork for the general Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.2.1). Its proof expands `g(t, X_t)` by Taylor's formula along a partition
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` whose mesh tends to `0`, and passes to the limit term by
term. This file is the path-by-path core of that argument, the analogue of
`tendsto_ito_taylor_sum_sub` (in `AnalysisBase.Stochastic.ItoFormulaPartition`, for the
one-dimensional formula, Theorem 4.1.2) for a path `x` with values in a finite-dimensional real
normed space `E`, such as `ℝⁿ`. Every function here is a fixed function of time, and no
probability is involved.

## Main results

* `eventually_norm_sub_le_partition`: once the mesh is small, a path continuous on `[0, t]`, with
  values in a seminormed group, oscillates by at most `η` on every interval of the partition.
* `tendsto_ito_taylor_sum_sub_multidim`: Taylor's expansion along the partition. Let the
  increments of a continuous path `x` split as `Δx_j = U_j + V_j`, with `∑_j ‖U_j‖` bounded,
  `max_j ‖V_j‖` tending to `0` and `∑_j ‖V_j‖²` eventually bounded. Then, for `g` that is `C²` on
  `[0, ∞) × E`, `g(t, x_t) - g(0, x_0) - ∑_j (∂ₜg Δτ_j + Dg Δx_j + ½ D²g V_j V_j)` tends to `0`,
  the derivatives being taken at `(τ_j, x(τ_j))`. In the Itô formula,
  `U_j = ∫_{τ_j}^{τ_{j+1}} u` and `V_j = v(τ_j) ΔB_j`.

## Method

Write `L = D²g(τ_j, x(τ_j))`, a continuous bilinear form on `E`. By bilinearity,
`L Δx_j Δx_j - L V_j V_j = L U_j Δx_j + L V_j U_j`. The error is then the sum of the Taylor
remainders `R_j`, at most `ε (Δτ_j + ‖Δx_j‖²)` by `exists_taylor_remainder_le_multidim`, and of
`½ (L U_j Δx_j + L V_j U_j)`, at most `½ ‖L‖ ‖U_j‖ (‖Δx_j‖ + ‖V_j‖)`. Since
`‖Δx_j‖² ≤ 2 ‖U_j‖² + 2 ‖V_j‖²`, `∑_j ‖U_j‖` is bounded, `‖L‖` is bounded on compact sets, and
`Δx_j` and `V_j` are uniformly small once the mesh is small, both sums are small.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}

/-! ### Partitions whose mesh tends to zero -/

/-- The right end point of each interval of a partition of `[0, t]` is at most `t`. -/
private lemma partition_succ_le_multidim (hτ : ∀ N, Monotone (τ N)) (hτK : ∀ N, τ N (K N) = t)
    {N j : ℕ} (hj : j < K N) : τ N (j + 1) ≤ t :=
  (hτ N (by omega : j + 1 ≤ K N)).trans_eq (hτK N)

/-- Once the mesh is small, every interval of the partition has length at most `δ`. -/
private lemma eventually_partition_sub_le_multidim (hτ : ∀ N, Monotone (τ N))
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ j < K N, (τ N (j + 1) : ℝ) - τ N j ≤ δ := by
  filter_upwards [(tendsto_order.1 hmesh).2 _ (Real.toNNReal_pos.2 hδ)] with N hN j hj
  have h1 : τ N (j + 1) - τ N j ≤ δ.toNNReal :=
    (Finset.le_sup (f := fun j ↦ τ N (j + 1) - τ N j) (Finset.mem_range.2 hj)).trans hN.le
  rw [← NNReal.coe_sub (hτ N (Nat.le_succ j))]
  exact (NNReal.coe_le_coe.2 h1).trans_eq (Real.coe_toNNReal _ hδ.le)

/-- Once the mesh is small, a path continuous on `[0, t]` oscillates by at most `η` on every
cell. -/
theorem eventually_norm_sub_le_partition {F : Type*} [SeminormedAddCommGroup F]
    (hτ : ∀ N, Monotone (τ N)) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {φ : ℝ≥0 → F} (hφ : ContinuousOn φ (Set.Icc 0 t)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ j < K N, ∀ s ∈ Set.Icc (τ N j) (τ N (j + 1)), ‖φ s - φ (τ N j)‖ ≤ η := by
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) η hη
  filter_upwards [eventually_partition_sub_le_multidim hτ hmesh hδ] with N hN j hj s hs
  have ht := partition_succ_le_multidim hτ hτK hj
  have h1 := hδφ s ⟨zero_le, hs.2.trans ht⟩ (τ N j)
    ⟨zero_le, (hτ N (Nat.le_succ j)).trans ht⟩ (by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs.1))]
      exact (sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _).trans (hN j hj))
  rwa [dist_eq_norm] at h1

/-- A real sequence tends to `L` if, for every `ε > 0`, it is eventually within `ε K₀` of `L`. -/
private lemma tendsto_of_forall_eventually_abs_sub_le_multidim {F : ℕ → ℝ} {L : ℝ} (K₀ : ℝ)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, |F N - L| ≤ ε * K₀) : Tendsto F atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < 2 * (|K₀| + 1) := by positivity
  have hc : 0 < ε / (2 * (|K₀| + 1)) := div_pos hε hK
  filter_upwards [h _ hc] with N hN
  rw [Real.dist_eq]
  calc |F N - L| ≤ ε / (2 * (|K₀| + 1)) * K₀ := hN
    _ ≤ ε / (2 * (|K₀| + 1)) * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
    _ < ε / (2 * (|K₀| + 1)) * (2 * (|K₀| + 1)) :=
      mul_lt_mul_of_pos_left (by linarith [abs_nonneg K₀]) hc
    _ = ε := div_mul_cancel₀ ε hK.ne'

/-! ### Taylor expansion along a partition -/

/-- One term of the Taylor expansion along a partition, in a normed space `E`. If `Δx = U + V`,
the term `G' - G - (a Δτ + ℓ Δx + ½ L V V)` is the Taylor remainder
`G' - G - a Δτ - ℓ Δx - ½ L Δx Δx` plus `½ (L U Δx + L V U)`. -/
private lemma abs_taylor_term_le_multidim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' a Δτ ε η D A : ℝ} {ℓ : E →L[ℝ] ℝ} {L : E →L[ℝ] E →L[ℝ] ℝ} {Δx U V : E}
    (hR : |G' - G - a * Δτ - ℓ Δx - L Δx Δx / 2| ≤ ε * (Δτ + ‖Δx‖ ^ 2))
    (hΔx : Δx = U + V) (hL : ‖L‖ ≤ D) (hx : ‖Δx‖ ≤ η) (hV : ‖V‖ ≤ η) (hUA : ‖U‖ ≤ A)
    (hε : 0 ≤ ε) :
    |G' - G - (a * Δτ + ℓ Δx + L V V / 2)| ≤
      ε * Δτ + (2 * ε * A + D * η) * ‖U‖ + 2 * ε * ‖V‖ ^ 2 := by
  -- Bilinearity: `L Δx Δx - L V V = L U Δx + L V U`.
  have hbil : L Δx Δx = L U Δx + L V U + L V V := by
    rw [hΔx]
    simp only [map_add, add_apply]
    ring
  have hkey : G' - G - (a * Δτ + ℓ Δx + L V V / 2) =
      (G' - G - a * Δτ - ℓ Δx - L Δx Δx / 2) + (L U Δx + L V U) / 2 := by
    linear_combination (1 / 2 : ℝ) * hbil
  -- `‖Δx‖² ≤ 2 ‖U‖² + 2 ‖V‖² ≤ 2 A ‖U‖ + 2 ‖V‖²`.
  have hsq : ‖Δx‖ ^ 2 ≤ 2 * A * ‖U‖ + 2 * ‖V‖ ^ 2 := by
    have h0 : ‖Δx‖ ≤ ‖U‖ + ‖V‖ := by
      rw [hΔx]
      exact norm_add_le U V
    have h1 : ‖U‖ * ‖U‖ ≤ A * ‖U‖ := mul_le_mul_of_nonneg_right hUA (norm_nonneg U)
    have h2 : ‖Δx‖ * ‖Δx‖ ≤ (‖U‖ + ‖V‖) * (‖U‖ + ‖V‖) :=
      mul_le_mul h0 h0 (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖U‖ - ‖V‖)]
  -- The cross terms are at most `D ‖U‖ η` each.
  have hD : 0 ≤ D := (norm_nonneg L).trans hL
  have hDU : ‖L‖ * ‖U‖ ≤ D * ‖U‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg U)
  have hc1 : |L U Δx| ≤ D * ‖U‖ * η := by
    rw [← Real.norm_eq_abs]
    calc ‖L U Δx‖ ≤ ‖L‖ * ‖U‖ * ‖Δx‖ := L.le_opNorm₂ U Δx
      _ ≤ D * ‖U‖ * η :=
        mul_le_mul hDU hx (norm_nonneg _) (mul_nonneg hD (norm_nonneg U))
  have hc2 : |L V U| ≤ D * ‖U‖ * η := by
    rw [← Real.norm_eq_abs]
    calc ‖L V U‖ ≤ ‖L‖ * ‖V‖ * ‖U‖ := L.le_opNorm₂ V U
      _ = ‖L‖ * ‖U‖ * ‖V‖ := by ring
      _ ≤ D * ‖U‖ * η :=
        mul_le_mul hDU hV (norm_nonneg _) (mul_nonneg hD (norm_nonneg U))
  have hc : |(L U Δx + L V U) / 2| ≤ D * η * ‖U‖ := by
    rw [abs_div, abs_two]
    have := abs_add_le (L U Δx) (L V U)
    linarith
  rw [hkey]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hsq Δτ) hε
  calc _ ≤ |G' - G - a * Δτ - ℓ Δx - L Δx Δx / 2| + |(L U Δx + L V U) / 2| :=
        abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- **Taylor expansion along a partition**, the path-by-path core of the multidimensional Itô
formula (Øksendal, Theorem 4.2.1). Let `g` be `C²` on `[0, ∞) × E`, for `E` a finite-dimensional
real normed space, and let `x` be a continuous path in `E` whose increments along partitions of
`[0, t]` with mesh tending to `0` split as `Δx_j = U_j + V_j`, with `∑_j ‖U_j‖ ≤ A`, the
`‖V_j‖` uniformly small and `∑_j ‖V_j‖² ≤ C` eventually. Then
`g(t, x_t) - g(0, x_0) - ∑_j (∂ₜg Δτ_j + Dg Δx_j + ½ D²g V_j V_j)` tends to `0`, the derivatives
being taken at `(τ_j, x(τ_j))`. -/
theorem tendsto_ito_taylor_sum_sub_multidim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {g : ℝ → E → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → E} (hx : Continuous x) {U V : ℕ → ℕ → E}
    (hΔ : ∀ N, ∀ j < K N, x (τ N (j + 1)) - x (τ N j) = U N j + V N j)
    {A : ℝ} (hU : ∀ N, ∑ j ∈ Finset.range (K N), ‖U N j‖ ≤ A)
    (hV : ∀ η > 0, ∀ᶠ N in atTop, ∀ j < K N, ‖V N j‖ ≤ η)
    {C : ℝ} (hQ : ∀ᶠ N in atTop, ∑ j ∈ Finset.range (K N), ‖V N j‖ ^ 2 ≤ C) :
    Tendsto (fun N ↦ g t (x t) - g 0 (x 0) - ∑ j ∈ Finset.range (K N),
        (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) *
            ((τ N (j + 1) : ℝ) - τ N j) +
          fderiv ℝ (g (τ N j)) (x (τ N j)) (x (τ N (j + 1)) - x (τ N j)) +
          fderiv ℝ (fderiv ℝ (g (τ N j))) (x (τ N j)) (V N j) (V N j) / 2)) atTop (𝓝 0) := by
  -- Bounds on `x` over `[0, t]` and on `D²g` over `[0, t] × closedBall 0 R`.
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hx.continuousOn
  have hsub : Set.Icc (0 : ℝ) t ×ˢ Metric.closedBall (0 : E) R ⊆ Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
    ((continuousOn_fderiv_fderiv_slice_multidim hg).mono hsub)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans
    (hD (0, x 0) ⟨⟨le_rfl, NNReal.coe_nonneg t⟩,
      mem_closedBall_zero_iff.2 (hR 0 ⟨le_rfl, zero_le⟩)⟩)
  -- `A` bounds each `‖U_j‖`.
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (U 0 j)).trans (hU 0)
  have hUA : ∀ N, ∀ j < K N, ‖U N j‖ ≤ A := fun N j hj ↦
    (Finset.single_le_sum (f := fun j ↦ ‖U N j‖) (fun i _ ↦ norm_nonneg _)
      (Finset.mem_range.2 hj)).trans (hU N)
  -- Telescoping sums.
  have htel : ∀ N, g t (x t) - g 0 (x 0) = ∑ j ∈ Finset.range (K N),
      (g (τ N (j + 1)) (x (τ N (j + 1))) - g (τ N j) (x (τ N j))) := by
    intro N
    have h := Finset.sum_range_sub (fun j ↦ g (τ N j) (x (τ N j))) (K N)
    simp only [hτK, hτ0, NNReal.coe_zero] at h
    exact h.symm
  have hsumτ : ∀ N, ∑ j ∈ Finset.range (K N), ((τ N (j + 1) : ℝ) - τ N j) = t := by
    intro N
    have h := Finset.sum_range_sub (fun j ↦ (τ N j : ℝ)) (K N)
    simp only [hτK, hτ0, NNReal.coe_zero, sub_zero] at h
    exact h
  refine tendsto_of_forall_eventually_abs_sub_le_multidim (↑t + 2 * A ^ 2 + 2 * C + D * A)
    fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hT⟩ := exists_taylor_remainder_le_multidim hg t R ε hε
  filter_upwards [eventually_partition_sub_le_multidim hτ hmesh hδ,
    eventually_norm_sub_le_partition hτ hτK hmesh hx.continuousOn (lt_min hδ hε), hV ε hε, hQ]
    with N h1 h2 h3 h4
  rw [sub_zero, htel N, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (K N),
      |g (τ N (j + 1)) (x (τ N (j + 1))) - g (τ N j) (x (τ N j)) -
        (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) *
            ((τ N (j + 1) : ℝ) - τ N j) +
          fderiv ℝ (g (τ N j)) (x (τ N j)) (x (τ N (j + 1)) - x (τ N j)) +
          fderiv ℝ (fderiv ℝ (g (τ N j))) (x (τ N j)) (V N j) (V N j) / 2)| ≤
        ε * ((τ N (j + 1) : ℝ) - τ N j) + (2 * ε * A + D * ε) * ‖U N j‖ +
          2 * ε * ‖V N j‖ ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hjt := partition_succ_le_multidim hτ hτK hj'
    have hjj := hτ N (Nat.le_succ j)
    have hxj : ‖x (τ N j)‖ ≤ R := hR _ ⟨zero_le, hjj.trans hjt⟩
    have hxj1 : ‖x (τ N (j + 1))‖ ≤ R := hR _ ⟨zero_le, hjt⟩
    have hdx := h2 j hj' (τ N (j + 1)) ⟨hjj, le_rfl⟩
    have hc : ‖fderiv ℝ (fderiv ℝ (g (τ N j))) (x (τ N j))‖ ≤ D :=
      hD ((τ N j : ℝ), x (τ N j))
        ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hjj.trans hjt)⟩,
          mem_closedBall_zero_iff.2 hxj⟩
    exact abs_taylor_term_le_multidim
      (hT (τ N j) (τ N (j + 1)) (x (τ N j)) (x (τ N (j + 1))) (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.2 hjj) (NNReal.coe_le_coe.2 hjt) hxj hxj1 (h1 j hj')
        (hdx.trans (min_le_left _ _)))
      (hΔ N j hj') hc (hdx.trans (min_le_right _ _)) (h3 j hj') (hUA N j hj') hε.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hsumτ N]
  have h5 := mul_le_mul_of_nonneg_left (hU N)
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hε.le) hA0) (mul_nonneg hD0 hε.le))
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two hε.le)
  nlinarith

end AnalysisBase.Stochastic
