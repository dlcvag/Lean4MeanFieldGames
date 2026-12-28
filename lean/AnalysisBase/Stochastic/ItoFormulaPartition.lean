/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoFormulaCalculus
import AnalysisBase.Stochastic.ItoIsometry

/-! # Riemann sums and Taylor expansions along partitions, for the Itô formula

Deterministic groundwork for the one-dimensional Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.1.2). Its proof expands `g(t, X_t)` by Taylor's formula along a partition
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` whose mesh tends to `0`, and passes to the limit term by
term. This file is the path-by-path core of that argument: every function here is a fixed real
function of time, and no probability is involved. Time runs over `ℝ≥0`, with Lebesgue measure
`timeVolume S T` on `[S, T]`.

## Main results

* `tendsto_sum_mul_integral_timeVolume`: for `h` continuous on `[0, t]` and `w` integrable, the
  sums `∑_j h(τ_j) ∫_{τ_j}^{τ_{j+1}} w` tend to `∫_0^t h w`. With `w = 1` these are Riemann sums.
* `tendsto_lintegral_sq_step_sub`: for `h` continuous and `v` bounded and constant on each interval
  of the partition, the step functions `∑_j h(τ_j) v(τ_j) 1_{[τ_j, τ_{j+1})}` tend to `h v` in
  `L²(0, t)`.
* `tendsto_ito_taylor_sum_sub`: Taylor's expansion along the partition. If the increments of `x`
  are `Δx_j = ∫_{τ_j}^{τ_{j+1}} u + v(τ_j) Δb_j`, with `u` integrable, `v` bounded, `x` and `b`
  continuous and `∑_j v(τ_j)² (Δb_j)²` bounded, then for `g` that is `C²` on `[0, ∞) × ℝ`,
  `g(t, x_t) - g(0, x_0) - ∑_j (∂ₜg Δτ_j + ∂ₓg Δx_j + ½ ∂ₓₓg v(τ_j)² (Δb_j)²)` tends to `0`,
  the derivatives being taken at `(τ_j, x(τ_j))`.

## Method

Lebesgue measure on `[0, t]` is the sum of Lebesgue measure on the intervals `[τ_j, τ_{j+1}]`,
since these overlap only at their end points, which are null. Integrals over `[0, t]` are then sums
of integrals over the intervals. Continuous functions are uniformly continuous on `[0, t]`, so
their oscillation on each interval is uniformly small once the mesh is small.

For the Taylor expansion, write `U_j = ∫_{τ_j}^{τ_{j+1}} u` and `V_j = v(τ_j) Δb_j`, so that
`Δx_j = U_j + V_j` and `(Δx_j)² - V_j² = U_j (Δx_j + V_j)`. The error is the sum of the Taylor
remainders `R_j`, at most `ε (Δτ_j + (Δx_j)²)` by `exists_taylor_remainder_le`, and of
`½ ∂ₓₓg U_j (Δx_j + V_j)`. Since `∑_j |U_j| ≤ ∫_0^t |u|` and `Δx_j`, `V_j` are uniformly small,
both sums are small.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}

/-! ### Lebesgue measure on the intervals of a partition -/

/-- Points are null for Lebesgue measure on `ℝ≥0`. -/
private lemma comap_volume_singleton_partition (x : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) volume {x} = 0 := by
  rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
  exact Real.volume_singleton

/-- Lebesgue measure on `[a, c]` is the sum of Lebesgue measure on `[a, b]` and on `[b, c]`. -/
private lemma timeVolume_add_timeVolume {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    timeVolume a b + timeVolume b c = timeVolume a c := by
  simp only [timeVolume]
  rw [← Measure.restrict_union_add_inter _ measurableSet_Icc, Set.Icc_union_Icc_eq_Icc hab hbc,
    Set.Icc_inter_Icc_eq_singleton hab hbc,
    Measure.restrict_eq_zero.2 (comap_volume_singleton_partition b), add_zero]

/-- Lebesgue measure on the degenerate interval `[a, a]` is zero. -/
private lemma timeVolume_self_partition (a : ℝ≥0) : timeVolume a a = 0 := by
  simp only [timeVolume, Set.Icc_self]
  exact Measure.restrict_eq_zero.2 (comap_volume_singleton_partition a)

/-- Lebesgue measure on `[σ 0, σ n]` is the sum of Lebesgue measure on the intervals
`[σ j, σ (j + 1)]`, for `σ` monotone. -/
private lemma sum_timeVolume_of_monotone {σ : ℕ → ℝ≥0} (hσ : Monotone σ) (n : ℕ) :
    ∑ j ∈ Finset.range n, timeVolume (σ j) (σ (j + 1)) = timeVolume (σ 0) (σ n) := by
  induction n with
  | zero => simp [timeVolume_self_partition]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, timeVolume_add_timeVolume (hσ (Nat.zero_le n)) (hσ n.le_succ)]

/-- Lebesgue measure on `[a, b] ⊆ [S, T]` is at most Lebesgue measure on `[S, T]`. -/
private lemma timeVolume_le_timeVolume {S T a b : ℝ≥0} (ha : S ≤ a) (hb : b ≤ T) :
    timeVolume a b ≤ timeVolume S T :=
  Measure.restrict_mono (Set.Icc_subset_Icc ha hb) le_rfl

/-- Almost every point for Lebesgue measure on `[S, T]` lies in `[S, T]`. -/
private lemma ae_mem_Icc_timeVolume_partition (S T : ℝ≥0) :
    ∀ᵐ s ∂(timeVolume S T), s ∈ Set.Icc S T :=
  ae_restrict_mem measurableSet_Icc

/-- Almost every point for Lebesgue measure on `[S, T]` differs from a given point. -/
private lemma ae_ne_timeVolume_partition (S T x : ℝ≥0) : ∀ᵐ s ∂(timeVolume S T), s ≠ x := by
  have h : timeVolume S T {x} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans
      (comap_volume_singleton_partition x).le)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs
  simpa using hs

/-- A function continuous on `[S, T]` is almost everywhere strongly measurable for Lebesgue
measure on `[S, T]`. -/
private lemma aestronglyMeasurable_timeVolume_of_continuousOn {f : ℝ≥0 → ℝ} {S T : ℝ≥0}
    (hf : ContinuousOn f (Set.Icc S T)) : AEStronglyMeasurable f (timeVolume S T) :=
  hf.aestronglyMeasurable measurableSet_Icc

/-! ### Partitions whose mesh tends to zero -/

/-- The right end point of each interval of a partition of `[0, t]` is at most `t`. -/
private lemma partition_succ_le (hτ : ∀ N, Monotone (τ N)) (hτK : ∀ N, τ N (K N) = t)
    {N j : ℕ} (hj : j < K N) : τ N (j + 1) ≤ t :=
  (hτ N (by omega : j + 1 ≤ K N)).trans_eq (hτK N)

/-- Lebesgue measure on `[0, t]` is the sum of Lebesgue measure on the intervals of a
partition. -/
theorem sum_timeVolume_partition (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0)
    (hτK : ∀ N, τ N (K N) = t) (N : ℕ) :
    ∑ j ∈ Finset.range (K N), timeVolume (τ N j) (τ N (j + 1)) = timeVolume 0 t := by
  rw [sum_timeVolume_of_monotone (hτ N), hτ0, hτK]

/-- The integral over `[0, t]` of an integrable function is the sum of its integrals over the
intervals of a partition. -/
theorem integral_timeVolume_eq_sum_partition (hτ : ∀ N, Monotone (τ N))
    (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t) (N : ℕ) {f : ℝ≥0 → ℝ}
    (hf : Integrable f (timeVolume 0 t)) :
    ∫ s, f s ∂(timeVolume 0 t) =
      ∑ j ∈ Finset.range (K N), ∫ s, f s ∂(timeVolume (τ N j) (τ N (j + 1))) := by
  have hint : ∀ j ∈ Finset.range (K N), Integrable f (timeVolume (τ N j) (τ N (j + 1))) :=
    fun j hj ↦ hf.mono_measure (timeVolume_le_timeVolume zero_le
      (partition_succ_le hτ hτK (Finset.mem_range.1 hj)))
  rw [← integral_finsetSum_measure hint, sum_timeVolume_partition hτ hτ0 hτK N]

/-- Once the mesh is small, every interval of the partition has length at most `δ`. -/
private lemma eventually_partition_sub_le (hτ : ∀ N, Monotone (τ N))
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ j < K N, (τ N (j + 1) : ℝ) - τ N j ≤ δ := by
  filter_upwards [(tendsto_order.1 hmesh).2 _ (Real.toNNReal_pos.2 hδ)] with N hN j hj
  have h1 : τ N (j + 1) - τ N j ≤ δ.toNNReal :=
    (Finset.le_sup (f := fun j ↦ τ N (j + 1) - τ N j) (Finset.mem_range.2 hj)).trans hN.le
  rw [← NNReal.coe_sub (hτ N (Nat.le_succ j))]
  exact (NNReal.coe_le_coe.2 h1).trans_eq (Real.coe_toNNReal _ hδ.le)

/-- Once the mesh is small, a function continuous on `[0, t]` oscillates by at most `η` on every
interval of the partition. -/
private lemma eventually_abs_sub_le_partition (hτ : ∀ N, Monotone (τ N))
    (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0)) {φ : ℝ≥0 → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 t)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ j < K N, ∀ s ∈ Set.Icc (τ N j) (τ N (j + 1)), |φ s - φ (τ N j)| ≤ η := by
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) η hη
  filter_upwards [eventually_partition_sub_le hτ hmesh hδ] with N hN j hj s hs
  have ht := partition_succ_le hτ hτK hj
  have h1 := hδφ s ⟨zero_le, hs.2.trans ht⟩ (τ N j)
    ⟨zero_le, (hτ N (Nat.le_succ j)).trans ht⟩ (by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs.1))]
      exact (sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _).trans (hN j hj))
  rwa [Real.dist_eq] at h1

/-- A real sequence tends to `L` if, for every `ε > 0`, it is eventually within `ε K₀` of `L`. -/
private lemma tendsto_of_forall_eventually_abs_sub_le {F : ℕ → ℝ} {L : ℝ} (K₀ : ℝ)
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

/-- A sequence in `ℝ≥0∞` tends to `0` if, for every `η > 0`, it is eventually at most
`η K₀`. -/
private lemma tendsto_zero_of_forall_eventually_le_ofReal {F : ℕ → ℝ≥0∞} (K₀ : ℝ)
    (h : ∀ η > 0, ∀ᶠ N in atTop, F N ≤ ENNReal.ofReal (η * K₀)) : Tendsto F atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr
  have hK : 0 < |K₀| + 1 := by positivity
  have hc : 0 < r / (|K₀| + 1) := div_pos hrpos hK
  filter_upwards [h _ hc] with N hN
  refine hN.trans ((ENNReal.ofReal_le_ofReal ?_).trans hrε.le)
  calc r / (|K₀| + 1) * K₀ ≤ r / (|K₀| + 1) * (|K₀| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self K₀]) hc.le
    _ = r := div_mul_cancel₀ r hK.ne'

/-! ### Riemann sums -/

/-- **Riemann sums against an integrable weight.** Along partitions of `[0, t]` whose mesh tends
to `0`, for `h` continuous on `[0, t]` and `w` integrable, the sums
`∑_j h(τ_j) ∫_{τ_j}^{τ_{j+1}} w` tend to `∫_0^t h w`. With `w = 1` these are the Riemann sums of
`h`. -/
theorem tendsto_sum_mul_integral_timeVolume (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0)
    (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {h w : ℝ≥0 → ℝ} (hh : ContinuousOn h (Set.Icc 0 t)) (hw : Integrable w (timeVolume 0 t)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
        h (τ N j) * ∫ s, w s ∂(timeVolume (τ N j) (τ N (j + 1)))) atTop
      (𝓝 (∫ s, h s * w s ∂(timeVolume 0 t))) := by
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hhw : Integrable (fun s ↦ h s * w s) (timeVolume 0 t) :=
    hw.bdd_mul (aestronglyMeasurable_timeVolume_of_continuousOn hh)
      ((ae_mem_Icc_timeVolume_partition 0 t).mono fun s hs ↦ hCh s hs)
  refine tendsto_of_forall_eventually_abs_sub_le (∫ s, |w s| ∂(timeVolume 0 t)) fun η hη ↦ ?_
  filter_upwards [eventually_abs_sub_le_partition hτ hτK hmesh hh hη] with N hN
  rw [integral_timeVolume_eq_sum_partition hτ hτ0 hτK N hhw,
    integral_timeVolume_eq_sum_partition hτ hτ0 hτK N hw.abs, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj' := Finset.mem_range.1 hj
  have hμ : timeVolume (τ N j) (τ N (j + 1)) ≤ timeVolume 0 t :=
    timeVolume_le_timeVolume zero_le (partition_succ_le hτ hτK hj')
  have hwj := hw.mono_measure hμ
  rw [← integral_const_mul (h (τ N j)), ← integral_sub (hwj.const_mul _) (hhw.mono_measure hμ),
    ← integral_const_mul η]
  have hae : ∀ᵐ s ∂(timeVolume (τ N j) (τ N (j + 1))),
      ‖h (τ N j) * w s - h s * w s‖ ≤ η * |w s| := by
    filter_upwards [ae_mem_Icc_timeVolume_partition (τ N j) (τ N (j + 1))] with s hs
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hN j hj' s hs) (abs_nonneg _)
  have := norm_integral_le_of_norm_le (hwj.abs.const_mul η) hae
  rwa [Real.norm_eq_abs] at this

/-! ### Step approximation in `L²` -/

/-- A point of `[σ 0, σ n)` lies in one of the intervals `[σ j, σ (j + 1))`, `j < n`. -/
private lemma exists_mem_Ico_partition {σ : ℕ → ℝ≥0} {n : ℕ} {s : ℝ≥0} (h0 : σ 0 ≤ s)
    (hn : s < σ n) : ∃ j < n, s ∈ Set.Ico (σ j) (σ (j + 1)) := by
  induction n with
  | zero => exact absurd (h0.trans_lt hn) (lt_irrefl _)
  | succ n ih =>
    by_cases hs : s < σ n
    · obtain ⟨j, hj, hjs⟩ := ih hs
      exact ⟨j, by omega, hjs⟩
    · exact ⟨n, by omega, not_lt.1 hs, hn⟩

/-- For `σ` monotone, the intervals `[σ i, σ (i + 1))` are disjoint, so on `[σ j, σ (j + 1))` a
sum of multiples of their indicators is the `j`-th coefficient. -/
private lemma sum_indicator_Ico_mul_eq {σ : ℕ → ℝ≥0} (hσ : Monotone σ) {n j : ℕ} (hj : j < n)
    {s : ℝ≥0} (hs : s ∈ Set.Ico (σ j) (σ (j + 1))) (c : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (Set.Ico (σ i) (σ (i + 1))).indicator 1 s * c i = c j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
  · simp [Set.indicator_of_mem hs]
  · intro i _ hij
    have hni : s ∉ Set.Ico (σ i) (σ (i + 1)) := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (lt_irrefl s) (h2.trans_le ((hσ (by omega : i + 1 ≤ j)).trans hs.1))
      · exact (lt_irrefl s) (hs.2.trans_le ((hσ (by omega : j + 1 ≤ i)).trans h1))
    simp [Set.indicator_of_notMem hni]

/-- **Step approximation in `L²`.** Along partitions of `[0, t]` whose mesh tends to `0`, for `h`
continuous on `[0, t]` and `v` bounded and constant on each interval `[τ_j, τ_{j+1})`, the step
functions `∑_j h(τ_j) v(τ_j) 1_{[τ_j, τ_{j+1})}` tend to `h v` in `L²(0, t)`. -/
theorem tendsto_lintegral_sq_step_sub (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0)
    (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {h v : ℝ≥0 → ℝ} (hh : ContinuousOn h (Set.Icc 0 t)) {M : ℝ} (hvM : ∀ s, |v s| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j)) :
    Tendsto (fun N ↦ ∫⁻ s, ENNReal.ofReal ((∑ j ∈ Finset.range (K N),
        (Set.Ico (τ N j) (τ N (j + 1))).indicator 1 s * (h (τ N j) * v (τ N j)) -
          h s * v s) ^ 2) ∂(timeVolume 0 t)) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal
    (M ^ 2 * (timeVolume 0 t Set.univ).toReal) fun η hη ↦ ?_
  have hη₁ : 0 < min η 1 := lt_min hη one_pos
  filter_upwards [eventually_abs_sub_le_partition hτ hτK hmesh hh hη₁] with N hN
  have hae : ∀ᵐ s ∂(timeVolume 0 t), ENNReal.ofReal ((∑ j ∈ Finset.range (K N),
      (Set.Ico (τ N j) (τ N (j + 1))).indicator 1 s * (h (τ N j) * v (τ N j)) - h s * v s) ^ 2)
      ≤ ENNReal.ofReal ((min η 1 * M) ^ 2) := by
    filter_upwards [ae_mem_Icc_timeVolume_partition 0 t, ae_ne_timeVolume_partition 0 t t]
      with s hs hst
    obtain ⟨j, hj, hjs⟩ := exists_mem_Ico_partition (σ := τ N) (n := K N) (s := s)
      (by rw [hτ0]; exact zero_le) (by rw [hτK]; exact lt_of_le_of_ne hs.2 hst)
    have hsum : ∑ i ∈ Finset.range (K N),
        (Set.Ico (τ N i) (τ N (i + 1))).indicator 1 s * (h (τ N i) * v (τ N i)) =
        h (τ N j) * v (τ N j) :=
      sum_indicator_Ico_mul_eq (hτ N) hj hjs (fun i ↦ h (τ N i) * v (τ N i))
    rw [hsum, hvτ N j hj s hjs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |h (τ N j) * v (τ N j) - h s * v (τ N j)| ≤ min η 1 * M := by
      rw [← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (hN j hj s (Set.Ico_subset_Icc_self hjs)) (hvM _) (abs_nonneg _)
        hη₁.le
    calc (h (τ N j) * v (τ N j) - h s * v (τ N j)) ^ 2
        = |h (τ N j) * v (τ N j) - h s * v (τ N j)| ^ 2 := (sq_abs _).symm
      _ ≤ (min η 1 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine (lintegral_mono_ae hae).trans ?_
  have hT : 0 ≤ (timeVolume 0 t Set.univ).toReal := ENNReal.toReal_nonneg
  have hm : min η 1 ^ 2 ≤ η := by
    have h1 : min η 1 ≤ 1 := min_le_right _ _
    have h2 : min η 1 ≤ η := min_le_left _ _
    nlinarith
  calc ∫⁻ _, ENNReal.ofReal ((min η 1 * M) ^ 2) ∂(timeVolume 0 t)
      = ENNReal.ofReal ((min η 1 * M) ^ 2) * timeVolume 0 t Set.univ := lintegral_const _
    _ = ENNReal.ofReal ((min η 1 * M) ^ 2 * (timeVolume 0 t Set.univ).toReal) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (η * (M ^ 2 * (timeVolume 0 t Set.univ).toReal)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc (min η 1 * M) ^ 2 * (timeVolume 0 t Set.univ).toReal
          = min η 1 ^ 2 * (M ^ 2 * (timeVolume 0 t Set.univ).toReal) := by ring
        _ ≤ η * (M ^ 2 * (timeVolume 0 t Set.univ).toReal) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg M) hT)

/-! ### Taylor expansion along a partition -/

/-- One term of the Taylor expansion along a partition. If `Δx = U + v Δb`, the term
`g' - g - (a Δτ + b Δx + ½ c v² Δb²)` is the Taylor remainder `R` plus `½ c U (Δx + v Δb)`. -/
private lemma abs_taylor_term_le {G G' a bb c Δτ Δx U v Δb ε η D A : ℝ}
    (hR : |G' - G - a * Δτ - bb * Δx - c * Δx ^ 2 / 2| ≤ ε * (Δτ + Δx ^ 2))
    (hΔx : Δx = U + v * Δb) (hc : |c| ≤ D) (hx : |Δx| ≤ η) (hV : |v * Δb| ≤ η)
    (hUA : |U| ≤ A) (hε : 0 ≤ ε) :
    |G' - G - (a * Δτ + bb * Δx + c * v ^ 2 * Δb ^ 2 / 2)| ≤
      ε * Δτ + (2 * ε * A + D * η) * |U| + 2 * ε * (v ^ 2 * Δb ^ 2) := by
  have hkey : G' - G - (a * Δτ + bb * Δx + c * v ^ 2 * Δb ^ 2 / 2) =
      (G' - G - a * Δτ - bb * Δx - c * Δx ^ 2 / 2) + c * U * (Δx + v * Δb) / 2 := by
    rw [hΔx]; ring
  have hsq : Δx ^ 2 ≤ 2 * A * |U| + 2 * (v ^ 2 * Δb ^ 2) := by
    have h1 : U ^ 2 ≤ A * |U| := by
      have := mul_le_mul_of_nonneg_right hUA (abs_nonneg U)
      nlinarith [sq_abs U]
    rw [hΔx]
    nlinarith [sq_nonneg (U - v * Δb)]
  have hc2 : |c * U * (Δx + v * Δb) / 2| ≤ D * η * |U| := by
    have h2 : |Δx + v * Δb| ≤ 2 * η := (abs_add_le _ _).trans (by linarith)
    have hD0 : 0 ≤ D := (abs_nonneg c).trans hc
    rw [abs_div, abs_mul, abs_mul, abs_two]
    have h5 : |c| * |U| ≤ D * |U| := mul_le_mul_of_nonneg_right hc (abs_nonneg U)
    have h6 : |c| * |U| * |Δx + v * Δb| ≤ D * |U| * |Δx + v * Δb| :=
      mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
    have h7 : D * |U| * |Δx + v * Δb| ≤ D * |U| * (2 * η) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hD0 (abs_nonneg U))
    linarith
  rw [hkey]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hsq Δτ) hε
  calc _ ≤ |G' - G - a * Δτ - bb * Δx - c * Δx ^ 2 / 2| + |c * U * (Δx + v * Δb) / 2| :=
        abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Taylor expansion along a partition**, the path-by-path core of the Itô formula (Øksendal,
Theorem 4.1.2). Let `g` be `C²` on `[0, ∞) × ℝ`, and let the increments of a continuous `x` along
partitions of `[0, t]` whose mesh tends to `0` be `Δx_j = ∫_{τ_j}^{τ_{j+1}} u + v(τ_j) Δb_j`,
with `u` integrable, `v` bounded, `b` continuous and `∑_j v(τ_j)² (Δb_j)²` bounded. Then
`g(t, x_t) - g(0, x_0) - ∑_j (∂ₜg Δτ_j + ∂ₓg Δx_j + ½ ∂ₓₓg v(τ_j)² (Δb_j)²)` tends to `0`, the
partial derivatives being taken at `(τ_j, x(τ_j))`. -/
theorem tendsto_ito_taylor_sum_sub (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0)
    (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {x b u v : ℝ≥0 → ℝ} (hx : Continuous x) (hb : Continuous b)
    (hu : Integrable u (timeVolume 0 t)) {M : ℝ} (hvM : ∀ s, |v s| ≤ M)
    (hΔ : ∀ N, ∀ j < K N, x (τ N (j + 1)) - x (τ N j) =
      ∫ s, u s ∂(timeVolume (τ N j) (τ N (j + 1))) + v (τ N j) * (b (τ N (j + 1)) - b (τ N j)))
    {C : ℝ} (hQ : ∀ N, ∑ j ∈ Finset.range (K N),
      v (τ N j) ^ 2 * (b (τ N (j + 1)) - b (τ N j)) ^ 2 ≤ C) :
    Tendsto (fun N ↦ g t (x t) - g 0 (x 0) - ∑ j ∈ Finset.range (K N),
        (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j) +
          deriv (g (τ N j)) (x (τ N j)) * (x (τ N (j + 1)) - x (τ N j)) +
          deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
            (b (τ N (j + 1)) - b (τ N j)) ^ 2 / 2)) atTop (𝓝 0) := by
  -- Bounds on `x` over `[0, t]` and on `∂ₓₓg` over `[0, t] × [-R, R]`.
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hx.continuousOn
  simp only [Real.norm_eq_abs] at hR
  have hsub : Set.Icc (0 : ℝ) t ×ˢ Set.Icc (-R) R ⊆ Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    ((continuousOn_partialSpace2 hg).mono hsub)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans
    (hD (0, x 0) ⟨⟨le_rfl, NNReal.coe_nonneg t⟩, abs_le.1 (hR 0 ⟨le_rfl, zero_le⟩)⟩)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hvM 0)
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
  -- The integrals of `|u|` over the intervals add up to `A`.
  set A : ℝ := ∫ s, |u s| ∂(timeVolume 0 t)
  have hA0 : 0 ≤ A := integral_nonneg fun s ↦ abs_nonneg _
  have hsplit : ∀ N, A = ∑ j ∈ Finset.range (K N),
      ∫ s, |u s| ∂(timeVolume (τ N j) (τ N (j + 1))) := fun N ↦
    integral_timeVolume_eq_sum_partition hτ hτ0 hτK N hu.abs
  have hpiece : ∀ N, ∀ j < K N, ∫ s, |u s| ∂(timeVolume (τ N j) (τ N (j + 1))) ≤ A := by
    intro N j hj
    rw [hsplit N]
    exact Finset.single_le_sum (f := fun j ↦ ∫ s, |u s| ∂(timeVolume (τ N j) (τ N (j + 1))))
      (fun i _ ↦ integral_nonneg fun s ↦ abs_nonneg _) (Finset.mem_range.2 hj)
  refine tendsto_of_forall_eventually_abs_sub_le (↑t + 2 * A ^ 2 + 2 * C + D * A)
    fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hT⟩ := exists_taylor_remainder_le hg t R ε hε
  have hM1 : 0 < M + 1 := by linarith
  filter_upwards [eventually_partition_sub_le hτ hmesh hδ,
    eventually_abs_sub_le_partition hτ hτK hmesh hx.continuousOn (lt_min hδ hε),
    eventually_abs_sub_le_partition hτ hτK hmesh hb.continuousOn (div_pos hε hM1)]
    with N h1 h2 h3
  rw [sub_zero, htel N, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (K N),
      |g (τ N (j + 1)) (x (τ N (j + 1))) - g (τ N j) (x (τ N j)) -
        (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) *
            ((τ N (j + 1) : ℝ) - τ N j) +
          deriv (g (τ N j)) (x (τ N j)) * (x (τ N (j + 1)) - x (τ N j)) +
          deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
            (b (τ N (j + 1)) - b (τ N j)) ^ 2 / 2)| ≤
        ε * ((τ N (j + 1) : ℝ) - τ N j) +
          (2 * ε * A + D * ε) * |∫ s, u s ∂(timeVolume (τ N j) (τ N (j + 1)))| +
          2 * ε * (v (τ N j) ^ 2 * (b (τ N (j + 1)) - b (τ N j)) ^ 2) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hjt := partition_succ_le hτ hτK hj'
    have hjj := hτ N (Nat.le_succ j)
    have hxj : |x (τ N j)| ≤ R := hR _ ⟨zero_le, hjj.trans hjt⟩
    have hxj1 : |x (τ N (j + 1))| ≤ R := hR _ ⟨zero_le, hjt⟩
    have hdx := h2 j hj' (τ N (j + 1)) ⟨hjj, le_rfl⟩
    have hdb := h3 j hj' (τ N (j + 1)) ⟨hjj, le_rfl⟩
    have hc : |deriv (deriv (g (τ N j))) (x (τ N j))| ≤ D := by
      have := hD ((τ N j : ℝ), x (τ N j))
        ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hjj.trans hjt)⟩, abs_le.1 hxj⟩
      rwa [Real.norm_eq_abs] at this
    have hV : |v (τ N j) * (b (τ N (j + 1)) - b (τ N j))| ≤ ε := by
      rw [abs_mul]
      calc |v (τ N j)| * |b (τ N (j + 1)) - b (τ N j)| ≤ (M + 1) * (ε / (M + 1)) :=
            mul_le_mul (by linarith [hvM (τ N j)]) hdb (abs_nonneg _) hM1.le
        _ = ε := by field_simp
    exact abs_taylor_term_le
      (hT (τ N j) (τ N (j + 1)) (x (τ N j)) (x (τ N (j + 1))) (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.2 hjj) (NNReal.coe_le_coe.2 hjt) hxj hxj1 (h1 j hj')
        (hdx.trans (min_le_left _ _)))
      (hΔ N j hj') hc (hdx.trans (min_le_right _ _)) hV
      (abs_integral_le_integral_abs.trans (hpiece N j hj')) hε.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hsumτ N]
  have hU : ∑ j ∈ Finset.range (K N), |∫ s, u s ∂(timeVolume (τ N j) (τ N (j + 1)))| ≤ A := by
    rw [hsplit N]
    exact Finset.sum_le_sum fun j _ ↦ abs_integral_le_integral_abs
  have h4 := mul_le_mul_of_nonneg_left hU
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hε.le) hA0) (mul_nonneg hD0 hε.le))
  have h5 := mul_le_mul_of_nonneg_left (hQ N) (mul_nonneg zero_le_two hε.le)
  nlinarith

end AnalysisBase.Stochastic
