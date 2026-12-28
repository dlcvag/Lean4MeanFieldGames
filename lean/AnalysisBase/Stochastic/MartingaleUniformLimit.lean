/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.DoobMaximal

/-!
# Continuous limits of martingales converging fast in `L²` (Øksendal, proof of Theorem 3.2.5)

This file contains the limit argument of Øksendal's proof that the Itô integral has a continuous
version (Øksendal, *Stochastic Differential Equations*, Theorem 3.2.5; see also Karatzas–Shreve).
Let `I n` be martingales with almost surely continuous paths, square integrable at time `T`, with
`E[(I_{n+1}(T) - I_n(T))²] ≤ 4 · 64⁻ⁿ`, and suppose that `I_n(t) → Y_t` in `L²` for every
`t ∈ [0, T]`. Then `Y` has a version `J` whose paths are continuous on `[0, T]`.

The proof follows the book.

* **Doob's inequality.** The difference `I_{n+1} - I_n` is a martingale with almost surely
  continuous paths, so Doob's maximal inequality (`doob_maximal_ineq_banach`, with `p = 2` and
  `ε = 2⁻ⁿ`) bounds `P[sup_{t ∈ [0, T]} |I_{n+1}(t) - I_n(t)| ≥ 2⁻ⁿ]` by `4 · 16⁻ⁿ`.
* **Borel–Cantelli.** These bounds are summable, so for almost every `ω` the paths
  `t ↦ I_n(t, ω)` are all continuous and, for `n` large enough,
  `|I_{n+1}(t, ω) - I_n(t, ω)| ≤ 2⁻ⁿ` for every `t ∈ [0, T]`.
* **Uniform limit.** On that event the paths converge uniformly on `[0, T]`, so their limit is
  continuous on `[0, T]`. Off a measurable null set containing the complement of that event the
  version is set to `0`, so that every path of the version, not only almost every one, is
  continuous on `[0, T]`.
* **Identification.** Convergence in `L²` implies convergence in measure, so a subsequence of
  `I_n(t)` converges to `Y_t` almost surely, and the limit of the whole sequence is `Y_t`
  almost surely.

## Main results

* `AnalysisBase.Stochastic.tendstoUniformlyOn_limUnder_of_dist_le_geometric`: a sequence of
  functions whose consecutive distances are eventually bounded by `2⁻ⁿ` on a set converges
  uniformly on that set to its pointwise limit.
* `AnalysisBase.Stochastic.measure_sup_sub_ge_le`: Doob's inequality for the consecutive
  differences, `P[sup_{t ∈ [0, T]} |I_{n+1}(t) - I_n(t)| ≥ 2⁻ⁿ] ≤ 4 · 16⁻ⁿ`.
* `AnalysisBase.Stochastic.exists_measurableSet_ae_dist_le_geometric`: a measurable event of full
  measure on which the paths are continuous and eventually `2⁻ⁿ`-close, uniformly on `[0, T]`.
* `AnalysisBase.Stochastic.exists_continuousOn_limit_of_martingale`: martingales with almost
  surely continuous paths converging fast in `L²` at time `T` have a limit with paths continuous
  on `[0, T]`, which is a version of their `L²` limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Uniform limits of geometrically Cauchy sequences -/

/-- **Uniform limit of a geometrically Cauchy sequence.** If, for all `n` large enough,
`dist (F n t) (F (n + 1) t) ≤ 2⁻ⁿ` for every `t ∈ s`, then `F n` converges uniformly on `s` to
its pointwise limit `t ↦ lim_n F n t`. -/
theorem tendstoUniformlyOn_limUnder_of_dist_le_geometric {α E : Type*} [MetricSpace E]
    [CompleteSpace E] [Nonempty E] {F : ℕ → α → E} {s : Set α}
    (h : ∀ᶠ n in atTop, ∀ t ∈ s, dist (F n t) (F (n + 1) t) ≤ (1 / 2 : ℝ) ^ n) :
    TendstoUniformlyOn F (fun t ↦ limUnder atTop (F · t)) atTop s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  -- The sequences `k ↦ F (k + N) t` are geometrically Cauchy, with ratio `1 / 2`.
  have hgeom : ∀ t ∈ s, ∀ k, dist (F (k + N) t) (F (k + 1 + N) t) ≤
      (1 / 2 : ℝ) ^ N * (1 / 2) ^ k := by
    intro t ht k
    rw [← pow_add, add_comm N k, add_right_comm]
    exact hN (k + N) (Nat.le_add_left N k) t ht
  have hlim : ∀ t ∈ s, Tendsto (fun k ↦ F (k + N) t) atTop (𝓝 (limUnder atTop (F · t))) := by
    intro t ht
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ N) (by norm_num) (hgeom t ht))
    rwa [((tendsto_add_atTop_iff_nat N).1 ha).limUnder_eq]
  have hbound : ∀ t ∈ s, ∀ k, dist (F (k + N) t) (limUnder atTop (F · t)) ≤
      2 * (1 / 2 : ℝ) ^ k := by
    intro t ht k
    calc dist (F (k + N) t) (limUnder atTop (F · t))
        ≤ (1 / 2 : ℝ) ^ N * (1 / 2) ^ k / (1 - 1 / 2) :=
          dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ N) (by norm_num)
            (hgeom t ht) (hlim t ht) k
      _ = 2 * (1 / 2 : ℝ) ^ N * (1 / 2) ^ k := by ring
      _ ≤ 2 * 1 * (1 / 2) ^ k := by
          gcongr
          exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 2 * (1 / 2) ^ k := by ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (k₀ + N)] with n hn t ht
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  rw [dist_comm]
  calc dist (F (k + N) t) (limUnder atTop (F · t)) ≤ 2 * (1 / 2 : ℝ) ^ k := hbound t ht k
    _ ≤ 2 * (1 / 2 : ℝ) ^ k₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (by norm_num)
    _ < 2 * (ε / 2) := by gcongr
    _ = ε := by ring

/-! ### Doob's inequality for the consecutive differences -/

section Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {I : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **Doob's inequality for consecutive differences**: if `E[(I_{n+1}(T) - I_n(T))²] ≤ 4 · 64⁻ⁿ`,
then `P[sup_{t ∈ [0, T]} |I_{n+1}(t) - I_n(t)| ≥ 2⁻ⁿ] ≤ 4 · 16⁻ⁿ`. -/
theorem measure_sup_sub_ge_le (hmart : ∀ n, Martingale (I n) ℱ P)
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ I n t ω) (hL2 : ∀ n, MemLp (I n T) 2 P)
    (hsq : ∀ n, ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n) (n : ℕ) :
    P {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ ⨆ t ∈ Set.Icc 0 T, ‖(I (n + 1) - I n) t ω‖ₑ} ≤
      ENNReal.ofReal (4 * (1 / 16 : ℝ) ^ n) := by
  have hM : Martingale (I (n + 1) - I n) ℱ P := (hmart (n + 1)).sub (hmart n)
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ (I (n + 1) - I n) t ω := by
    filter_upwards [hcont (n + 1), hcont n] with ω h1 h2
    exact h1.sub h2
  have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine (doob_maximal_ineq_banach hM hc (p := 2) (by norm_num) T hpos).trans ?_
  have hint : Integrable (fun ω ↦ (I (n + 1) T ω - I n T ω) ^ 2) P :=
    ((hL2 (n + 1)).sub (hL2 n)).integrable_sq
  have hlint : ∫⁻ ω, ‖(I (n + 1) - I n) T ω‖ₑ ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_two, Pi.sub_apply, Pi.sub_apply, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 / ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) = 4 ^ n := by
    rw [Real.rpow_two, ← pow_mul, pow_mul', ← one_div_pow]
    norm_num
  rw [h4]
  calc (4 : ℝ) ^ n * ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 ^ n * (4 * (1 / 64) ^ n) := by
        gcongr
        exact hsq n
    _ = 4 * (1 / 16 : ℝ) ^ n := by
        rw [mul_left_comm, ← mul_pow]
        norm_num

/-- **The good event.** Under the hypotheses of `measure_sup_sub_ge_le`, there is a measurable set
of full measure on which every path `t ↦ I_n(t, ω)` is continuous and, for `n` large enough,
`|I_n(t, ω) - I_{n+1}(t, ω)| ≤ 2⁻ⁿ` for every `t ∈ [0, T]`. -/
theorem exists_measurableSet_ae_dist_le_geometric (hmart : ∀ n, Martingale (I n) ℱ P)
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ I n t ω) (hL2 : ∀ n, MemLp (I n T) 2 P)
    (hsq : ∀ n, ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G,
      (∀ n, Continuous fun t ↦ I n t ω) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, dist (I n t ω) (I (n + 1) t ω) ≤ (1 / 2 : ℝ) ^ n := by
  -- Borel–Cantelli: the events of Doob's inequality have summable probabilities.
  have hsum : ∑' n, P {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤
      ⨆ t ∈ Set.Icc 0 T, ‖(I (n + 1) - I n) t ω‖ₑ} ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (4 * (1 / 16 : ℝ) ^ n)) ?_
      (ENNReal.tsum_le_tsum fun n ↦ measure_sup_sub_ge_le hmart hcont hL2 hsq n)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4)]
    exact ENNReal.ofReal_ne_top
  have hgood : ∀ᵐ ω ∂P, (∀ n, Continuous fun t ↦ I n t ω) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, dist (I n t ω) (I (n + 1) t ω) ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [ae_all_iff.2 hcont, ae_eventually_notMem hsum] with ω h1 h2
    refine ⟨h1, h2.mono fun n hn t ht ↦ ?_⟩
    have hlt : ⨆ t ∈ Set.Icc 0 T, ‖(I (n + 1) - I n) t ω‖ₑ <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := not_le.1 hn
    have hle : ‖(I (n + 1) - I n) t ω‖ₑ ≤ ⨆ t ∈ Set.Icc 0 T, ‖(I (n + 1) - I n) t ω‖ₑ :=
      le_iSup₂ (f := fun t (_ : t ∈ Set.Icc 0 T) ↦ ‖(I (n + 1) - I n) t ω‖ₑ) t ht
    have h3 := hle.trans_lt hlt
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h3
    rw [dist_comm, dist_eq_norm]
    exact h3.le
  obtain ⟨G, hG, hGmeas, hGgood⟩ := hgood.exists_measurable_mem
  exact ⟨G, hGmeas, hG, hGgood⟩

end Martingales

/-! ### The continuous version -/

/-- **Continuous limit of martingales converging fast in `L²`** (the limit argument of Øksendal's
proof of Theorem 3.2.5). Let `I n` be martingales with almost surely continuous paths, square
integrable at time `T`, with `E[(I_{n+1}(T) - I_n(T))²] ≤ 4 · 64⁻ⁿ`, and suppose that
`I_n(t) → Y_t` in `L²` for every `t ∈ [0, T]`. Then there is a process `J`, measurable at each
time, whose paths are all continuous on `[0, T]`, with `J_t = Y_t` almost surely for every
`t ∈ [0, T]`. -/
theorem exists_continuousOn_limit_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {I : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hmart : ∀ n, Martingale (I n) ℱ P)
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ I n t ω)
    (hL2 : ∀ n, MemLp (I n T) 2 P)
    (hsq : ∀ n, ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n)
    (hconv : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ eLpNorm (I n t - Y t) 2 P) atTop (𝓝 0)) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] Y t := by
  obtain ⟨G, hGmeas, hGae, hGgood⟩ :=
    exists_measurableSet_ae_dist_le_geometric hmart hcont hL2 hsq
  have hunif : ∀ ω ∈ G, TendstoUniformlyOn (fun n t ↦ I n t ω)
      (fun t ↦ limUnder atTop (fun n ↦ I n t ω)) atTop (Set.Icc 0 T) :=
    fun ω hω ↦ tendstoUniformlyOn_limUnder_of_dist_le_geometric (hGgood ω hω).2
  refine ⟨fun t ↦ G.indicator (fun ω ↦ limUnder atTop (fun n ↦ I n t ω)), fun t ↦ ?_,
    fun ω ↦ ?_, fun t ht ↦ ?_⟩
  · exact (StronglyMeasurable.limUnder fun n ↦
      ((hmart n).stronglyAdapted t).mono (ℱ.le t)).measurable.indicator hGmeas
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hunif ω hω).continuousOn
        (Frequently.of_forall fun n ↦ ((hGgood ω hω).1 n).continuousOn)
    · simp only [Set.indicator_of_notMem hω]
      exact continuousOn_const
  · obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ I n t)
      (by norm_num) (hconv t ht)).exists_seq_tendsto_ae
    filter_upwards [hae, hGae] with ω hω hωG
    simp only [Set.indicator_of_mem hωG]
    exact tendsto_nhds_unique (((hunif ω hωG).tendsto_at ht).comp hns.tendsto_atTop) hω

end AnalysisBase.Stochastic
