/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaLimits
import AnalysisBase.Stochastic.ItoIntegralWContinuity

/-! # Integration by parts for the Itô integral, along one sequence of partitions

Øksendal, *Stochastic Differential Equations*, Theorem 4.1.5: if `f(s, ω)` is continuous in
`s ∈ [0, t]` (and of bounded variation), then `∫_0^t f dB = f(t) B_t - ∫_0^t B df`. This file
proves the stochastic half of it: along a sequence of partitions
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` whose mesh tends to `0`, for almost every `ω`, if the
Riemann–Stieltjes sums `∑_j B(τ_{j+1}) (f(τ_{j+1}) - f(τ_j))` converge to some `L`, then
`∫_0^t f dB = f(t) B_t - f(0) B_0 - L`. That the sums converge, for a path of bounded variation, is
a statement about real functions, proved elsewhere.

The proof is summation by parts. For every `ω` and every partition,
`∑_j f(τ_j) (B(τ_{j+1}) - B(τ_j)) = f(t) B_t - f(0) B_0 - ∑_j B(τ_{j+1}) (f(τ_{j+1}) - f(τ_j))`,
so where the right-point sums converge to `L`, the left-point sums converge to
`f(t) B_t - f(0) B_0 - L`. When `f` is bounded, the left-point sums converge in probability to
`∫_0^t f dB` (`tendstoInMeasure_sum_mul_inc_itoIntegralW`), hence almost surely along a
subsequence, which identifies the limit. In general, `f` is cut off at the levels `±M`. Along
almost every path `f` is continuous, hence bounded, on `[0, t]`, so the cut-off agrees with `f` on
`[0, t]` once `M` is large: its Riemann–Stieltjes sums and its values at `0` and `t` are those of
`f`, and `∫_0^t (f_M - f)² ds` is `0`. By the continuity in probability of the integral on
`W(0, t)` (`tendstoInMeasure_itoIntegralW_of_tendsto`), `∫_0^t f_M dB → ∫_0^t f dB` in
probability, hence almost surely along a subsequence, and along it the formula for `f_M` passes to
the limit.

## Main results

* `AnalysisBase.Stochastic.ae_itoIntegralW_eq_of_tendsto_sum_mul_sub` -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Summation by parts**: `∑_{j<n} u_j (v_{j+1} - v_j) + ∑_{j<n} v_{j+1} (u_{j+1} - u_j)`
telescopes to `u_n v_n - u_0 v_0`. -/
private lemma sum_mul_sub_add_sum_mul_sub (n : ℕ) (u v : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, u j * (v (j + 1) - v j) +
      ∑ j ∈ Finset.range n, v (j + 1) * (u (j + 1) - u j) = u n * v n - u 0 * v 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_range_sub (fun j ↦ u j * v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The left-point sums, by summation by parts**: along a partition `0 = τ_0 ≤ ⋯ ≤ τ_K = t`,
`∑_j f(τ_j) (B(τ_{j+1}) - B(τ_j)) = f(t) B_t - f(0) B_0 - ∑_j B(τ_{j+1}) (f(τ_{j+1}) - f(τ_j))`. -/
private lemma sum_mul_inc_eq_sub_sum_mul_sub {Ω : Type*} {B f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0} (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (N : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (K N), f (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω) =
      f t ω * B t ω - f 0 ω * B 0 ω - ∑ j ∈ Finset.range (K N),
        B (τ N (j + 1)) ω * (f (τ N (j + 1)) ω - f (τ N j) ω) := by
  have h := sum_mul_sub_add_sum_mul_sub (K N) (fun j ↦ f (τ N j) ω) (fun j ↦ B (τ N j) ω)
  simp only [hτK, hτ0] at h
  linarith

/-- **Integration by parts along partitions, for a bounded integrand**: the statement of
`ae_itoIntegralW_eq_of_tendsto_sum_mul_sub` when `|f(s, ω)| ≤ D` for all `s ≤ t` and all `ω`. -/
private lemma ae_itoIntegralW_eq_of_tendsto_sum_mul_sub_of_bound {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B f : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Set.Icc 0 t)) {D : ℝ}
    (hfD : ∀ s ω, s ≤ t → |f s ω| ≤ D) :
    ∀ᵐ ω ∂P, ∀ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
        B (τ N (j + 1)) ω * (f (τ N (j + 1)) ω - f (τ N j) ω)) atTop (𝓝 L) →
      itoIntegralW B ℱ P 0 t f ω = f t ω * B t ω - f 0 ω * B 0 ω - L := by
  -- the left-point sums converge in probability to `∫_0^t f dB`
  have hconv : TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N),
      f (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω)) atTop (itoIntegralW B ℱ P 0 t f) := by
    have h := tendstoInMeasure_sum_mul_inc_itoIntegralW hB hτ hτ0 hτK hmesh hfm hfa hfc hfD
      (v := fun _ _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ measurable_const) (M := 1)
      (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ rfl)
    simpa only [mul_one] using h
  -- hence almost surely along a subsequence
  obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
  filter_upwards [hae] with ω hω L hL
  -- by summation by parts, the left-point sums converge to `f(t) B_t - f(0) B_0 - L`
  have hc : Tendsto (fun _ : ℕ ↦ f t ω * B t ω - f 0 ω * B 0 ω) atTop
      (𝓝 (f t ω * B t ω - f 0 ω * B 0 ω)) := tendsto_const_nhds
  have hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      f (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω)) atTop
      (𝓝 (f t ω * B t ω - f 0 ω * B 0 ω - L)) :=
    (hc.sub hL).congr fun N ↦ (sum_mul_inc_eq_sub_sum_mul_sub hτ0 hτK N ω).symm
  exact tendsto_nhds_unique hω (hlim.comp hns.tendsto_atTop)

/-- **Integration by parts for the Itô integral, along one sequence of partitions** (Øksendal,
Theorem 4.1.5): let `B` be a real Brownian motion for `ℱ`, let `f(s, ω)` be jointly measurable,
adapted to `ℱ`, and, for almost every `ω`, continuous in `s ∈ [0, t]`, and let
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` be partitions of `[0, t]` whose mesh tends to `0`. Then for almost
every `ω`, if the Riemann–Stieltjes sums `∑_j B(τ_{j+1}) (f(τ_{j+1}) - f(τ_j))` converge to `L`,
then `∫_0^t f dB = f(t) B_t - f(0) B_0 - L`. -/
theorem ae_itoIntegralW_eq_of_tendsto_sum_mul_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B f : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Set.Icc 0 t)) :
    ∀ᵐ ω ∂P, ∀ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
        B (τ N (j + 1)) ω * (f (τ N (j + 1)) ω - f (τ N j) ω)) atTop (𝓝 L) →
      itoIntegralW B ℱ P 0 t f ω = f t ω * B t ω - f 0 ω * B 0 ω - L := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hle : ∀ N, ∀ j < K N, τ N (j + 1) ≤ t := fun N j hj ↦ (hτ N hj).trans_eq (hτK N)
  have hle' : ∀ N, ∀ j < K N, τ N j ≤ t := fun N j hj ↦ (hτ N j.le_succ).trans (hle N j hj)
  -- the cut-offs `f_M = max (-M) (min M f)` of `f` at the levels `±M`
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ≥0 → Ω → ℝ,
      ∀ M s ω, F M s ω = max (-(M : ℝ)) (min (M : ℝ) (f s ω)) :=
    ⟨fun M s ω ↦ max (-(M : ℝ)) (min (M : ℝ) (f s ω)), fun _ _ _ ↦ rfl⟩
  have hcont : ∀ M : ℕ, Continuous fun x : ℝ ↦ max (-(M : ℝ)) (min (M : ℝ) x) := fun _ ↦
    continuous_const.max (continuous_const.min continuous_id)
  have hFm : ∀ M, Measurable (Function.uncurry (F M)) := fun M ↦ by
    have e : Function.uncurry (F M) =
        (fun x : ℝ ↦ max (-(M : ℝ)) (min (M : ℝ) x)) ∘ Function.uncurry f :=
      funext fun p ↦ hF M p.1 p.2
    rw [e]
    exact (hcont M).measurable.comp hfm
  have hFa : ∀ M, Adapted ℱ (F M) := fun M s ↦ by
    have e : F M s = (fun x : ℝ ↦ max (-(M : ℝ)) (min (M : ℝ) x)) ∘ f s :=
      funext fun ω ↦ hF M s ω
    rw [e]
    exact (hcont M).measurable.comp (hfa s)
  have hFc : ∀ M, ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ F M s ω) (Set.Icc 0 t) := fun M ↦ by
    filter_upwards [hfc] with ω hω
    have e : (fun s ↦ F M s ω) =
        (fun x : ℝ ↦ max (-(M : ℝ)) (min (M : ℝ) x)) ∘ fun s ↦ f s ω :=
      funext fun s ↦ hF M s ω
    rw [e]
    exact (hcont M).comp_continuousOn hω
  have hFD : ∀ M : ℕ, ∀ s ω, |F M s ω| ≤ M := fun M s ω ↦ by
    rw [hF]
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hFeq : ∀ M : ℕ, ∀ s ω, |f s ω| ≤ M → F M s ω = f s ω := fun M s ω h ↦ by
    rw [hF, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  -- the cut-offs are in `W(0, t)`
  have hFW : ∀ M : ℕ, F M ∈ itoClassW ℱ P 0 t := fun M ↦ by
    refine ⟨hFm M, hFa M, ae_of_all _ fun ω ↦ ?_⟩
    calc ∫⁻ s, ENNReal.ofReal (F M s ω ^ 2) ∂(timeVolume 0 t)
        ≤ ∫⁻ _, ENNReal.ofReal ((M : ℝ) ^ 2) ∂(timeVolume 0 t) :=
          lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
            (sq_le_sq.2 ((hFD M s ω).trans (le_abs_self _)))
      _ < ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- along a path continuous on `[0, t]`, the cut-offs agree with `f` on `[0, t]` once `M` is large
  have hpath : ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ∀ s : ℝ≥0, s ≤ t → F M s ω = f s ω := by
    filter_upwards [hfc] with ω hω
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hω
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge C
    filter_upwards [eventually_ge_atTop M₀] with M hM s hs
    have h1 := hC s ⟨zero_le, hs⟩
    rw [Real.norm_eq_abs] at h1
    have h2 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
    exact hFeq M s ω (by linarith)
  -- the formula for each cut-off, for all `M` at once
  have hbdd : ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      B (τ N (j + 1)) ω * (F M (τ N (j + 1)) ω - F M (τ N j) ω)) atTop (𝓝 L) →
      itoIntegralW B ℱ P 0 t (F M) ω = F M t ω * B t ω - F M 0 ω * B 0 ω - L :=
    ae_all_iff.2 fun M ↦ ae_itoIntegralW_eq_of_tendsto_sum_mul_sub_of_bound hB hτ hτ0 hτK hmesh
      (hFm M) (hFa M) (hFc M) (fun s ω _ ↦ hFD M s ω)
  -- the integrals of the cut-offs converge in probability to `∫_0^t f dB`
  have hconv : TendstoInMeasure P (fun M ↦ itoIntegralW B ℱ P 0 t (F M)) atTop
      (itoIntegralW B ℱ P 0 t f) := by
    refine tendstoInMeasure_itoIntegralW_of_tendsto hB zero_le hFW
      (fun ω ↦ hfm.of_uncurry_right.aemeasurable) ?_
    intro ε hε
    have hmeas : ∀ M : ℕ, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ s,
        ENNReal.ofReal ((F M s ω - f s ω) ^ 2) ∂(timeVolume 0 t)} := fun M ↦
      measurableSet_le measurable_const (Measurable.lintegral_prod_left
        (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal ((F M s ω - f s ω) ^ 2))
        (ENNReal.measurable_ofReal.comp (((hFm M).sub hfm).pow_const 2)))
    have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using h0
    · filter_upwards [hpath] with ω hω
      filter_upwards [hω] with M hM
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      have hIcc : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t :=
        ae_restrict_mem measurableSet_Icc
      have hzero : ∫⁻ s, ENNReal.ofReal ((F M s ω - f s ω) ^ 2) ∂(timeVolume 0 t) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hIcc] with s hs
        rw [hM s hs.2]
        simp
      rw [hzero]
      exact ENNReal.ofReal_pos.2 hε
  -- a subsequence converges almost surely; along it the formulas for the cut-offs pass to the limit
  obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
  filter_upwards [hae, hbdd, hpath] with ω hωae hωbdd hωpath L hL
  have hlim : Tendsto (fun i ↦ itoIntegralW B ℱ P 0 t (F (ns i)) ω) atTop
      (𝓝 (f t ω * B t ω - f 0 ω * B 0 ω - L)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually hωpath] with i hi
    have hsums : ∀ N, ∑ j ∈ Finset.range (K N),
        B (τ N (j + 1)) ω * (f (τ N (j + 1)) ω - f (τ N j) ω) =
        ∑ j ∈ Finset.range (K N),
          B (τ N (j + 1)) ω * (F (ns i) (τ N (j + 1)) ω - F (ns i) (τ N j) ω) := fun N ↦ by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [hi _ (hle N j hj'), hi _ (hle' N j hj')]
    rw [hωbdd (ns i) L (hL.congr hsums), hi t le_rfl, hi 0 zero_le]
  exact tendsto_nhds_unique hωae hlim

end AnalysisBase.Stochastic
