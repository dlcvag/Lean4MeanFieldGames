/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ElementaryMaximal
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.MartingaleUniformLimit

/-!
# The Itô integral on the class `W` has a continuous version

Øksendal, *Stochastic Differential Equations*, Section 3.3, p. 35, after (3.3.1): "As before there
exists a t-continuous version of this integral", for the Itô integral of a process `f` of the
class `W` (Definition 3.3.2), "as before" referring to Theorem 3.2.5 for the class `V`
(`AnalysisBase.Stochastic.exists_continuousOn_itoIntegral`). For `f ∈ W(0, T)` and a real Brownian
motion `B` for `ℱ` with almost surely continuous paths, there is a process `J`, measurable at each
time and with every path continuous on `[0, T]`, such that `J t = ∫_0^t f dB` almost surely for
every `t ∈ [0, T]`.

The proof is Øksendal's "as before", with the estimates in `L²` replaced by estimates in
probability, and with no stopping times in continuous time.

* **Approximation.** There are elementary processes `φ_n` on `[0, T]` with
  `∫_0^T (φ_n - f)² dt → 0` in probability (`exists_elementary_tendsto_lintegral_sq_sub`), and a
  subsequence of them has `P(∫_0^T (φ_{n+1} - φ_n)² dt > 8⁻ⁿ) ≤ 2 · 2⁻ⁿ`.
* **Maximal estimate.** For their indefinite integrals `I_n(t) = ∫_0^t φ_n dB`, the estimate
  `measure_sup_elementaryIntegralProcess_ge_le` with `ε = 2⁻ⁿ` and `δ = 8⁻ⁿ` bounds
  `P(sup_{t ∈ [0, T]} |I_{n+1}(t) - I_n(t)| ≥ 2⁻ⁿ)` by `3 · 2⁻ⁿ`.
* **Borel–Cantelli.** These bounds are summable, so on a measurable event of full measure the
  paths `t ↦ I_n(t, ω)` are continuous and, for `n` large, `2⁻ⁿ`-close to the next ones,
  uniformly on `[0, T]`. There they converge uniformly on `[0, T]`, to a limit continuous on
  `[0, T]`; off the event the version is `0`, so that every path is continuous on `[0, T]`.
* **Identification.** For `t ∈ [0, T]`, `I_n(t)` is almost surely the integral of `φ_n` on
  `[0, t]` (`elementaryIntegralProcess_ae_eq_itoIntegralW`), and these integrals converge in
  probability to `∫_0^t f dB` (`tendstoInMeasure_itoIntegralW_of_tendsto`), since
  `∫_0^t (φ_n - f)² dt ≤ ∫_0^T (φ_n - f)² dt`. The almost sure limit is then `∫_0^t f dB`
  almost surely.

## Main results

* `AnalysisBase.Stochastic.exists_elementary_fast_tendsto_lintegral_sq_sub`: the fast
  approximation.
* `AnalysisBase.Stochastic.exists_measurableSet_ae_dist_elementaryIntegralProcess_le`: the
  event on which the indefinite integrals converge uniformly.
* `AnalysisBase.Stochastic.tendstoInMeasure_elementaryIntegralProcess_itoIntegralW`: the
  indefinite integrals converge in probability to the integral on `W` at each time.
* `AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW`: the continuous version (Øksendal,
  Section 3.3, p. 35).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Two inequalities for squares -/

/-- `(p - q)² ≤ 2 (p - x)² + 2 (q - x)²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_sub_le_two_mul_add (p q x : ℝ) :
    ENNReal.ofReal ((p - q) ^ 2) ≤
      2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((q - x) ^ 2) := by
  have h : (p - q) ^ 2 ≤ 2 * (p - x) ^ 2 + 2 * (q - x) ^ 2 := by
    nlinarith [sq_nonneg (p - x + (q - x))]
  calc ENNReal.ofReal ((p - q) ^ 2) ≤ ENNReal.ofReal (2 * (p - x) ^ 2 + 2 * (q - x) ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((q - x) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- `∫ (p - q)² ≤ 2 ∫ (p - x)² + 2 ∫ (q - x)²`, for measurable `p` and `x`. -/
private lemma lintegral_sq_sub_le_two_mul_add {μ : Measure ℝ≥0} {p q x : ℝ≥0 → ℝ}
    (hp : Measurable p) (hx : Measurable x) :
    ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ ≤
      2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((q t - x t) ^ 2) ∂μ := by
  have hm : Measurable fun t ↦ 2 * ENNReal.ofReal ((p t - x t) ^ 2) :=
    (((hp.sub hx).pow_const 2).ennreal_ofReal).const_mul 2
  calc ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ
      ≤ ∫⁻ t, (2 * ENNReal.ofReal ((p t - x t) ^ 2) +
          2 * ENNReal.ofReal ((q t - x t) ^ 2)) ∂μ :=
        lintegral_mono fun t ↦ ofReal_sq_sub_le_two_mul_add _ _ _
    _ = 2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
          2 * ∫⁻ t, ENNReal.ofReal ((q t - x t) ^ 2) ∂μ := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
          lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]

/-- Lebesgue measure on `[0, t]` is at most Lebesgue measure on `[0, T]` for `t ≤ T`. -/
private lemma timeVolume_zero_le_of_le {t T : ℝ≥0} (ht : t ≤ T) :
    timeVolume 0 t ≤ timeVolume 0 T := by
  rw [timeVolume_eq_restrict le_rfl ht]
  exact Measure.restrict_le_self

/-! ### The fast approximation -/

/-- **A fast approximation by elementary processes** (Øksendal, Section 3.3): for a finite `P`
and `f ∈ W(0, T)`, there are elementary processes `Φ_n` on `[0, T]` with
`∫_0^T (Φ_n - f)² dt → 0` in probability and, for every `n`,
`P(∫_0^T (Φ_{n+1} - Φ_n)² dt > 8⁻ⁿ) ≤ 2 · 2⁻ⁿ`. -/
theorem exists_elementary_fast_tendsto_lintegral_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P 0 T) :
    ∃ Φ : ℕ → (ElementaryGen ℱ 0 T →₀ ℝ),
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((Φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume 0 T)}) atTop (𝓝 0)) ∧
      ∀ n, P {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ n) < ∫⁻ t,
        ENNReal.ofReal (((Φ (n + 1) - Φ n).sum fun g c ↦ c * g.process t ω) ^ 2)
          ∂(timeVolume 0 T)} ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
  obtain ⟨hfm, hfa, hfi⟩ := hf
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hfm hfa hfi
  -- For each `n`, an approximation within `8⁻ⁿ / 4` outside an event of probability `2⁻ⁿ`.
  have hsel : ∀ n : ℕ, ∃ m, P {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ n / 4) ≤ ∫⁻ t,
      ENNReal.ofReal ((((φ m).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume 0 T)} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦
    ((hφ _ (by positivity)).eventually
      (ge_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).exists
  choose k hk using hsel
  refine ⟨fun n ↦ φ (k n), fun ε hε ↦ ?_, fun n ↦ ?_⟩
  · -- Convergence in probability: eventually `8⁻ⁿ / 4 ≤ ε`.
    have hc : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n / 4) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)).div_const 4
      rwa [zero_div] at h
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rwa [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hc.eventually (ge_mem_nhds hε)] with n hn
    refine (measure_mono fun ω hω ↦ ?_).trans (hk n)
    exact (ENNReal.ofReal_le_ofReal hn).trans hω
  · -- Consecutive approximations are close outside the two events of `hk`.
    have hpm : ∀ m ω, Measurable fun t ↦ (φ m).sum fun g c ↦ c * g.process t ω := fun m ω ↦
      (measurable_uncurry_sum_process (φ m)).comp measurable_prodMk_right
    have hfω : ∀ ω, Measurable fun t ↦ f t ω := fun ω ↦ hfm.comp measurable_prodMk_right
    have h8 : (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 8) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    have hsub : {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ n) < ∫⁻ t,
        ENNReal.ofReal (((φ (k (n + 1)) - φ (k n)).sum fun g c ↦ c * g.process t ω) ^ 2)
          ∂(timeVolume 0 T)} ⊆
        {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ (n + 1) / 4) ≤ ∫⁻ t,
          ENNReal.ofReal ((((φ (k (n + 1))).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume 0 T)} ∪
        {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ n / 4) ≤ ∫⁻ t,
          ENNReal.ofReal ((((φ (k n)).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume 0 T)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
      refine (not_lt.2 ?_) hω
      have hdiff : ∀ t, ((φ (k (n + 1)) - φ (k n)).sum fun g c ↦ c * g.process t ω) =
          ((φ (k (n + 1))).sum fun g c ↦ c * g.process t ω) -
            (φ (k n)).sum fun g c ↦ c * g.process t ω := fun t ↦
        Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _
      simp only [hdiff]
      calc ∫⁻ t, ENNReal.ofReal ((((φ (k (n + 1))).sum fun g c ↦ c * g.process t ω) -
            (φ (k n)).sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume 0 T)
          ≤ 2 * ∫⁻ t, ENNReal.ofReal ((((φ (k (n + 1))).sum fun g c ↦ c * g.process t ω) -
              f t ω) ^ 2) ∂(timeVolume 0 T) +
            2 * ∫⁻ t, ENNReal.ofReal ((((φ (k n)).sum fun g c ↦ c * g.process t ω) -
              f t ω) ^ 2) ∂(timeVolume 0 T) :=
            lintegral_sq_sub_le_two_mul_add (hpm _ ω) (hfω ω)
        _ ≤ 2 * ENNReal.ofReal ((1 / 8 : ℝ) ^ (n + 1) / 4) +
              2 * ENNReal.ofReal ((1 / 8 : ℝ) ^ n / 4) := by
            gcongr
            · exact hcon.1.le
            · exact hcon.2.le
        _ = ENNReal.ofReal (2 * ((1 / 8 : ℝ) ^ (n + 1) / 4) + 2 * ((1 / 8 : ℝ) ^ n / 4)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal (by linarith)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hk (n + 1)) (hk n)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith

/-! ### Uniform convergence of the indefinite integrals -/

/-- **The good event** (Øksendal, Section 3.3, p. 35, "as before"): if the elementary processes
`Φ_n` on `[0, T]` have `P(∫_0^T (Φ_{n+1} - Φ_n)² dt > 8⁻ⁿ) ≤ 2 · 2⁻ⁿ`, there is a measurable
event of full measure on which every path `t ↦ ∫_0^t Φ_n dB` is continuous and, for `n` large
enough, `|∫_0^t Φ_n dB - ∫_0^t Φ_{n+1} dB| ≤ 2⁻ⁿ` for every `t ∈ [0, T]`. -/
theorem exists_measurableSet_ae_dist_elementaryIntegralProcess_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {Φ : ℕ → (ElementaryGen ℱ 0 T →₀ ℝ)}
    (hΦ : ∀ n, P {ω | ENNReal.ofReal ((1 / 8 : ℝ) ^ n) < ∫⁻ t,
      ENNReal.ofReal (((Φ (n + 1) - Φ n).sum fun g c ↦ c * g.process t ω) ^ 2)
        ∂(timeVolume 0 T)} ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n)) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G,
      (∀ n, Continuous fun t ↦ elementaryIntegralProcess B (Φ n) t ω) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, dist (elementaryIntegralProcess B (Φ n) t ω)
        (elementaryIntegralProcess B (Φ (n + 1)) t ω) ≤ (1 / 2 : ℝ) ^ n := by
  -- The maximal estimate for the consecutive differences.
  have hmax : ∀ n, P {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ ⨆ t ∈ Set.Icc 0 T,
      ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ} ≤
        ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ n) := by
    intro n
    refine (measure_sup_elementaryIntegralProcess_ge_le hB hBc zero_le (Φ (n + 1) - Φ n)
      (ε := (1 / 2 : ℝ) ^ n) (δ := (1 / 8 : ℝ) ^ n) (by positivity) (by positivity)).trans ?_
    refine (add_le_add (hΦ n) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h8 : (1 / 8 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hr : ((1 / 2 : ℝ) ^ n) ^ 3 / ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
      rw [div_eq_iff (pow_ne_zero 2 (by positivity))]
      ring
    rw [h8, hr]
    ring
  -- Borel–Cantelli.
  have hsum : ∑' n, P {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ ⨆ t ∈ Set.Icc 0 T,
      ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ} ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ n)) ?_
      (ENNReal.tsum_le_tsum hmax)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3)]
    exact ENNReal.ofReal_ne_top
  have hgood : ∀ᵐ ω ∂P, (∀ n, Continuous fun t ↦ elementaryIntegralProcess B (Φ n) t ω) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, dist (elementaryIntegralProcess B (Φ n) t ω)
        (elementaryIntegralProcess B (Φ (n + 1)) t ω) ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [hBc, ae_eventually_notMem hsum] with ω hω h2
    refine ⟨fun n ↦ continuous_elementaryIntegralProcess (Φ n) hω, h2.mono fun n hn t ht ↦ ?_⟩
    have hlt : ⨆ t ∈ Set.Icc 0 T, ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := not_le.1 hn
    have hle : ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ ≤
        ⨆ t ∈ Set.Icc 0 T, ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ :=
      le_iSup₂ (f := fun t (_ : t ∈ Set.Icc 0 T) ↦
        ‖elementaryIntegralProcess B (Φ (n + 1) - Φ n) t ω‖ₑ) t ht
    have h3 := hle.trans_lt hlt
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity),
      elementaryIntegralProcess_sub] at h3
    rw [dist_comm, dist_eq_norm]
    exact h3.le
  obtain ⟨G, hG, hGmeas, hGgood⟩ := hgood.exists_measurable_mem
  exact ⟨G, hGmeas, hG, hGgood⟩

/-! ### Identification of the limit -/

/-- **The indefinite integrals converge to the integral on `W`**: for a real Brownian motion `B`
for `ℱ`, a jointly measurable `f` and elementary processes `Φ_n` on `[0, T]` with
`∫_0^T (Φ_n - f)² dt → 0` in probability, `∫_0^t Φ_n dB → ∫_0^t f dB` in probability for every
`t ≤ T`. -/
theorem tendstoInMeasure_elementaryIntegralProcess_itoIntegralW {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) {Φ : ℕ → (ElementaryGen ℱ 0 T →₀ ℝ)}
    (hΦ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((Φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume 0 T)}) atTop (𝓝 0))
    {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure P (fun n ↦ elementaryIntegralProcess B (Φ n) t) atTop
      (itoIntegralW B ℱ P 0 t f) := by
  have hlim : TendstoInMeasure P (fun n ↦ itoIntegralW B ℱ P 0 t
      (fun r ω ↦ (Φ n).sum fun g c ↦ c * g.process r ω)) atTop (itoIntegralW B ℱ P 0 t f) := by
    refine tendstoInMeasure_itoIntegralW_of_tendsto hB (zero_le : (0 : ℝ≥0) ≤ t)
      (fun n ↦ sum_process_mem_itoClassW (Φ n) 0 t)
      (fun ω ↦ (hfm.comp measurable_prodMk_right).aemeasurable) fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hΦ ε hε)
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine measure_mono fun ω hω ↦ ?_
    exact le_trans hω (lintegral_mono' (timeVolume_zero_le_of_le ht) le_rfl)
  exact hlim.congr_left fun n ↦ (elementaryIntegralProcess_ae_eq_itoIntegralW hB (Φ n) t).symm

/-! ### The continuous version -/

/-- **The Itô integral on `W` has a continuous version** (Øksendal, Section 3.3, p. 35). For a real
Brownian motion `B` for `ℱ` with almost surely continuous paths and `f ∈ W(0, T)`, there is a
process `J` with each `J t` measurable and every path continuous on `[0, T]`, such that
`J t = ∫_0^t f dB` almost surely for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P 0 T) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegralW B ℱ P 0 t f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hfm : Measurable (Function.uncurry f) := hf.1
  obtain ⟨Φ, hΦconv, hΦfast⟩ := exists_elementary_fast_tendsto_lintegral_sq_sub hf
  obtain ⟨G, hGmeas, hGae, hGgood⟩ :=
    exists_measurableSet_ae_dist_elementaryIntegralProcess_le hB hBc hΦfast
  have hunif : ∀ ω ∈ G, TendstoUniformlyOn (fun n t ↦ elementaryIntegralProcess B (Φ n) t ω)
      (fun t ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)) atTop
      (Set.Icc 0 T) :=
    fun ω hω ↦ tendstoUniformlyOn_limUnder_of_dist_le_geometric (hGgood ω hω).2
  refine ⟨fun t ↦ G.indicator (fun ω ↦ limUnder atTop
    (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)), fun t ↦ ?_, fun ω ↦ ?_, fun t ht ↦ ?_⟩
  · exact (StronglyMeasurable.limUnder fun n ↦
      ((martingale_elementaryIntegralProcess hB (Φ n)).stronglyAdapted t).mono
        (ℱ.le t)).measurable.indicator hGmeas
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hunif ω hω).continuousOn
        (Frequently.of_forall fun n ↦ ((hGgood ω hω).1 n).continuousOn)
    · simp only [Set.indicator_of_notMem hω]
      exact continuousOn_const
  · obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_elementaryIntegralProcess_itoIntegralW hB hfm hΦconv
        ht.2).exists_seq_tendsto_ae
    filter_upwards [hae, hGae] with ω hω hωG
    simp only [Set.indicator_of_mem hωG]
    exact tendsto_nhds_unique (((hunif ω hωG).tendsto_at ht).comp hns.tendsto_atTop) hω

end AnalysisBase.Stochastic
