/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoElementaryEstimate

/-! # The limit in probability of the integrals depends only on the process

Øksendal, *Stochastic Differential Equations*, Section 3.3, before (3.3.1), extends the Itô
integral to the class `W`: if elementary processes `φ_n` satisfy `∫_S^T (φ_n - f)² dt → 0` in
probability, then `∫_S^T φ_n dB` converges in probability, and the limit, `∫_S^T f dB`, does not
depend on the sequence `φ_n`. This file proves that last point: two such sequences `φ_n`, `ψ_n`
have limits in probability that agree almost surely.

The proof applies the estimate (3.3.1), `P(|∫ φ dB| ≥ ε) ≤ P(∫ φ² dt > δ) + δ / ε²`
(`measure_abs_elementaryIntegral_ge_le`), to `φ_n - ψ_n`, and bounds `∫ (φ_n - ψ_n)² dt` by
`2 ∫ (φ_n - f)² dt + 2 ∫ (ψ_n - f)² dt`.

That bound needs `t ↦ f(t, ω)` to be measurable (almost everywhere) for each `ω`, and the theorem
assumes it: Øksendal's class `W` asks for joint measurability. Without it the statement is false.
The integral `∫⁻` of a function that is not measurable is a lower integral, and it is not
subadditive: if `A ⊆ [0, 1)` and `[0, 1) \ A` both have inner measure `0` (a Bernstein set), then
for `f(t, ω) = 1_A(t)`, `φ_n = 0` and `ψ_n = 1_{[0, 1)}` both have `∫_0^1 (· - f)² dt = 0`, while
`∫_0^1 φ_n dB = 0` and `∫_0^1 ψ_n dB = B_1 - B_0`.

## Main results

* `AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral`
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The pointwise inequality `(p - q)² ≤ 2 (p - x)² + 2 (q - x)²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_sub_le_two_mul (p q x : ℝ) :
    ENNReal.ofReal ((p - q) ^ 2) ≤
      2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((q - x) ^ 2) := by
  have h : (p - q) ^ 2 ≤ 2 * (p - x) ^ 2 + 2 * (q - x) ^ 2 := by
    nlinarith [sq_nonneg (p + q - 2 * x)]
  calc ENNReal.ofReal ((p - q) ^ 2) ≤ ENNReal.ofReal (2 * (p - x) ^ 2 + 2 * (q - x) ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((q - x) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The bound `∫ (p - q)² ≤ 2 ∫ (p - x)² + 2 ∫ (q - x)²`, when `p - x` is a.e.-measurable. -/
private lemma lintegral_ofReal_sq_sub_le {μ : Measure ℝ≥0} {p q x : ℝ≥0 → ℝ}
    (hpx : AEMeasurable (fun t ↦ p t - x t) μ) :
    ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ ≤
      2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((q t - x t) ^ 2) ∂μ := by
  calc ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ
      ≤ ∫⁻ t, (2 * ENNReal.ofReal ((p t - x t) ^ 2) + 2 * ENNReal.ofReal ((q t - x t) ^ 2)) ∂μ :=
        lintegral_mono fun t ↦ ofReal_sq_sub_le_two_mul (p t) (q t) (x t)
    _ = 2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((q t - x t) ^ 2) ∂μ := by
      rw [lintegral_add_left' ((hpx.pow_const 2).ennreal_ofReal.const_mul 2),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- The process of an elementary process is measurable in time. -/
private lemma measurable_sum_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) :
    Measurable fun t ↦ φ.sum fun g c ↦ c * g.process t ω := by
  refine Finset.measurable_sum _ fun g _ ↦ ?_
  exact ((measurable_one.indicator measurableSet_Ico).mul_const _).const_mul _

/-- The estimate (3.3.1) for a difference: for elementary processes `φ`, `ψ` on `[S, T]`, `ε > 0`
and `δ ≥ 0`, `P(|∫ φ dB - ∫ ψ dB| ≥ ε)` is at most
`P(∫ (φ - f)² dt ≥ δ / 4) + P(∫ (ψ - f)² dt ≥ δ / 4) + δ / ε²`. -/
private lemma measure_abs_sub_elementaryIntegral_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    (φ ψ : ElementaryGen ℱ S T →₀ ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |elementaryIntegral B ℱ P S T φ ω - elementaryIntegral B ℱ P S T ψ ω|} ≤
      P {ω | ENNReal.ofReal (δ / 4) ≤ ∫⁻ t,
          ENNReal.ofReal (((φ.sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T)} +
        P {ω | ENNReal.ofReal (δ / 4) ≤ ∫⁻ t,
          ENNReal.ofReal (((ψ.sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T)} +
        ENNReal.ofReal (δ / ε ^ 2) := by
  have hsub : ⇑(elementaryIntegral B ℱ P S T (φ - ψ)) =ᵐ[P]
      ⇑(elementaryIntegral B ℱ P S T φ) - ⇑(elementaryIntegral B ℱ P S T ψ) := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have h1 : P {ω | ε ≤ |elementaryIntegral B ℱ P S T φ ω - elementaryIntegral B ℱ P S T ψ ω|} =
      P {ω | ε ≤ |elementaryIntegral B ℱ P S T (φ - ψ) ω|} := by
    refine measure_congr ?_
    filter_upwards [hsub] with ω hω
    rw [hω, Pi.sub_apply]
  have h2 : ∀ t ω, ((φ - ψ).sum fun g c ↦ c * g.process t ω) =
      (φ.sum fun g c ↦ c * g.process t ω) - ψ.sum fun g c ↦ c * g.process t ω :=
    fun t ω ↦ Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _
  have h3 := measure_abs_elementaryIntegral_ge_le hB hST (φ - ψ) hε hδ
  simp only [h2] at h3
  rw [h1]
  refine h3.trans (add_le_add ((measure_mono ?_).trans (measure_union_le _ _)) le_rfl)
  intro ω hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  obtain ⟨ha, hb⟩ := hcon
  have hle : ∫⁻ t, ENNReal.ofReal (((φ.sum fun g c ↦ c * g.process t ω) -
      ψ.sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T) ≤ ENNReal.ofReal δ := by
    calc _ ≤ 2 * ∫⁻ t, ENNReal.ofReal (((φ.sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T) +
          2 * ∫⁻ t, ENNReal.ofReal (((ψ.sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T) :=
          lintegral_ofReal_sq_sub_le ((measurable_sum_process φ ω).aemeasurable.sub (hf ω))
      _ ≤ 2 * ENNReal.ofReal (δ / 4) + 2 * ENNReal.ofReal (δ / 4) := by
          gcongr
      _ = ENNReal.ofReal δ := by
          conv_rhs => rw [show δ = 2 * (δ / 4) + 2 * (δ / 4) by ring]
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact absurd (hω.trans_le hle) (lt_irrefl _)

/-- **The limit depends only on the process** (Øksendal, Section 3.3, before (3.3.1)): for a real
Brownian motion `B` for `ℱ` and two sequences `φ_n`, `ψ_n` of elementary processes on `[S, T]` with
`∫_S^T (φ_n - f)² dt → 0` and `∫_S^T (ψ_n - f)² dt → 0` in probability, limits in probability `X`
of `∫_S^T φ_n dB` and `Y` of `∫_S^T ψ_n dB` agree almost surely. The process `f` is measurable in
time for each `ω`, as in Øksendal's class `W`: without that the statement is false (see the module
docstring). -/
theorem ae_eq_of_tendstoInMeasure_elementaryIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    {φ ψ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0))
    (hψ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((ψ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0))
    {X Y : Ω → ℝ}
    (hX : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X)
    (hY : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n))) atTop Y) :
    X =ᵐ[P] Y := by
  rw [tendstoInMeasure_iff_dist] at hX hY
  have hmain : ∀ ε : ℝ, 0 < ε → P {ω | ε ≤ |X ω - Y ω|} = 0 := by
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have hbound : ∀ δ : ℝ, 0 < δ →
        P {ω | ε ≤ |X ω - Y ω|} ≤ ENNReal.ofReal (δ / (ε / 3) ^ 2) := by
      intro δ hδ
      have hδ4 : 0 < δ / 4 := by positivity
      have hlim := ((hX _ hε3).add (hY _ hε3)).add (((hφ _ hδ4).add (hψ _ hδ4)).add
        (tendsto_const_nhds (x := ENNReal.ofReal (δ / (ε / 3) ^ 2))))
      simp only [zero_add] at hlim
      refine ge_of_tendsto' hlim fun n ↦ ?_
      have hsub : {ω | ε ≤ |X ω - Y ω|} ⊆
          ({ω | ε / 3 ≤ dist (elementaryIntegral B ℱ P S T (φ n) ω) (X ω)} ∪
            {ω | ε / 3 ≤ dist (elementaryIntegral B ℱ P S T (ψ n) ω) (Y ω)}) ∪
          {ω | ε / 3 ≤
            |elementaryIntegral B ℱ P S T (φ n) ω - elementaryIntegral B ℱ P S T (ψ n) ω|} := by
        intro ω hω
        simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
        by_contra hcon
        simp only [not_or, not_le] at hcon
        obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
        rw [abs_lt] at h1 h2 h3
        have h4 : |X ω - Y ω| < ε := by
          rw [abs_lt]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        linarith
      calc P {ω | ε ≤ |X ω - Y ω|} ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ _ := add_le_add (measure_union_le _ _) le_rfl
        _ ≤ _ := add_le_add le_rfl
          (measure_abs_sub_elementaryIntegral_ge_le hB hST hf (φ n) (ψ n) hε3 hδ.le)
    have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1) / (ε / 3) ^ 2)) atTop
        (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.div_const ((ε / 3) ^ 2))
      rwa [zero_div, ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim0 fun k ↦ hbound _ Nat.one_div_pos_of_nat)
  have hU : P (⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) ≤ |X ω - Y ω|}) = 0 :=
    measure_iUnion_null_iff.2 fun k ↦ hmain _ Nat.one_div_pos_of_nat
  refine ae_iff.2 (measure_mono_null ?_ hU)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hω))
  exact ⟨k, hk.le⟩

end AnalysisBase.Stochastic
