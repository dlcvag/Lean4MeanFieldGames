/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.MartingaleUniformLimitAdapted
import AnalysisBase.Stochastic.ItoIsometry

/-! # An adapted version of the drift integral

For a jointly measurable process `Y` adapted to a filtration `ℱ`, the drift integral
`ω ↦ ∫_0^t h(s, Y_s(ω)) ds` need not be `ℱ_t`-measurable: that needs progressive measurability.
When the filtration does not contain the null sets, it cannot be repaired on a null set either.
This file builds an adapted process that agrees with the drift integral, at every time, for almost
every `ω`, when almost every path of `Y` is continuous.

The idea is to freeze `Y` on the dyadic grid of mesh `2⁻ᵏ`: at time `s ∈ [0, t]` the process is
replaced by its value at the grid time `⌊2ᵏ s⌋ / 2ᵏ ≤ s`, clamped at `t`. Only countably many grid
times, all at most `t`, enter, so `(ω, s) ↦ h(s, Y_{⌊2ᵏ s⌋ / 2ᵏ}(ω))` is measurable for
`ℱ_t ⊗ 𝔅`, and its integral over `[0, t]` is `ℱ_t`-measurable. Along a continuous path the frozen
values converge to `Y_s(ω)`, and the integrands are bounded by `C (1 + sup_{[0, t]} ‖Y(ω)‖)`, so the
frozen integrals converge to the drift integral by dominated convergence. Their pointwise limit
(`limUnder`) is adapted, and it is the drift integral for every `ω` whose path is continuous.

The Picard iterates of Øksendal's Theorem 5.2.1 (existence of solutions of stochastic
differential equations) use this version of the drift, since the filtration there need not
contain the null sets.

## Main results

* `AnalysisBase.Stochastic.exists_measurable_adapted_integral_comp_process`: a jointly measurable
  adapted process equal, at every time and for almost every `ω`, to `∫_0^t h(s, Y_s(ω)) ds`.
* `AnalysisBase.Stochastic.exists_adapted_integral_comp_process`: the same without the joint
  measurability. -/

open MeasureTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The integral over time of `h(s, Z_{φ(s)}(ω))`, for a measurable index `φ` with values in `ℕ`
and measurable `Z_j`, is measurable in `ω`. The σ-algebra on `Ω` is an implicit argument, so this
applies to `ℱ t`. -/
private lemma measurable_integral_comp_index {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {h : ℝ≥0 → E → ℝ} (hh : Measurable (Function.uncurry h))
    (μ : Measure ℝ≥0) [SFinite μ] {Z : ℕ → Ω → E} (hZ : ∀ j, Measurable (Z j))
    {φ : ℝ≥0 → ℕ} (hφ : Measurable φ) :
    Measurable fun ω ↦ ∫ s, h s (Z (φ s) ω) ∂μ := by
  have hZ' : Measurable fun q : ℕ × Ω ↦ Z q.1 q.2 :=
    measurable_from_prod_countable_right fun j ↦ hZ j
  have hF : Measurable fun p : Ω × ℝ≥0 ↦ h p.2 (Z (φ p.2) p.1) :=
    hh.comp (measurable_snd.prodMk (hZ'.comp ((hφ.comp measurable_snd).prodMk measurable_fst)))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- **A jointly measurable adapted version of the drift integral.** Let `h` be jointly
measurable, continuous in the space variable and of linear growth, and let `Y` be jointly
measurable and adapted, with almost every path continuous. Then some jointly measurable process
`A` adapted to `ℱ` is, for almost every `ω` and at every time `t`, the drift integral
`∫_0^t h(s, Y_s(ω)) ds`. The filtration need not contain the null sets. -/
theorem exists_measurable_adapted_integral_comp_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hh : Measurable (Function.uncurry h)) (hhc : ∀ t, Continuous (h t))
    (hC : ∀ t x, |h t x| ≤ C * (1 + ‖x‖))
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    ∃ A : ℝ≥0 → Ω → ℝ, Adapted ℱ A ∧ Measurable (Function.uncurry A) ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = ∫ s, h s (Y s ω) ∂(timeVolume 0 t) := by
  have hφm : ∀ k : ℕ, Measurable fun s : ℝ≥0 ↦ ⌊(s : ℝ) * 2 ^ k⌋₊ := fun k ↦
    (measurable_coe_nnreal_real.mul_const _).nat_floor
  refine ⟨fun t ω ↦ limUnder atTop fun k : ℕ ↦
    ∫ s, h s (Y (min ((⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t) ω) ∂(timeVolume 0 t), ?_, ?_, ?_⟩
  · refine adapted_limUnder fun k t ↦ ?_
    exact measurable_integral_comp_index (m := ℱ t) hh (timeVolume 0 t)
      (Z := fun j ↦ Y (min ((j : ℝ≥0) / 2 ^ k) t))
      (fun j ↦ (hYa _).mono (ℱ.mono (min_le_right _ _)) le_rfl) (hφm k)
  · refine measurable_uncurry_limUnder fun k ↦ ?_
    have hμc : IsFiniteMeasureOnCompacts (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) :=
      IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
        NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hμ : SFinite (Measure.comap ((↑) : ℝ≥0 → ℝ) volume) := inferInstance
    have hF : Measurable fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦ {q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ≤ q.1.1}.indicator
        (fun q ↦ h q.2 (Y (min ((⌊(q.2 : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) q.1.1) q.1.2)) q := by
      refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst.fst)
      exact hh.comp (measurable_snd.prodMk (hYm.comp
        ((((measurable_from_nat (f := fun j : ℕ ↦ (j : ℝ≥0))).comp
          ((hφm k).comp measurable_snd)).div_const _).min measurable_fst.fst |>.prodMk
          measurable_fst.snd)))
    have hint := (hF.stronglyMeasurable.integral_prod_right'
      (ν := Measure.comap ((↑) : ℝ≥0 → ℝ) volume)).measurable
    convert hint using 1
    funext p
    obtain ⟨t, ω⟩ := p
    simp only [Function.uncurry_apply_pair]
    rw [timeVolume, ← integral_indicator measurableSet_Icc]
    congr 1
    funext s
    simp [Set.indicator_apply]
  filter_upwards [hYc] with ω hω t
  have hC0 : 0 ≤ C := by
    have := hC 0 0
    simp only [norm_zero, add_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn
    hω.continuousOn
  have hae : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t := by
    rw [timeVolume]
    exact ae_restrict_mem measurableSet_Icc
  have hgm : ∀ k : ℕ, Measurable fun s : ℝ≥0 ↦ min ((⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t :=
    fun k ↦ (((measurable_from_nat (f := fun j : ℕ ↦ (j : ℝ≥0))).comp (hφm k)).div_const _).min
      measurable_const
  have hlim : Tendsto (fun k : ℕ ↦ ∫ s, h s (Y (min ((⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t) ω)
      ∂(timeVolume 0 t)) atTop (𝓝 (∫ s, h s (Y s ω) ∂(timeVolume 0 t))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * (1 + M))
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ Eventually.of_forall fun s ↦ ?_) ?_
    · exact (hh.comp (measurable_id.prodMk (hYm.comp ((hgm k).prodMk measurable_const))))
        |>.aestronglyMeasurable
    · have hmem : min ((⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t ∈ Set.Icc (0 : ℝ≥0) t :=
        ⟨by simp, min_le_right _ _⟩
      rw [Real.norm_eq_abs]
      exact (hC _ _).trans (mul_le_mul_of_nonneg_left (by linarith [hM _ hmem]) hC0)
    · filter_upwards [hae] with s hs
      have hfl : Tendsto (fun k : ℕ ↦ (⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) atTop (𝓝 s) := by
        refine NNReal.tendsto_coe.1 (((tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).congr fun k ↦ ?_)
        simp
      have hgrid : Tendsto (fun k : ℕ ↦ min ((⌊(s : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t) atTop
          (𝓝 s) := by
        have := hfl.min (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t))
        rwa [min_eq_left hs.2] at this
      exact ((hhc s).tendsto _).comp ((hω.tendsto s).comp hgrid)
  exact hlim.limUnder_eq

/-- **An adapted version of the drift integral.** Let `h` be jointly measurable, continuous in the
space variable and of linear growth, and let `Y` be jointly measurable and adapted, with almost
every path continuous. Then some process `A` adapted to `ℱ` is, for almost every `ω` and at every
time `t`, the drift integral `∫_0^t h(s, Y_s(ω)) ds`. The filtration need not contain the null
sets. -/
theorem exists_adapted_integral_comp_process {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hh : Measurable (Function.uncurry h)) (hhc : ∀ t, Continuous (h t))
    (hC : ∀ t x, |h t x| ≤ C * (1 + ‖x‖))
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    ∃ A : ℝ≥0 → Ω → ℝ, Adapted ℱ A ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = ∫ s, h s (Y s ω) ∂(timeVolume 0 t) := by
  obtain ⟨A, hA, -, hAe⟩ := exists_measurable_adapted_integral_comp_process hh hhc hC hYm hYa hYc
  exact ⟨A, hA, hAe⟩

end AnalysisBase.Stochastic
