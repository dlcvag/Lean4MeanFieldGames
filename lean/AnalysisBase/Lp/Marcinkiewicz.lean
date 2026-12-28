/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak `Lᵖ` Spaces, Layer-Cake Norm Identity, and Marcinkiewicz Interpolation

This file establishes three core results on distribution functions, weak `Lᵖ` spaces, and
diagonal Marcinkiewicz interpolation:

* `AnalysisBase.Lp.lp_subset_weak_lp`: Chebyshev's inequality on the distribution function and the
  embedding of `Lᵖ(μ)` into weak `Lᵖ(μ)` (`L^{p,∞}(μ)`).
* `AnalysisBase.Lp.lp_norm_distribution_function`: the layer-cake representation of `‖f‖_{Lᵖ(μ)}^p`
  as `p ∫₀^∞ t^{p-1} μ{x | t < ‖f x‖} dt`.
* `AnalysisBase.Lp.marcinkiewicz_interpolation`: the diagonal Marcinkiewicz interpolation theorem
  for a sublinear operator of weak types `(p₀, p₀)` and `(p₁, p₁)` on a `σ`-finite (or `SFinite`)
  measure space, for `1 ≤ p₀ < p < p₁ < ∞`.

Ported and adapted from `LpSpaces/LpSpaces/DistributionFunction.lean`, `WeakLp.lean`,
`Marcinkiewicz.lean`, and `MarcinkiewiczMain.lean`.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (1999),
  Chapter 6, §§6.4–6.5 (`FollandRealAnalysis`).

Source: `LpSpaces/LpSpaces/DistributionFunction.lean`, `WeakLp.lean`, `Marcinkiewicz.lean` and
`MarcinkiewiczMain.lean` (Diogo Gomes, Apache 2.0). This file is modified from it (adapted). Source
commit: `LpSpaces` commit `b744f37` (2026-04-28) for all four files. See `NOTICE.md`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Bornology
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ## Distribution function and Chebyshev bound -/

/-- The distribution function `t ↦ μ {x | t < ‖f x‖ₑ}` of `f` with respect to `μ`. -/
private def distribFun {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ContinuousENorm F]
    (μ : Measure α) (f : α → F) (t : ℝ≥0∞) : ℝ≥0∞ :=
  μ {x | t < ‖f x‖ₑ}

/-- Chebyshev–Markov bound for the distribution function: for `0 < p < ∞`,
`t^p * μ {x | t < ‖f x‖ₑ} ≤ ‖f‖_{Lᵖ(μ)}^p`. -/
private theorem rpow_mul_distribFun_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (f : α → F) (t : ℝ≥0∞) :
    t ^ p.toReal * distribFun μ f t ≤ eLpNorm f p μ ^ p.toReal := by
  have hsub : {x | t < ‖f x‖ₑ} ⊆ {x | t ≤ ‖f x‖ₑ} := fun _ (hx : t < _) => le_of_lt hx
  calc t ^ p.toReal * distribFun μ f t
      ≤ t ^ p.toReal * μ {x | t ≤ ‖f x‖ₑ} := by gcongr; exact measure_mono hsub
    _ ≤ eLpNorm f p μ ^ p.toReal := mul_meas_ge_le_pow_eLpNorm' μ hp_ne_zero hp_ne_top t

/-- Weak-`Lᵖ` quasi-norm `⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)`. -/
private def eLpNormWeak {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ContinuousENorm F]
    (p : ℝ≥0∞) (f : α → F) (μ : Measure α) : ℝ≥0∞ :=
  if p = ∞ then eLpNormEssSup f μ
  else ⨆ t : ℝ≥0∞, t * distribFun μ f t ^ (1 / p.toReal)

private theorem eLpNormWeak_of_ne_top {α F : Type*} [MeasurableSpace α] [TopologicalSpace F]
    [ContinuousENorm F] {p : ℝ≥0∞} (hp_top : p ≠ ∞) (f : α → F) (μ : Measure α) :
    eLpNormWeak p f μ = ⨆ t : ℝ≥0∞, t * distribFun μ f t ^ (1 / p.toReal) := by
  unfold eLpNormWeak
  split_ifs with h
  · exact absurd h hp_top
  · rfl

private theorem mul_distribFun_pow_le_eLpNormWeak {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp_top : p ≠ ∞) (f : α → F) (t : ℝ≥0∞) :
    t * distribFun μ f t ^ (1 / p.toReal) ≤ eLpNormWeak p f μ := by
  rw [eLpNormWeak_of_ne_top hp_top]
  exact le_iSup (fun s : ℝ≥0∞ => s * distribFun μ f s ^ (1 / p.toReal)) t

private theorem eLpNormWeak_le_eLpNorm {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (f : α → F) :
    eLpNormWeak p f μ ≤ eLpNorm f p μ := by
  rw [eLpNormWeak_of_ne_top hp_top]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp_nonneg : (0 : ℝ) ≤ 1 / p.toReal := div_nonneg zero_le_one hp_pos.le
  refine iSup_le fun t => ?_
  have hraised := ENNReal.rpow_le_rpow (rpow_mul_distribFun_le (μ := μ) hp₀ hp_top f t) hp_nonneg
  have hRHS : (eLpNorm f p μ ^ p.toReal) ^ (1 / p.toReal) = eLpNorm f p μ := by
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
  have hLHS : (t ^ p.toReal * distribFun μ f t) ^ (1 / p.toReal) =
      t * distribFun μ f t ^ (1 / p.toReal) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg, ← ENNReal.rpow_mul,
      one_div, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  rwa [hLHS, hRHS] at hraised

/-- **Chebyshev's inequality and embedding of `Lᵖ` into weak `Lᵖ`**
(Folland, Proposition 6.24 and p. 199):
For `0 < p < ∞`, every `f ∈ Lᵖ(μ)` satisfies the Chebyshev bound
`t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal` for all `t ≥ 0`, and its weak-`Lᵖ`
quasi-norm `⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)` is bounded by `eLpNorm f p μ` and is
finite. -/
theorem lp_subset_weak_lp {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {f : α → F} (hf : MemLp f p μ) :
    (∀ t : ℝ≥0∞, t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal) ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)) ≤ eLpNorm f p μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)) < ∞ := by
  have h1 : ∀ t : ℝ≥0∞, t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal :=
    fun t => rpow_mul_distribFun_le hp₀ hp_top f t
  have h2 : (⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)) ≤ eLpNorm f p μ := by
    change (⨆ t : ℝ≥0∞, t * distribFun μ f t ^ (1 / p.toReal)) ≤ eLpNorm f p μ
    rw [← eLpNormWeak_of_ne_top hp_top f μ]
    exact eLpNormWeak_le_eLpNorm hp₀ hp_top f
  exact ⟨h1, h2, h2.trans_lt hf.eLpNorm_lt_top⟩

/-! ## Layer-cake representation of the `Lᵖ` norm -/

/-- **Layer-cake representation of the `Lᵖ` norm** (Folland, Proposition 6.24(b), p. 198):
For `0 < p < ∞` and an almost everywhere strongly measurable function `f : α → F` into a normed
group `F`,
`eLpNorm f (ENNReal.ofReal p) μ ^ p = p ∫_{(0, ∞)} μ {x | t < ‖f x‖} t^{p - 1} dt`. -/
theorem lp_norm_distribution_function {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p) {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p - 1)) := by
  have hp_nn : (0 : ℝ) ≤ p := hp.le
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_nn
  set g : α → ℝ := fun x => ‖f x‖ with g_def
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hlayer :=
    MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ hg_nn hf.norm.aemeasurable hp
  have hnorm_rpow : ∀ x, ‖f x‖ₑ ^ p = ENNReal.ofReal (g x ^ p) := fun x => by
    rw [g_def, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nn]
  have heLpNorm_pow :
      eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf, ← ENNReal.rpow_mul,
      hp_toReal, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    exact lintegral_congr hnorm_rpow
  rw [heLpNorm_pow, hlayer]

/-! ## Marcinkiewicz level split and helper lemmas -/

private def HasWeakType {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [ContinuousENorm β]
    (T : (α → ℝ) → (α → β)) (p A : ℝ≥0∞) (μ ν : Measure α) : Prop :=
  ∀ ⦃f : α → ℝ⦄, MemLp f p μ →
    AEStronglyMeasurable (T f) ν ∧ eLpNormWeak p (T f) ν ≤ A * eLpNorm f p μ

private structure SublinearOn {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [ContinuousENorm β] (T : (α → ℝ) → (α → β)) (μ : Measure α) (p₀ p₁ : ℝ≥0∞) : Prop where
  low_high_add_le : ∀ ⦃fL fH : α → ℝ⦄,
    MemLp fL p₁ μ → MemLp fH p₀ μ →
    (fun x => ‖T (fL + fH) x‖ₑ) ≤ᵐ[μ] fun x => ‖T fL x‖ₑ + ‖T fH x‖ₑ

private def marcinkiewiczSplitLow {α : Type*} (γ : ℝ) (f : α → ℝ) : α → ℝ :=
  fun x => if ‖f x‖ ≤ γ then f x else 0

private def marcinkiewiczSplitHigh {α : Type*} (γ : ℝ) (f : α → ℝ) : α → ℝ :=
  fun x => if ‖f x‖ ≤ γ then 0 else f x

private theorem marcinkiewiczSplit_add {α : Type*} (γ : ℝ) (f : α → ℝ) (x : α) :
    marcinkiewiczSplitLow γ f x + marcinkiewiczSplitHigh γ f x = f x := by
  unfold marcinkiewiczSplitLow marcinkiewiczSplitHigh; split_ifs <;> simp

private theorem marcinkiewiczSplitHigh_of_lt {α : Type*} {γ : ℝ} {f : α → ℝ} {x : α}
    (h : γ < ‖f x‖) : marcinkiewiczSplitHigh γ f x = f x := by
  unfold marcinkiewiczSplitHigh
  split_ifs with hle
  · exact absurd h (not_lt.mpr hle)
  · rfl

private theorem marcinkiewiczSplitHigh_of_le {α : Type*} {γ : ℝ} {f : α → ℝ} {x : α}
    (h : ‖f x‖ ≤ γ) : marcinkiewiczSplitHigh γ f x = 0 := by
  unfold marcinkiewiczSplitHigh; split_ifs; rfl

private theorem marcinkiewiczSplitLow_of_le {α : Type*} {γ : ℝ} {f : α → ℝ} {x : α}
    (h : ‖f x‖ ≤ γ) : marcinkiewiczSplitLow γ f x = f x := by
  unfold marcinkiewiczSplitLow; split_ifs; rfl

private theorem marcinkiewiczSplitLow_of_lt {α : Type*} {γ : ℝ} {f : α → ℝ} {x : α}
    (h : γ < ‖f x‖) : marcinkiewiczSplitLow γ f x = 0 := by
  unfold marcinkiewiczSplitLow
  split_ifs with hle
  · exact absurd h (not_lt.mpr hle)
  · rfl

private theorem marcinkiewiczSplitLow_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (γ : ℝ) :
    AEStronglyMeasurable (marcinkiewiczSplitLow γ f) μ := by
  have hs_indicator : marcinkiewiczSplitLow γ f = {x | ‖f x‖ ≤ γ}.indicator f := by
    funext x; unfold marcinkiewiczSplitLow Set.indicator; simp
  rw [hs_indicator]
  exact hf.indicator₀ (hf.norm.nullMeasurableSet_le aestronglyMeasurable_const)

private theorem marcinkiewiczSplitHigh_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (γ : ℝ) :
    AEStronglyMeasurable (marcinkiewiczSplitHigh γ f) μ := by
  have hsub : (fun x => f x - marcinkiewiczSplitLow γ f x) = marcinkiewiczSplitHigh γ f := by
    funext x; linarith [marcinkiewiczSplit_add γ f x]
  rw [← hsub]
  exact hf.sub (marcinkiewiczSplitLow_aestronglyMeasurable hf γ)

private lemma enorm_marcinkiewiczSplitHigh_rpow_le_of_lt_of_mem {α : Type*}
    {p₀ p γ : ℝ} (hp₀ : 0 < p₀) (hpp₀ : p₀ < p) (hγ : 0 < γ) (f : α → ℝ) (x : α) :
    ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀ ≤ ENNReal.ofReal (γ ^ (p₀ - p)) * ‖f x‖ₑ ^ p := by
  by_cases hx : ‖f x‖ ≤ γ
  · rw [marcinkiewiczSplitHigh_of_le hx]; simp [ENNReal.zero_rpow_of_pos hp₀]
  · have hx' : γ < ‖f x‖ := not_le.mp hx
    rw [marcinkiewiczSplitHigh_of_lt hx']
    have hfx_pos : 0 < ‖f x‖ := lt_trans hγ hx'
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hfx_pos,
      ENNReal.ofReal_rpow_of_pos hfx_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpp₀_pos : 0 < p - p₀ := sub_pos.mpr hpp₀
    have hgamma_rpow_lt : γ ^ (p - p₀) ≤ ‖f x‖ ^ (p - p₀) :=
      Real.rpow_le_rpow hγ.le hx'.le hpp₀_pos.le
    have hγ_rpow_pos : 0 < γ ^ (p - p₀) := Real.rpow_pos_of_pos hγ _
    have hγ_neg_eq : γ ^ (p₀ - p) = (γ ^ (p - p₀))⁻¹ := by
      rw [← Real.rpow_neg hγ.le, neg_sub]
    have hfx_rpow_split : ‖f x‖ ^ p = ‖f x‖ ^ p₀ * ‖f x‖ ^ (p - p₀) := by
      rw [← Real.rpow_add hfx_pos]; congr 1; ring
    rw [hγ_neg_eq, hfx_rpow_split, inv_mul_eq_div, le_div_iff₀ hγ_rpow_pos]
    exact mul_le_mul_of_nonneg_left hgamma_rpow_lt (Real.rpow_nonneg hfx_pos.le _)

private lemma enorm_marcinkiewiczSplitLow_rpow_le {α : Type*}
    {p p₁ γ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁) (hγ : 0 < γ) (f : α → ℝ) (x : α) :
    ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁ ≤ ENNReal.ofReal (γ ^ (p₁ - p)) * ‖f x‖ₑ ^ p := by
  by_cases hx : ‖f x‖ ≤ γ
  · rw [marcinkiewiczSplitLow_of_le hx]
    by_cases hfx_zero : ‖f x‖ = 0
    · have : ‖f x‖ₑ = 0 := by rw [← ofReal_norm, hfx_zero]; simp
      rw [this]
      simp [ENNReal.zero_rpow_of_pos (lt_trans hp hpp₁), ENNReal.zero_rpow_of_pos hp]
    · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx_zero)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hfx_pos,
        ENNReal.ofReal_rpow_of_pos hfx_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfx_rpow_split : ‖f x‖ ^ p₁ = ‖f x‖ ^ p * ‖f x‖ ^ (p₁ - p) := by
        rw [← Real.rpow_add hfx_pos]; congr 1; ring
      rw [hfx_rpow_split, mul_comm (γ ^ (p₁ - p)) _]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hfx_pos.le hx (sub_pos.mpr hpp₁).le) (Real.rpow_nonneg hfx_pos.le _)
  · rw [marcinkiewiczSplitLow_of_lt (not_le.mp hx)]
    simp [ENNReal.zero_rpow_of_pos (lt_trans hp hpp₁)]

private theorem eLpNorm_marcinkiewiczSplitHigh_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p₀ p γ : ℝ} (hp₀ : 0 < p₀) (hpp₀ : p₀ < p) (hγ : 0 < γ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (marcinkiewiczSplitHigh γ f) (ENNReal.ofReal p₀) μ ∧
      eLpNorm (marcinkiewiczSplitHigh γ f) (ENNReal.ofReal p₀) μ ^ p₀ ≤
        ENNReal.ofReal (γ ^ (p₀ - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp : 0 < p := lt_trans hp₀ hpp₀
  have hp₀_ne_zero : ENNReal.ofReal p₀ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, hp₀]
  have hp₀_ne_top : ENNReal.ofReal p₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, hp]
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp₀_toReal : (ENNReal.ofReal p₀).toReal = p₀ := ENNReal.toReal_ofReal hp₀.le
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have h_meas_high := marcinkiewiczSplitHigh_aestronglyMeasurable hf.aestronglyMeasurable γ
  have h_int :
      ∫⁻ x, ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀ ∂μ ≤
        ENNReal.ofReal (γ ^ (p₀ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    calc ∫⁻ x, ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (γ ^ (p₀ - p)) * ‖f x‖ₑ ^ p ∂μ :=
          lintegral_mono (enorm_marcinkiewiczSplitHigh_rpow_le_of_lt_of_mem hp₀ hpp₀ hγ f)
      _ = ENNReal.ofReal (γ ^ (p₀ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h_eLpNorm_f_p : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
      ← ENNReal.rpow_mul, hp_toReal, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have h_eLpNorm_high_p₀ :
      ∫⁻ x, ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀ ∂μ =
        eLpNorm (marcinkiewiczSplitHigh γ f) (ENNReal.ofReal p₀) μ ^ p₀ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀_ne_zero hp₀_ne_top h_meas_high,
      ← ENNReal.rpow_mul, hp₀_toReal, one_div, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one]
  rw [h_eLpNorm_high_p₀, h_eLpNorm_f_p] at h_int
  refine ⟨?_, h_int⟩
  have h_rhs_lt_top :
      ENNReal.ofReal (γ ^ (p₀ - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_lt_top.ne)
  have h_high_rpow_lt_top := lt_of_le_of_lt h_int h_rhs_lt_top
  rcases eq_or_lt_of_le (le_top (a := eLpNorm (marcinkiewiczSplitHigh γ f)
      (ENNReal.ofReal p₀) μ)) with h_eq_top | h_lt
  · rw [h_eq_top, ENNReal.top_rpow_of_pos hp₀] at h_high_rpow_lt_top
    exact absurd h_high_rpow_lt_top (lt_irrefl _)
  · exact h_lt

private theorem eLpNorm_marcinkiewiczSplitLow_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p p₁ γ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁) (hγ : 0 < γ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (marcinkiewiczSplitLow γ f) (ENNReal.ofReal p₁) μ ∧
      eLpNorm (marcinkiewiczSplitLow γ f) (ENNReal.ofReal p₁) μ ^ p₁ ≤
        ENNReal.ofReal (γ ^ (p₁ - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp₁ : 0 < p₁ := lt_trans hp hpp₁
  have hp₁_ne_zero : ENNReal.ofReal p₁ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, hp₁]
  have hp₁_ne_top : ENNReal.ofReal p₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, hp]
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp₁_toReal : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁.le
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have h_meas_low := marcinkiewiczSplitLow_aestronglyMeasurable hf.aestronglyMeasurable γ
  have h_int :
      ∫⁻ x, ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁ ∂μ ≤
        ENNReal.ofReal (γ ^ (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    calc ∫⁻ x, ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (γ ^ (p₁ - p)) * ‖f x‖ₑ ^ p ∂μ :=
          lintegral_mono (enorm_marcinkiewiczSplitLow_rpow_le hp hpp₁ hγ f)
      _ = ENNReal.ofReal (γ ^ (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h_eLpNorm_f_p : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
      ← ENNReal.rpow_mul, hp_toReal, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have h_eLpNorm_low_p₁ :
      ∫⁻ x, ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁ ∂μ =
        eLpNorm (marcinkiewiczSplitLow γ f) (ENNReal.ofReal p₁) μ ^ p₁ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁_ne_zero hp₁_ne_top h_meas_low,
      ← ENNReal.rpow_mul, hp₁_toReal, one_div, inv_mul_cancel₀ hp₁.ne', ENNReal.rpow_one]
  rw [h_eLpNorm_low_p₁, h_eLpNorm_f_p] at h_int
  refine ⟨?_, h_int⟩
  have h_rhs_lt_top :
      ENNReal.ofReal (γ ^ (p₁ - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_lt_top.ne)
  have h_low_rpow_lt_top := lt_of_le_of_lt h_int h_rhs_lt_top
  rcases eq_or_lt_of_le (le_top (a := eLpNorm (marcinkiewiczSplitLow γ f)
      (ENNReal.ofReal p₁) μ)) with h_eq_top | h_lt
  · rw [h_eq_top, ENNReal.top_rpow_of_pos hp₁] at h_low_rpow_lt_top
    exact absurd h_low_rpow_lt_top (lt_irrefl _)
  · exact h_lt

/-! ## High-part and low-part layer-cake identities -/

private theorem lintegral_enorm_rpow_eq_layerCake_high {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p₀ p : ℝ} (hp₀ : 0 < p₀) (hpp₀ : p₀ < p)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal (p - p₀) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ) *
            ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
  have hp : 0 < p := lt_trans hp₀ hpp₀
  have hq_pos : 0 < p - p₀ := sub_pos.mpr hpp₀
  set g : α → ℝ := fun x => ‖f x‖ with g_def
  set F : α → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p₀ with F_def
  have hF_meas : AEMeasurable F μ := hf.enorm.pow_const _
  have hF_ae_lt_top : ∀ᵐ x ∂μ, F x < ∞ := by
    filter_upwards with x
    change ‖f x‖ₑ ^ p₀ < ∞
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
    exact ENNReal.ofReal_lt_top
  set ν : Measure α := μ.withDensity F with ν_def
  have hg_mble_ν : AEMeasurable g ν :=
    hf.norm.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hg_nn_ν : 0 ≤ᵐ[ν] g := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hlayer := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ := ν)
    hg_nn_ν hg_mble_ν hq_pos
  have hLHS_rewrite :
      ∫⁻ x, ENNReal.ofReal (g x ^ (p - p₀)) ∂ν = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [ν_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hF_meas hF_ae_lt_top]
    refine lintegral_congr_ae ?_
    filter_upwards with x
    simp only [Pi.mul_apply, F_def, g_def]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add_of_nonneg (norm_nonneg _) hp₀.le hq_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    congr 1; ring_nf
  have hRHS_inner : ∀ t : ℝ, 0 ≤ t →
      ν {a | t < g a} = ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ := by
    intro t ht
    have hset_eq : {a | t < g a} = {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
      ext x; simp only [g_def, Set.mem_ofPred_eq]
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
    rw [hset_eq]
    have hset_nullmble : NullMeasurableSet {x | ENNReal.ofReal t < ‖f x‖ₑ} μ := by
      have hpre : {x | ENNReal.ofReal t < ‖f x‖ₑ} =
          (fun x => ‖f x‖ₑ) ⁻¹' Set.Ioi (ENNReal.ofReal t) := by ext x; simp
      rw [hpre]
      exact hf.enorm.nullMeasurable measurableSet_Ioi
    rw [ν_def, withDensity_apply₀ _ hset_nullmble]
  calc ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
      = ∫⁻ x, ENNReal.ofReal (g x ^ (p - p₀)) ∂ν := hLHS_rewrite.symm
    _ = ENNReal.ofReal (p - p₀) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ν {a | t < g a} * ENNReal.ofReal (t ^ (p - p₀ - 1)) := hlayer
    _ = ENNReal.ofReal (p - p₀) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ) *
              ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hRHS_inner t (le_of_lt ht)]

private lemma lintegral_Ioi_indicator_rpow_eq_rpow
    {p p₁ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (p₁ - p) *
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ p₁) *
          ({t : ℝ | u < t}.indicator (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1))) t) =
      ENNReal.ofReal (u ^ p) := by
  have hp₁ : 0 < p₁ := lt_trans hp hpp₁
  have hpp₁_pos : 0 < p₁ - p := sub_pos.mpr hpp₁
  have ha_lt : p - p₁ - 1 < -1 := by linarith
  rcases eq_or_lt_of_le hu with hu_eq | hu_pos
  · rw [← hu_eq]; simp [Real.zero_rpow hp₁.ne', Real.zero_rpow hp.ne']
  · have hu_p₁_nn : 0 ≤ u ^ p₁ := Real.rpow_nonneg hu_pos.le _
    have hreal : ∫ t : ℝ in Set.Ioi u, t ^ (p - p₁ - 1) =
        -u ^ (p - p₁ - 1 + 1) / (p - p₁ - 1 + 1) :=
      integral_Ioi_rpow_of_lt ha_lt hu_pos
    have h_exp : p - p₁ - 1 + 1 = p - p₁ := by ring
    rw [h_exp] at hreal
    have h_real_value : ∫ t : ℝ in Set.Ioi u, t ^ (p - p₁ - 1) = u ^ (p - p₁) / (p₁ - p) := by
      rw [hreal, neg_div, ← div_neg, neg_sub]
    have h_int_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi u)), 0 ≤ t ^ (p - p₁ - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
      filter_upwards with t ht using Real.rpow_nonneg (lt_trans hu_pos ht).le _
    have h_integ : IntegrableOn (fun t : ℝ => t ^ (p - p₁ - 1)) (Set.Ioi u) :=
      integrableOn_Ioi_rpow_of_lt ha_lt hu_pos
    have h_lint : ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (p - p₁ - 1)) =
        ENNReal.ofReal (u ^ (p - p₁) / (p₁ - p)) := by
      rw [← h_real_value]
      exact (ofReal_integral_eq_lintegral_ofReal h_integ h_int_nn).symm
    have h_set : {t : ℝ | u < t} ∩ Set.Ioi 0 = Set.Ioi u := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, lt_trans hu_pos h⟩⟩
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_ind :
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ({t : ℝ | u < t}.indicator (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1))) t) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (p - p₁ - 1)) := by
      rw [lintegral_indicator (measurableSet_lt measurable_const measurable_id'),
        Measure.restrict_restrict (measurableSet_lt measurable_const measurable_id'), h_set]
    rw [h_ind, h_lint, ← ENNReal.ofReal_mul hu_p₁_nn]
    have h_combine : u ^ p₁ * (u ^ (p - p₁) / (p₁ - p)) = u ^ p / (p₁ - p) := by
      rw [mul_div_assoc']; congr 1; rw [← Real.rpow_add hu_pos]; congr 1; ring
    rw [h_combine, ← ENNReal.ofReal_mul hpp₁_pos.le]
    congr 1; field_simp

private lemma lintegral_Ici_indicator_rpow_eq_rpow
    {p p₁ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (p₁ - p) *
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ p₁) *
          ({t : ℝ | u ≤ t}.indicator (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1))) t) =
      ENNReal.ofReal (u ^ p) := by
  have h_ae :
      (fun t : ℝ => ENNReal.ofReal (u ^ p₁) *
          ({t : ℝ | u ≤ t}.indicator (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1))) t)) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => ENNReal.ofReal (u ^ p₁) *
          ({t : ℝ | u < t}.indicator (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1))) t)) := by
    have h_singleton_null : volume ({u} : Set ℝ) = 0 := Real.volume_singleton
    have h_restrict_singleton : volume.restrict (Set.Ioi (0 : ℝ)) ({u} : Set ℝ) = 0 :=
      le_antisymm (h_singleton_null ▸ Measure.restrict_le_self _) bot_le
    refine MeasureTheory.ae_iff.mpr (measure_mono_null (t := ({u} : Set ℝ)) ?_ h_restrict_singleton)
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra h_ne
    apply ht
    by_cases h_lt : u < t
    · have h₁ : t ∈ {s : ℝ | u ≤ s} := h_lt.le
      have h₂ : t ∈ {s : ℝ | u < s} := h_lt
      rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
    · have h_not_le : ¬ u ≤ t := fun hh => h_ne (le_antisymm (not_lt.mp h_lt) hh)
      have h₁ : t ∉ {s : ℝ | u ≤ s} := h_not_le
      have h₂ : t ∉ {s : ℝ | u < s} := fun hh => h_not_le hh.le
      rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂]
  rw [lintegral_congr_ae h_ae]
  exact lintegral_Ioi_indicator_rpow_eq_rpow hp hpp₁ hu

private theorem lintegral_enorm_rpow_eq_layerCake_low_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {p p₁ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal (p₁ - p) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - p₁ - 1)) *
            (∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ p₁ ∂μ) := by
  have hp₁ : 0 < p₁ := lt_trans hp hpp₁
  have hf_norm_meas : AEMeasurable (fun x => ‖f x‖) μ := hf.norm.aemeasurable
  let G : ℝ → α → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (‖f x‖ ^ p₁) *
      ({s : ℝ | ‖f x‖ ≤ s}.indicator (fun s => ENNReal.ofReal (s ^ (p - p₁ - 1))) t)
  have h_ptwise : ∀ x, ENNReal.ofReal (p₁ - p) * (∫⁻ t in Set.Ioi (0 : ℝ), G t x) = ‖f x‖ₑ ^ p := by
    intro x
    have h := lintegral_Ici_indicator_rpow_eq_rpow hp hpp₁ (norm_nonneg (f x))
    change ENNReal.ofReal (p₁ - p) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (‖f x‖ ^ p₁) *
            ({s : ℝ | ‖f x‖ ≤ s}.indicator (fun s => ENNReal.ofReal (s ^ (p - p₁ - 1))) t) =
      ‖f x‖ₑ ^ p
    rw [h, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hLHS :
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
        ∫⁻ x, ENNReal.ofReal (p₁ - p) * (∫⁻ t in Set.Ioi (0 : ℝ), G t x) ∂μ :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun x => (h_ptwise x).symm)
  rw [hLHS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set a : ℝ := p - p₁ - 1 with a_def
  have hf_norm_prod_meas :
      AEMeasurable (fun q : α × ℝ => ‖f q.1‖) (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hf_norm_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hA : AEMeasurable (fun q : α × ℝ => ENNReal.ofReal (‖f q.1‖ ^ p₁))
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_norm_prod_meas.pow_const p₁)
  have hB_continuousOn :
      ContinuousOn (fun t : ℝ => ENNReal.ofReal (t ^ a)) (Set.Ioi (0 : ℝ)) := fun t ht =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t a (Or.inl (mem_Ioi.mp ht).ne'))).continuousWithinAt
  have hB_meas : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ a))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hB_continuousOn.aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have hB : AEMeasurable (fun q : α × ℝ => ENNReal.ofReal (q.2 ^ a))
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hB_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hSet_null : NullMeasurableSet ({q : α × ℝ | ‖f q.1‖ ≤ q.2})
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hpre : ({q : α × ℝ | ‖f q.1‖ ≤ q.2}) =
        (fun q : α × ℝ => (‖f q.1‖, q.2)) ⁻¹' {r : ℝ × ℝ | r.1 ≤ r.2} := by ext ⟨x, t⟩; simp
    rw [hpre]
    exact (hf_norm_prod_meas.prodMk measurable_snd.aemeasurable).nullMeasurable
      (measurableSet_le measurable_fst measurable_snd)
  have hG_uncurry_meas :
      AEMeasurable (Function.uncurry fun (x : α) (t : ℝ) => G t x)
        (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine (hA.mul (hB.indicator₀ hSet_null)).congr (Filter.Eventually.of_forall ?_)
    rintro ⟨x, t⟩
    change ENNReal.ofReal (‖f x‖ ^ p₁) *
          ({q' : α × ℝ | ‖f q'.1‖ ≤ q'.2}.indicator (fun q' => ENNReal.ofReal (q'.2 ^ a)) (x, t)) =
        ENNReal.ofReal (‖f x‖ ^ p₁) *
          ({s : ℝ | ‖f x‖ ≤ s}.indicator (fun s => ENNReal.ofReal (s ^ (p - p₁ - 1))) t)
    by_cases hxt : ‖f x‖ ≤ t
    · have hxt₁ : ((x, t) : α × ℝ) ∈ {q' : α × ℝ | ‖f q'.1‖ ≤ q'.2} := hxt
      have hxt₂ : t ∈ {s : ℝ | ‖f x‖ ≤ s} := hxt
      rw [Set.indicator_of_mem hxt₁, Set.indicator_of_mem hxt₂, a_def]
    · have hxt₁ : ((x, t) : α × ℝ) ∉ {q' : α × ℝ | ‖f q'.1‖ ≤ q'.2} := hxt
      have hxt₂ : t ∉ {s : ℝ | ‖f x‖ ≤ s} := hxt
      rw [Set.indicator_of_notMem hxt₁, Set.indicator_of_notMem hxt₂]
  rw [lintegral_lintegral_swap hG_uncurry_meas]; congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := ht
  have h_set_eq : {x | ‖f x‖ ≤ t} = {x | ‖f x‖ₑ ≤ ENNReal.ofReal t} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff ht_pos.le).symm
  have hG_eq : ∀ x : α,
      G t x = ({x | ‖f x‖ ≤ t}.indicator (fun x => ‖f x‖ₑ ^ p₁) x) *
        ENNReal.ofReal (t ^ (p - p₁ - 1)) := fun x => by
    change ENNReal.ofReal (‖f x‖ ^ p₁) *
          ({s : ℝ | ‖f x‖ ≤ s}.indicator (fun s => ENNReal.ofReal (s ^ (p - p₁ - 1))) t) =
        ({x | ‖f x‖ ≤ t}.indicator (fun x => ‖f x‖ₑ ^ p₁) x) * ENNReal.ofReal (t ^ (p - p₁ - 1))
    by_cases hxt : ‖f x‖ ≤ t
    · have h₁ : t ∈ {s : ℝ | ‖f x‖ ≤ s} := hxt
      have h₂ : x ∈ {x | ‖f x‖ ≤ t} := hxt
      rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₁.le]
    · have h₁ : t ∉ {s : ℝ | ‖f x‖ ≤ s} := hxt
      have h₂ : x ∉ {x | ‖f x‖ ≤ t} := hxt
      rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂]; simp
  rw [lintegral_congr hG_eq, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have h_set_null : NullMeasurableSet {x | ‖f x‖ ≤ t} μ := by
    have hpre : {x | ‖f x‖ ≤ t} = (fun x => ‖f x‖) ⁻¹' Set.Iic t := by ext x; simp
    rw [hpre]; exact hf_norm_meas.nullMeasurable measurableSet_Iic
  rw [mul_comm]; congr 1; rw [lintegral_indicator₀ h_set_null, h_set_eq]

/-! ## Diagonal Marcinkiewicz interpolation assembly -/

private lemma lintegral_enorm_rpow_eq_layerCake_two {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup β] {p : ℝ} (hp : 0 < p)
    {f : α → β} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal (2 * t) < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))) := by
  set g : α → ℝ := fun x => ‖f x‖ / 2 with g_def
  have hg_nn : 0 ≤ᵐ[μ] g :=
    Filter.Eventually.of_forall fun x => div_nonneg (norm_nonneg (f x)) zero_le_two
  have hg_meas : AEMeasurable g μ := hf.norm.aemeasurable.div aemeasurable_const
  have hLC := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ) hg_nn hg_meas hp
  have h_two_p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h_two_p_ofReal_pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ p) :=
    ENNReal.ofReal_pos.mpr h_two_p_pos
  have h_two_p_ne_top : ENNReal.ofReal ((2 : ℝ) ^ p) ≠ ∞ := ENNReal.ofReal_ne_top
  have h_two_p_inv_ne_top : (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ ≠ ∞ := by
    rw [Ne, ENNReal.inv_eq_top]; exact h_two_p_ofReal_pos.ne'
  have h_LHS_eq :
      ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ =
        (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ h_two_p_inv_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards with x
    change ENNReal.ofReal ((‖f x‖ / 2) ^ p) = (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ * ‖f x‖ₑ ^ p
    have h_fx_nn : 0 ≤ ‖f x‖ := norm_nonneg _
    rw [Real.div_rpow h_fx_nn (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_div_of_pos h_two_p_pos,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg h_fx_nn hp.le, ENNReal.div_eq_inv_mul]
  rw [h_LHS_eq] at hLC
  have h_RHS_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < g a} * ENNReal.ofReal (t ^ (p - 1))) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {a | ENNReal.ofReal (2 * t) < ‖f a‖ₑ} * ENNReal.ofReal (t ^ (p - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_nn : (0 : ℝ) ≤ 2 * t := by linarith [mem_Ioi.mp ht]
    congr 2; ext a; simp only [g_def, Set.mem_ofPred_eq]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm t 2, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn]
  rw [h_RHS_eq] at hLC
  have hkey := congr_arg (ENNReal.ofReal ((2 : ℝ) ^ p) * ·) hLC
  rw [← mul_assoc, ENNReal.mul_inv_cancel h_two_p_ofReal_pos.ne' h_two_p_ne_top, one_mul] at hkey
  exact hkey

private lemma marcinkiewicz_distribFun_sublinear_le {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace β] [ContinuousENorm β] {p₀ p₁ : ℝ≥0∞}
    {T : (α → ℝ) → (α → β)} (hT : SublinearOn T μ p₀ p₁) {f : α → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hfL_mem : MemLp (marcinkiewiczSplitLow γ f) p₁ μ)
    (hfH_mem : MemLp (marcinkiewiczSplitHigh γ f) p₀ μ) :
    μ {x | ENNReal.ofReal (2 * γ) < ‖T f x‖ₑ} ≤
      μ {x | ENNReal.ofReal γ < ‖T (marcinkiewiczSplitLow γ f) x‖ₑ} +
        μ {x | ENNReal.ofReal γ < ‖T (marcinkiewiczSplitHigh γ f) x‖ₑ} := by
  set fL := marcinkiewiczSplitLow γ f
  set fH := marcinkiewiczSplitHigh γ f
  have hfL_add_fH : (fun x => fL x + fH x) = f := funext fun x => marcinkiewiczSplit_add γ f x
  have h_subadd := hT.low_high_add_le hfL_mem hfH_mem
  rw [show fL + fH = (fun x => fL x + fH x) from rfl, hfL_add_fH] at h_subadd
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [h_subadd] with x hx hxlt
  by_contra hnot
  have hL : ‖T fL x‖ₑ ≤ ENNReal.ofReal γ := by
    by_contra h; exact hnot (Or.inl (not_le.mp h))
  have hH : ‖T fH x‖ₑ ≤ ENNReal.ofReal γ := by
    by_contra h; exact hnot (Or.inr (not_le.mp h))
  have hsum : ‖T fL x‖ₑ + ‖T fH x‖ₑ ≤ ENNReal.ofReal (2 * γ) := by
    calc ‖T fL x‖ₑ + ‖T fH x‖ₑ
        ≤ ENNReal.ofReal γ + ENNReal.ofReal γ := add_le_add hL hH
      _ = ENNReal.ofReal (2 * γ) := by
          rw [show 2 * γ = γ + γ by ring, ENNReal.ofReal_add hγ.le hγ.le]
  exact absurd hxlt (not_lt.mpr (le_trans hx hsum))

private lemma lintegral_marcinkiewiczSplitLow_pow_eq_setLIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p₁ : ℝ} (hp₁ : 0 < p₁) {γ : ℝ}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁ ∂μ =
      ∫⁻ x in {x | ‖f x‖ ≤ γ}, ‖f x‖ₑ ^ p₁ ∂μ := by
  have h_pt : (fun x => ‖marcinkiewiczSplitLow γ f x‖ₑ ^ p₁) =
      {x | ‖f x‖ ≤ γ}.indicator (fun x => ‖f x‖ₑ ^ p₁) := by
    funext x
    by_cases h : ‖f x‖ ≤ γ
    · have hmem : x ∈ {x | ‖f x‖ ≤ γ} := h
      rw [marcinkiewiczSplitLow_of_le h, Set.indicator_of_mem hmem]
    · have hnot : x ∉ {x | ‖f x‖ ≤ γ} := h
      rw [marcinkiewiczSplitLow_of_lt (not_le.mp h), Set.indicator_of_notMem hnot,
        enorm_zero, ENNReal.zero_rpow_of_pos hp₁]
  have hs : NullMeasurableSet {x | ‖f x‖ ≤ γ} μ := by
    have hpre : {x | ‖f x‖ ≤ γ} = (fun x => ‖f x‖) ⁻¹' Set.Iic γ := by ext x; simp
    rw [hpre]; exact hf.norm.aemeasurable.nullMeasurable measurableSet_Iic
  rw [h_pt, lintegral_indicator₀ hs]

private lemma lintegral_marcinkiewiczSplitHigh_pow_eq_setLIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p₀ : ℝ} (hp₀ : 0 < p₀) {γ : ℝ}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀ ∂μ =
      ∫⁻ x in {x | γ < ‖f x‖}, ‖f x‖ₑ ^ p₀ ∂μ := by
  have h_pt : (fun x => ‖marcinkiewiczSplitHigh γ f x‖ₑ ^ p₀) =
      {x | γ < ‖f x‖}.indicator (fun x => ‖f x‖ₑ ^ p₀) := by
    funext x
    by_cases h : ‖f x‖ ≤ γ
    · have hnot : x ∉ {x | γ < ‖f x‖} := not_lt.mpr h
      rw [marcinkiewiczSplitHigh_of_le h, Set.indicator_of_notMem hnot,
        enorm_zero, ENNReal.zero_rpow_of_pos hp₀]
    · have hmem : x ∈ {x | γ < ‖f x‖} := not_le.mp h
      rw [marcinkiewiczSplitHigh_of_lt hmem, Set.indicator_of_mem hmem]
  have hs : NullMeasurableSet {x | γ < ‖f x‖} μ := by
    have hpre : {x | γ < ‖f x‖} = (fun x => ‖f x‖) ⁻¹' Set.Ioi γ := by ext x; simp
    rw [hpre]; exact hf.norm.aemeasurable.nullMeasurable measurableSet_Ioi
  rw [h_pt, lintegral_indicator₀ hs]

private lemma mul_distribFun_pow_le_of_hasWeakType {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace β] [ContinuousENorm β]
    {T : (α → ℝ) → (α → β)} {p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    (hT : HasWeakType T (ENNReal.ofReal p) (ENNReal.ofReal A) μ μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (t : ℝ≥0∞) :
    t ^ p * distribFun μ (T f) t ≤
      ENNReal.ofReal (A ^ p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  obtain ⟨_hTf_meas, hWeak⟩ := hT hf
  have hp_ne_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_nn : (0 : ℝ) ≤ p := hp.le
  have h_sup := mul_distribFun_pow_le_eLpNormWeak hp_ne_top (T f) t (μ := μ)
  rw [hp_toReal] at h_sup
  have h_raised := ENNReal.rpow_le_rpow (le_trans h_sup hWeak) hp_nn
  have hLHS : (t * distribFun μ (T f) t ^ ((1 : ℝ) / p)) ^ p = t ^ p * distribFun μ (T f) t := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nn, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hRHS : (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ) ^ p =
      ENNReal.ofReal (A ^ p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nn, ENNReal.ofReal_rpow_of_nonneg hA hp_nn]
  rwa [hLHS, hRHS] at h_raised

private lemma marcinkiewicz_diagonal_finite_aux {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] [NormedAddCommGroup β]
    {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (hpp₀ : p₀ < p) (hpp₁ : p < p₁)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {T : (α → ℝ) → (α → β)}
    (hT : SublinearOn T μ (ENNReal.ofReal p₀) (ENNReal.ofReal p₁))
    (hT₀ : HasWeakType T (ENNReal.ofReal p₀) (ENNReal.ofReal A₀) μ μ)
    (hT₁ : HasWeakType T (ENNReal.ofReal p₁) (ENNReal.ofReal A₁) μ μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hTf_meas : AEStronglyMeasurable (T f) μ) :
    ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := lt_trans hp₀ hpp₀
  have hp₁ : 0 < p₁ := lt_trans hp hpp₁
  have hpp₀_pos : 0 < p - p₀ := sub_pos.mpr hpp₀
  have hpp₁_pos : 0 < p₁ - p := sub_pos.mpr hpp₁
  set HighRHS : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (A₀ ^ p₀) *
      (∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ) *
        ENNReal.ofReal (t ^ (p - p₀ - 1)) with HighRHS_def
  set LowRHS : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (A₁ ^ p₁) *
      (∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ p₁ ∂μ) *
        ENNReal.ofReal (t ^ (p - p₁ - 1)) with LowRHS_def
  have h_master_ptwise : ∀ t : ℝ, 0 < t →
      μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1)) ≤
        HighRHS t + LowRHS t := by
    intro t ht
    have hfH_mem : MemLp (marcinkiewiczSplitHigh t f) (ENNReal.ofReal p₀) μ :=
      (eLpNorm_marcinkiewiczSplitHigh_rpow_le hp₀ hpp₀ ht hf).1
    have hfL_mem : MemLp (marcinkiewiczSplitLow t f) (ENNReal.ofReal p₁) μ :=
      (eLpNorm_marcinkiewiczSplitLow_rpow_le hp hpp₁ ht hf).1
    have h_subadd : μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} ≤
        distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t) +
          distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t) :=
      marcinkiewicz_distribFun_sublinear_le hT ht hfL_mem hfH_mem
    have h_high :
        distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t) *
          ENNReal.ofReal (t ^ (p - 1)) ≤ HighRHS t := by
      have h_weak := mul_distribFun_pow_le_of_hasWeakType hp₀ hA₀ hT₀ hfH_mem (ENNReal.ofReal t)
      have hp₀_ne_zero : (ENNReal.ofReal p₀ : ℝ≥0∞) ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le, hp₀]
      have hp₀_ne_top : (ENNReal.ofReal p₀ : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
      have hp₀_toReal : (ENNReal.ofReal p₀).toReal = p₀ := ENNReal.toReal_ofReal hp₀.le
      have h_eLpNorm_high :
          eLpNorm (marcinkiewiczSplitHigh t f) (ENNReal.ofReal p₀) μ ^ p₀ =
            ∫⁻ x, ‖marcinkiewiczSplitHigh t f x‖ₑ ^ p₀ ∂μ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀_ne_zero hp₀_ne_top
          hfH_mem.aestronglyMeasurable, ← ENNReal.rpow_mul, hp₀_toReal, one_div,
          inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one]
      rw [h_eLpNorm_high,
        lintegral_marcinkiewiczSplitHigh_pow_eq_setLIntegral hp₀ hf.aestronglyMeasurable] at h_weak
      have h_set_eq : {x | t < ‖f x‖} = {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
        ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
      rw [h_set_eq] at h_weak
      have h_factor : ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal t ^ p₀ * ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
        congr 1; rw [← Real.rpow_add ht]; congr 1; ring
      rw [h_factor]
      calc distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t) *
            (ENNReal.ofReal t ^ p₀ * ENNReal.ofReal (t ^ (p - p₀ - 1)))
          = (ENNReal.ofReal t ^ p₀ *
              distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t)) *
            ENNReal.ofReal (t ^ (p - p₀ - 1)) := by ring
        _ ≤ (ENNReal.ofReal (A₀ ^ p₀) *
              (∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ)) *
            ENNReal.ofReal (t ^ (p - p₀ - 1)) := mul_le_mul' h_weak le_rfl
        _ = HighRHS t := rfl
    have h_low :
        distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t) *
          ENNReal.ofReal (t ^ (p - 1)) ≤ LowRHS t := by
      have h_weak := mul_distribFun_pow_le_of_hasWeakType hp₁ hA₁ hT₁ hfL_mem (ENNReal.ofReal t)
      have hp₁_ne_zero : (ENNReal.ofReal p₁ : ℝ≥0∞) ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le, hp₁]
      have hp₁_ne_top : (ENNReal.ofReal p₁ : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
      have hp₁_toReal : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁.le
      have h_eLpNorm_low :
          eLpNorm (marcinkiewiczSplitLow t f) (ENNReal.ofReal p₁) μ ^ p₁ =
            ∫⁻ x, ‖marcinkiewiczSplitLow t f x‖ₑ ^ p₁ ∂μ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁_ne_zero hp₁_ne_top
          hfL_mem.aestronglyMeasurable, ← ENNReal.rpow_mul, hp₁_toReal, one_div,
          inv_mul_cancel₀ hp₁.ne', ENNReal.rpow_one]
      rw [h_eLpNorm_low,
        lintegral_marcinkiewiczSplitLow_pow_eq_setLIntegral hp₁ hf.aestronglyMeasurable] at h_weak
      have h_set_eq : {x | ‖f x‖ ≤ t} = {x | ‖f x‖ₑ ≤ ENNReal.ofReal t} := by
        ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal_iff ht.le).symm
      rw [h_set_eq] at h_weak
      have h_factor : ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal t ^ p₁ * ENNReal.ofReal (t ^ (p - p₁ - 1)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
        congr 1; rw [← Real.rpow_add ht]; congr 1; ring
      rw [h_factor]
      calc distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t) *
            (ENNReal.ofReal t ^ p₁ * ENNReal.ofReal (t ^ (p - p₁ - 1)))
          = (ENNReal.ofReal t ^ p₁ *
              distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t)) *
            ENNReal.ofReal (t ^ (p - p₁ - 1)) := by ring
        _ ≤ (ENNReal.ofReal (A₁ ^ p₁) *
              (∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ p₁ ∂μ)) *
            ENNReal.ofReal (t ^ (p - p₁ - 1)) := mul_le_mul' h_weak le_rfl
        _ = LowRHS t := rfl
    calc μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t) +
            distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t)) *
            ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' h_subadd le_rfl
      _ = distribFun μ (T (marcinkiewiczSplitLow t f)) (ENNReal.ofReal t) *
            ENNReal.ofReal (t ^ (p - 1)) +
          distribFun μ (T (marcinkiewiczSplitHigh t f)) (ENNReal.ofReal t) *
            ENNReal.ofReal (t ^ (p - 1)) := by ring
      _ ≤ LowRHS t + HighRHS t := add_le_add h_low h_high
      _ = HighRHS t + LowRHS t := by ring
  rw [lintegral_enorm_rpow_eq_layerCake_two hp hTf_meas]
  have hHigh_int_anti :
      Antitone (fun t : ℝ => ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ) :=
    fun _ _ hst => lintegral_mono_set fun _ hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx
  have h_continuous_rpow : ∀ a : ℝ,
      ContinuousOn (fun t : ℝ => ENNReal.ofReal (t ^ a)) (Set.Ioi (0 : ℝ)) := fun a t ht =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t a (Or.inl (mem_Ioi.mp ht).ne'))).continuousWithinAt
  have hHighRHS_meas : AEMeasurable HighRHS (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hHigh_int_anti.measurable.aemeasurable.const_mul _).mul
      ((h_continuous_rpow (p - p₀ - 1)).aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have h_main_t_le :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1)) ≤
        (∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t) + ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t := by
    rw [← lintegral_add_left' hHighRHS_meas]
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with t ht using h_master_ptwise t ht
  have h_high_layer := lintegral_enorm_rpow_eq_layerCake_high hp₀ hpp₀ hf.aestronglyMeasurable
  have hHighInt :
      ENNReal.ofReal (p - p₀) * ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t =
        ENNReal.ofReal (A₀ ^ p₀) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have h_pull : ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t =
        ENNReal.ofReal (A₀ ^ p₀) * ∫⁻ t in Set.Ioi (0 : ℝ),
          (∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ^ p₀ ∂μ) *
            ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_; simp only [HighRHS_def]; ring
    rw [h_pull, h_high_layer]; ring
  have h_low_layer := lintegral_enorm_rpow_eq_layerCake_low_le hp hpp₁ hf.aestronglyMeasurable
  have hLowInt :
      ENNReal.ofReal (p₁ - p) * ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t =
        ENNReal.ofReal (A₁ ^ p₁) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have h_pull : ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t =
        ENNReal.ofReal (A₁ ^ p₁) * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - p₁ - 1)) *
            (∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal t}, ‖f x‖ₑ ^ p₁ ∂μ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_; simp only [LowRHS_def]; ring
    rw [h_pull, h_low_layer]; ring
  have hHighInt_le :
      ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t ≤
        ENNReal.ofReal (A₀ ^ p₀ / (p - p₀)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have h_eq_div : ENNReal.ofReal (A₀ ^ p₀) =
        ENNReal.ofReal (A₀ ^ p₀ / (p - p₀)) * ENNReal.ofReal (p - p₀) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA₀ _) hpp₀_pos.le)]
      congr 1; field_simp
    have hpp₀_ne_zero : (ENNReal.ofReal (p - p₀) : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpp₀_pos
    have hHighInt' : ENNReal.ofReal (p - p₀) * ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t =
        ENNReal.ofReal (p - p₀) *
          (ENNReal.ofReal (A₀ ^ p₀ / (p - p₀)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by
      rw [hHighInt, h_eq_div]; ring
    exact (ENNReal.mul_le_mul_iff_right hpp₀_ne_zero ENNReal.ofReal_ne_top).mp
      (le_of_eq hHighInt')
  have hLowInt_le :
      ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t ≤
        ENNReal.ofReal (A₁ ^ p₁ / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have h_eq_div : ENNReal.ofReal (A₁ ^ p₁) =
        ENNReal.ofReal (A₁ ^ p₁ / (p₁ - p)) * ENNReal.ofReal (p₁ - p) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hA₁ _) hpp₁_pos.le)]
      congr 1; field_simp
    have hpp₁_ne_zero : (ENNReal.ofReal (p₁ - p) : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpp₁_pos
    have hLowInt' : ENNReal.ofReal (p₁ - p) * ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t =
        ENNReal.ofReal (p₁ - p) *
          (ENNReal.ofReal (A₁ ^ p₁ / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by
      rw [hLowInt, h_eq_div]; ring
    exact (ENNReal.mul_le_mul_iff_right hpp₁_ne_zero ENNReal.ofReal_ne_top).mp
      (le_of_eq hLowInt')
  have hA₀_pp₀_nn : 0 ≤ A₀ ^ p₀ / (p - p₀) := div_nonneg (Real.rpow_nonneg hA₀ _) hpp₀_pos.le
  have hA₁_pp₁_nn : 0 ≤ A₁ ^ p₁ / (p₁ - p) := div_nonneg (Real.rpow_nonneg hA₁ _) hpp₁_pos.le
  have h_combined_int_le :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t) + ∫⁻ t in Set.Ioi (0 : ℝ), LowRHS t := h_main_t_le
      _ ≤ ENNReal.ofReal (A₀ ^ p₀ / (p - p₀)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ +
            ENNReal.ofReal (A₁ ^ p₁ / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
          add_le_add hHighInt_le hLowInt_le
      _ = (ENNReal.ofReal (A₀ ^ p₀ / (p - p₀)) +
            ENNReal.ofReal (A₁ ^ p₁ / (p₁ - p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by ring
      _ = ENNReal.ofReal (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
          rw [← ENNReal.ofReal_add hA₀_pp₀_nn hA₁_pp₁_nn]
  have h_ofReal_combine :
      ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal p * ENNReal.ofReal (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) =
        ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
    congr 1; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ p) *
        (ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {x | ENNReal.ofReal (2 * t) < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal p *
            (ENNReal.ofReal (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p)) *
              ∫⁻ x, ‖f x‖ₑ ^ p ∂μ)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal p * ENNReal.ofReal (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by rw [h_ofReal_combine]

/-- **Diagonal Marcinkiewicz interpolation theorem** (Folland, Theorem 6.28, pp. 203–205):
Let `(α, μ)` be an `SFinite` (in particular, `σ`-finite) measure space, let `β` be a normed
group, and let `1 ≤ p₀ < p < p₁ < ∞` and `A₀, A₁ ≥ 0`. Suppose `T : (α → ℝ) → (α → β)` is
subadditive in norm on decompositions `f = fL + fH` with `fL ∈ L^{p₁}(μ)` and `fH ∈ L^{p₀}(μ)`,
and has weak types `(p₀, p₀)` with constant `A₀` and `(p₁, p₁)` with constant `A₁`. Then for every
`f ∈ Lᵖ(μ)` such that `T f` is almost everywhere strongly measurable, `T f ∈ Lᵖ(μ)` and
`‖T f‖_{Lᵖ(μ)} ≤ (2^p * p * (A₀^{p₀} / (p - p₀) + A₁^{p₁} / (p₁ - p)))^{1/p} * ‖f‖_{Lᵖ(μ)}`. -/
theorem marcinkiewicz_interpolation {α β : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [NormedAddCommGroup β]
    {p₀ p p₁ : ℝ} (hp₀_one : 1 ≤ p₀) (hpp₀ : p₀ < p) (hpp₁ : p < p₁)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {T : (α → ℝ) → (α → β)}
    (hT_sub : ∀ ⦃fL fH : α → ℝ⦄,
      MemLp fL (ENNReal.ofReal p₁) μ → MemLp fH (ENNReal.ofReal p₀) μ →
      ∀ᵐ x ∂μ, ‖T (fL + fH) x‖ ≤ ‖T fL x‖ + ‖T fH x‖)
    (hT₀ : ∀ ⦃g : α → ℝ⦄, MemLp g (ENNReal.ofReal p₀) μ →
      AEStronglyMeasurable (T g) μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₀)) ≤
        ENNReal.ofReal A₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : α → ℝ⦄, MemLp g (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T g) μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₁)) ≤
        ENNReal.ofReal A₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hTf_meas : AEStronglyMeasurable (T f) μ) :
    MemLp (T f) (ENNReal.ofReal p) μ ∧
      eLpNorm (T f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal
            (((2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) ^ (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀_one
  have hp : 0 < p := lt_trans hp₀ hpp₀
  have hp₁ : 0 < p₁ := lt_trans hp hpp₁
  have hpp₀_pos : 0 < p - p₀ := sub_pos.mpr hpp₀
  have hpp₁_pos : 0 < p₁ - p := sub_pos.mpr hpp₁
  have hC_nn : 0 ≤ (2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p)) := by positivity
  have hp_inv_nn : (0 : ℝ) ≤ 1 / p := by positivity
  have hp_ne_zero : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  have hp_ne_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp₀_toReal : (ENNReal.ofReal p₀).toReal = p₀ := ENNReal.toReal_ofReal hp₀.le
  have hp₁_toReal : (ENNReal.ofReal p₁).toReal = p₁ := ENNReal.toReal_ofReal hp₁.le
  have hT : SublinearOn T μ (ENNReal.ofReal p₀) (ENNReal.ofReal p₁) := by
    refine ⟨fun fL fH hfL hfH => ?_⟩
    filter_upwards [hT_sub hfL hfH] with x hx
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hx
  have hT₀' : HasWeakType T (ENNReal.ofReal p₀) (ENNReal.ofReal A₀) μ μ := fun g hg => by
    obtain ⟨hm, hb⟩ := hT₀ hg
    refine ⟨hm, ?_⟩; rw [eLpNormWeak_of_ne_top ENNReal.ofReal_ne_top, hp₀_toReal]; exact hb
  have hT₁' : HasWeakType T (ENNReal.ofReal p₁) (ENNReal.ofReal A₁) μ μ := fun g hg => by
    obtain ⟨hm, hb⟩ := hT₁ hg
    refine ⟨hm, ?_⟩; rw [eLpNormWeak_of_ne_top ENNReal.ofReal_ne_top, hp₁_toReal]; exact hb
  have h_lint :=
    marcinkiewicz_diagonal_finite_aux hp₀ hpp₀ hpp₁ hA₀ hA₁ hT hT₀' hT₁' hf hTf_meas
  have hLHS_eq : ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ = eLpNorm (T f) (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hTf_meas, ← ENNReal.rpow_mul,
      hp_toReal, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hRHS_eq : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf.aestronglyMeasurable,
      ← ENNReal.rpow_mul, hp_toReal, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  rw [hLHS_eq, hRHS_eq] at h_lint
  have h_raised := ENNReal.rpow_le_rpow h_lint hp_inv_nn
  rw [← ENNReal.rpow_mul, mul_one_div, div_self hp.ne', ENNReal.rpow_one] at h_raised
  have hRHS_simp :
      (ENNReal.ofReal ((2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) *
        eLpNorm f (ENNReal.ofReal p) μ ^ p) ^ ((1 : ℝ) / p) =
        ENNReal.ofReal (((2 : ℝ) ^ p * p *
          (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) ^ ((1 : ℝ) / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_inv_nn,
      ENNReal.ofReal_rpow_of_nonneg hC_nn hp_inv_nn, ← ENNReal.rpow_mul,
      mul_one_div, div_self hp.ne', ENNReal.rpow_one]
  rw [hRHS_simp] at h_raised
  exact ⟨lt_of_le_of_lt h_raised
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), h_raised⟩

end AnalysisBase.Lp
