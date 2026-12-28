/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyCore

/-!
# Hölder pairing on a general measure space (packet P15, auxiliary)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

The pairing lemmas `integrable_mul_of_Lq` and `tendsto_integral_mul_of_Lp` of `PointwiseDual` are
stated for measures on space-time; the slices of `lem81` are functions on the box. Here are the
same statements for an arbitrary measure space (the proofs are the ones of `PointwiseDual`):

* `integrable_mul_of_Lq'`: `m ∈ L^q`, `g ∈ L^{q'}` give `m g ∈ L¹`;
* `tendsto_integral_mul_of_eLpNorm`: `m ∈ L^q`, `‖g_k‖_{L^{q'}} → 0` give `∫ m g_k → 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}

/-- `m g` is integrable for `m ∈ L^q`, `g ∈ L^{q'}` (Young's inequality pointwise). -/
theorem integrable_mul_of_Lq' (hq : 1 < q) {m g : α → ℝ} (hm : MemLp m (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal (conjExp q)) μ) : Integrable (fun z => m z * g z) μ := by
  have hq' := one_lt_conjExp hq
  have hH := holderConjugate_conjExp hq
  have h1 := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h1
  have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  have hG : Integrable (fun z => ‖m z‖ ^ q / q + ‖g z‖ ^ conjExp q / conjExp q) μ :=
    (h1.div_const _).add (h2.div_const _)
  refine hG.mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hH

/-- **The Hölder estimate**: `‖m‖_{L^q}`-times-`‖g‖_{L^{q'}}` bound of `∫ m g`. -/
theorem abs_integral_mul_le_Lq (hq : 1 < q) {m g : α → ℝ}
    (hm : MemLp m (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal (conjExp q)) μ) :
    |∫ z, m z * g z ∂μ| ≤ (∫ z, ‖m z‖ ^ q ∂μ) ^ (1 / q) *
      (∫ z, ‖g z‖ ^ conjExp q ∂μ) ^ (1 / conjExp q) := by
  have hH := holderConjugate_conjExp hq
  calc |∫ z, m z * g z ∂μ| = ‖∫ z, m z * g z ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖m z * g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖m z‖ * ‖g z‖ ∂μ := by simp only [norm_mul]
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq hH hm hg

/-- **Hölder continuity of the pairing, one-sided form.** -/
theorem tendsto_integral_mul_of_eLpNorm (hq : 1 < q) {m : α → ℝ}
    (hm : MemLp m (ENNReal.ofReal q) μ) {g : ℕ → α → ℝ}
    (hgm : ∀ k, AEStronglyMeasurable (g k) μ)
    (hg : ∀ᶠ k in atTop, MemLp (g k) (ENNReal.ofReal (conjExp q)) μ)
    (h : Tendsto (fun k => eLpNorm (g k) (ENNReal.ofReal (conjExp q)) μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, m z * g k z ∂μ) atTop (𝓝 0) := by
  have hq' : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  have h2 := tendsto_integral_norm_rpow_of_eLpNorm hq' hgm h
  have hB0 : Tendsto (fun k => (∫ z, ‖g k z‖ ^ conjExp q ∂μ) ^ (1 / conjExp q)) atTop (𝓝 0) := by
    have h3 := ((Real.continuousAt_rpow_const 0 (1 / conjExp q)
      (Or.inr (by positivity))).tendsto).comp h2
    rwa [Function.comp_def, Real.zero_rpow (by positivity)] at h3
  have hlim := hB0.const_mul ((∫ z, ‖m z‖ ^ q ∂μ) ^ (1 / q))
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [hg] with k hk
  rw [sub_zero, Real.norm_eq_abs]
  exact abs_integral_mul_le_Lq hq hm hk

end Holder

end GomesRicciardiChallenge
end
