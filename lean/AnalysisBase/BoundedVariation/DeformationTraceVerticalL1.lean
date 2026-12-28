/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceVerticalLimit
import AnalysisBase.BoundedVariation.DeformationTraceSheet

/-!
# The vertical slice averages converge to the trace in `L¹`

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, step (2). For
`f` with `TraceDataDir C α a f μ` and trace `g` along `α`, the vertical slice averages
`T_δ f(y) = ∫ f(a y + t, y) ρ_δ'(t) dt` satisfy, with `w = α₀ - C ‖α'‖`, `ĝ(y) = g(y - a y • β)`
and `β = α₀⁻¹ α'`,

`∫ |T_δ f - ĝ| ≤ C₀ / w · |μ|{0 < s - a y ≤ δ} + α₀ / w · m`,

where `m` bounds the `L¹` modulus of translation of `g` along `t β`, `t ∈ [δ/2, δ]`
(`TraceDataDir.integral_abs_sliceAvg_sub_le`), so `T_δ f → ĝ` in `L¹(dy)`
(`TraceDataDir.tendsto_integral_abs_sliceAvg_sub`). The estimate is the pairing estimate of
`TraceDataDir.abs_integral_mul_sub_le` for all test functions `ψ` with `|ψ| ≤ 1`, by duality
(`exists_smooth_dual_real`); that the trace and the slice averages vanish far away is needed for the
duality.

* `TraceDataDir.sliceAvg_eq_zero`: the slice averages vanish far from the origin.
* `TraceDataDir.ae_graphTrace_eq_zero`: so does the trace in the graph variable, almost everywhere.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- The slice averages vanish far from the origin. -/
theorem sliceAvg_eq_zero_of_norm_lt {M : ℝ} (hM : ∀ p : ℝ × E d, M < ‖p‖ → f p = 0) (δ : ℝ)
    {y : E d} (hy : M < ‖y‖) : sliceAvg a f δ y = 0 := by
  unfold sliceAvg sliceInt
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  have : M < ‖((a y + t, y) : ℝ × E d)‖ :=
    hy.trans_le (by rw [Prod.norm_def]; exact le_max_right _ _)
  simp [hM _ this]

/-- The trace along `α` vanishes almost everywhere far from the origin. -/
theorem TraceDataDir.ae_trace_eq_zero (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) : ∃ M : ℝ, ∀ᵐ y : E d, M < ‖y‖ → g y = 0 := by
  obtain ⟨M, hM⟩ := h.toTraceData.bounded
  refine ⟨M, ?_⟩
  set S : Set (E d) := {y | M < ‖y‖} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hgi : Integrable g := hg.1
  have hle : ∀ δ, 0 < δ → ∫ y, S.indicator (fun y => |g y|) y ≤
      ∫ y, |sliceAvg h.graph (fun q => f (untilt (dirSlope α) q)) δ y - g y| := by
    intro δ hδ
    have hT := h.toTraceData.integrable_sliceAvg hδ
    refine integral_mono (hgi.abs.indicator hSm) (hT.sub hgi).abs fun y => ?_
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, sliceAvg_eq_zero_of_norm_lt hM δ hy, zero_sub, abs_neg]
    · rw [indicator_of_notMem hy]; exact abs_nonneg _
  have h0 : ∫ y, S.indicator (fun y => |g y|) y ≤ 0 :=
    ge_of_tendsto hg.2 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hle δ hδ)
  have hnn : 0 ≤ ∫ y, S.indicator (fun y => |g y|) y :=
    integral_nonneg fun y => indicator_nonneg (fun _ _ => abs_nonneg _) _
  have heq := (integral_eq_zero_iff_of_nonneg
    (fun y => indicator_nonneg (fun _ _ => abs_nonneg _) _) (hgi.abs.indicator hSm)).1
    (le_antisymm h0 hnn)
  filter_upwards [heq] with y hy hyS
  rw [Pi.zero_apply, indicator_of_mem hyS, abs_eq_zero] at hy
  exact hy

/-- The trace along `α`, read in the graph variable, vanishes almost everywhere far from the
origin. -/
theorem TraceDataDir.ae_graphTrace_eq_zero (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) : ∃ R : ℝ, ∀ᵐ y : E d, R < ‖y‖ → graphTrace a α g y = 0 := by
  obtain ⟨M, hM⟩ := h.ae_trace_eq_zero hg
  have hκ : (C : ℝ) * ‖dirSlope α‖ < 1 := by exact_mod_cast h.transversal
  set β := dirSlope α with hβ
  have hκ' : 0 < 1 - (C : ℝ) * ‖β‖ := by linarith
  set R : ℝ := (M + |a 0| * ‖β‖) / (1 - (C : ℝ) * ‖β‖) + 1 with hRdef
  refine ⟨R, ?_⟩
  set S : Set (E d) := {y | M < ‖y‖} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set G : E d → ℝ := S.indicator g with hG
  have hGae : G =ᵐ[volume] 0 := by
    filter_upwards [hM] with y hy
    by_cases hyS : y ∈ S
    · rw [hG, indicator_of_mem hyS, hy hyS]; rfl
    · rw [hG, indicator_of_notMem hyS]; rfl
  have hGi : Integrable G := hg.1.indicator hSm
  have hsb := h.integral_abs_comp_sheetBack_le G
  have hz : ∫ y', |G y'| = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hGae] with y hy; simp [hy])
  have hint : Integrable (fun y => |G (sheetBack a α y)|) := (h.integrable_comp_sheetBack hGi).abs
  have hzero : ∫ y, |G (sheetBack a α y)| = 0 :=
    le_antisymm (by rw [hz, mul_zero] at hsb; exact hsb) (integral_nonneg fun _ => abs_nonneg _)
  have hzy := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _) hint).1 hzero
  filter_upwards [hzy] with y hy hyR
  have h1 : M < ‖sheetBack a α y‖ := by
    have hy1 : (M + |a 0| * ‖β‖) / (1 - (C : ℝ) * ‖β‖) < ‖y‖ := by linarith
    rw [div_lt_iff₀ hκ'] at hy1
    have h2 : ‖y‖ - ‖a y • β‖ ≤ ‖sheetBack a α y‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    have h3 : |a y| ≤ |a 0| + C * ‖y‖ := by
      have := h.lipschitz.dist_le_mul y 0
      rw [Real.dist_eq, dist_zero_right] at this
      have h4 := abs_sub_abs_le_abs_sub (a y) (a 0)
      linarith
    have h5 : |a y| * ‖β‖ ≤ (|a 0| + C * ‖y‖) * ‖β‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    nlinarith
  have hy' : |G (sheetBack a α y)| = 0 := hy
  rw [hG, indicator_of_mem h1, abs_eq_zero] at hy'
  exact hy'

/-- **The estimate for the vertical slice averages in `L¹`.** With `w = α₀ - C ‖α'‖`,
`β = α₀⁻¹ α'`, if `g` moves by at most `m` in `L¹` under the translations `t β`,
`t ∈ [δ/2, δ]`, then
`∫ |T_δ f - ĝ| ≤ C₀ / w · |μ|{0 < s - a y ≤ δ} + α₀ / w · m`. -/
theorem TraceDataDir.integral_abs_sliceAvg_sub_le (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {δ : ℝ} (hδ : 0 < δ) {m : ℝ}
    (hm : ∀ t ∈ Icc (δ / 2) δ, translateNorm g (t • dirSlope α) ≤ m) :
    ∫ y, |sliceAvg a f δ y - graphTrace a α g y| ≤
      traceConst / (α.1 - C * ‖α.2‖) * μ.variation.real (aboveStrip a δ) +
        α.1 / (α.1 - C * ‖α.2‖) * m := by
  obtain ⟨R, hR⟩ := h.ae_graphTrace_eq_zero hg
  obtain ⟨M, hM⟩ := h.bounded
  have ha := h.lipschitz.continuous
  have hχ'b : ∀ t, |deriv (traceRamp δ) t| ≤ traceConst / δ := fun t =>
    abs_deriv_traceRamp_le t hδ
  have hVi : Integrable (sliceAvg a f δ) :=
    integrable_sliceInt ha h.integrable (contDiff_traceRamp (δ := δ)) hχ'b
  have hĝi := h.integrable_graphTrace' hg
  set R' := max R M with hR'
  set D : E d → ℝ := fun y => sliceAvg a f δ y - graphTrace a α g y with hD
  have hDi : Integrable D := hVi.sub hĝi
  have hDz : ∀ᵐ y : E d, R' < ‖y‖ → D y = 0 := by
    filter_upwards [hR] with y hy hyR
    simp only [hD]
    rw [sliceAvg_eq_zero_of_norm_lt hM δ (lt_of_le_of_lt (le_max_right _ _) hyR),
      hy (lt_of_le_of_lt (le_max_left _ _) hyR), sub_zero]
  set D1 : E d → ℝ := fun y => if ‖y‖ ≤ R' then D y else 0 with hD1
  have hD1ae : D =ᵐ[volume] D1 := by
    filter_upwards [hDz] with y hy
    by_cases hyR : ‖y‖ ≤ R'
    · simp [hD1, hyR]
    · simp [hD1, hyR, hy (not_le.1 hyR)]
  have hD1i : Integrable D1 := hDi.congr hD1ae
  obtain ⟨ψ, hψs, hψc, hψb, hlim⟩ := exists_smooth_dual_real hD1i (R := R')
    (fun x hx => by simp [hD1, not_le.2 hx])
  have hbd : ∀ n, ∫ y, D1 y * ψ n y ≤ traceConst / (α.1 - C * ‖α.2‖) *
      μ.variation.real (aboveStrip a δ) + α.1 / (α.1 - C * ‖α.2‖) * m := fun n => by
    have key := h.abs_integral_mul_sub_le hg hδ (hψs n).continuous (hψc n) (B := 1) (hψb n) hm
    have hbdψ : ∀ᵐ y : E d ∂volume, ‖ψ n y‖ ≤ 1 :=
      Eventually.of_forall fun y => by simpa using hψb n y
    have hV : Integrable (fun y => ψ n y * sliceAvg a f δ y) :=
      hVi.bdd_mul (hψs n).continuous.aestronglyMeasurable hbdψ
    have hĝ : Integrable (fun y => ψ n y * graphTrace a α g y) :=
      hĝi.bdd_mul (hψs n).continuous.aestronglyMeasurable hbdψ
    have e : ∫ y, D1 y * ψ n y =
        (∫ y, ψ n y * sliceAvg a f δ y) - ∫ y, ψ n y * graphTrace a α g y := by
      rw [← integral_sub hV hĝ]
      refine integral_congr_ae ?_
      filter_upwards [hD1ae] with y hy
      rw [← hy]
      simp only [hD]
      ring
    rw [e]
    exact (le_abs_self _).trans (by simpa using key)
  have hmain := le_of_tendsto' hlim hbd
  calc ∫ y, |sliceAvg a f δ y - graphTrace a α g y| = ∫ y, |D1 y| :=
        integral_congr_ae (hD1ae.mono fun y hy => by simp only [hD] at hy; beta_reduce; rw [hy])
    _ ≤ _ := hmain

/-- **The vertical slice averages converge to the trace in `L¹(dy)`.** -/
theorem TraceDataDir.tendsto_integral_abs_sliceAvg_sub (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) :
    Tendsto (fun δ => ∫ y, |sliceAvg a f δ y - graphTrace a α g y|) (𝓝[>] 0) (𝓝 0) := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have ha := h.lipschitz.continuous
  set c₁ := traceConst / (α.1 - C * ‖α.2‖) with hc₁
  set c₂ := α.1 / (α.1 - C * ‖α.2‖) with hc₂
  have hc₁0 : 0 ≤ c₁ := div_nonneg traceConst_nonneg hw.le
  have hc₂0 : 0 ≤ c₂ := div_nonneg h.pos.le hw.le
  have hstrip := tendsto_variation_aboveStrip ha μ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ : 0 < ε / (2 * (c₂ + 1)) := by positivity
  obtain ⟨η, hη, hηN⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (tendsto_translateNorm hg.1) _ hε₂)
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dist (μ.variation.real (aboveStrip a δ)) 0 <
      ε / (2 * (c₁ + 1)) :=
    Metric.tendsto_nhds.1 hstrip _ (by positivity)
  have hδη : Ioo 0 (η / (‖dirSlope α‖ + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hs, hδη] with δ hδs hδI
  have hδ : 0 < δ := hδI.1
  have hm : ∀ t ∈ Icc (δ / 2) δ,
      translateNorm g (t • dirSlope α) ≤ ε / (2 * (c₂ + 1)) := by
    intro t ht
    have h1 : ‖t • dirSlope α‖ < η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      calc t * ‖dirSlope α‖ ≤ δ * ‖dirSlope α‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ δ * (‖dirSlope α‖ + 1) := by nlinarith
        _ < η / (‖dirSlope α‖ + 1) * (‖dirSlope α‖ + 1) :=
            mul_lt_mul_of_pos_right hδI.2 (by positivity)
        _ = η := div_mul_cancel₀ _ (by positivity)
    have h2 := hηN (y := t • dirSlope α) (by rwa [dist_zero_right])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (translateNorm_nonneg _ _)] at h2
    exact h2.le
  have key := h.integral_abs_sliceAvg_sub_le hg hδ hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
  refine lt_of_le_of_lt key ?_
  rw [Real.dist_eq, sub_zero] at hδs
  set s := μ.variation.real (aboveStrip a δ) with hsdef
  have hs0 : 0 ≤ s := measureReal_nonneg
  have h1 := (lt_div_iff₀ (by positivity)).1 (lt_of_le_of_lt (le_abs_self s) hδs)
  set ε₂ := ε / (2 * (c₂ + 1)) with hε₂def
  have h2 : (c₂ + 1) * ε₂ = ε / 2 := by
    rw [hε₂def]; field_simp
  have hε₂0 : 0 ≤ ε₂ := hε₂.le
  nlinarith [mul_nonneg hc₁0 hs0, mul_nonneg hc₂0 hε₂0]

end

end AnalysisBase.BoundedVariation
