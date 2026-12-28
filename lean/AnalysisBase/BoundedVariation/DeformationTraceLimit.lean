/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceSlice

/-!
# The trace of Lemma 1.1: existence, uniqueness and the bound (1.19)

For `TraceData a f μ`, the slice averages `sliceAvg a f δ` converge in `L¹(dy)` as `δ → 0⁺`
(`TraceData.exists_trace`). The limit `g` is unique almost everywhere (`IsTrace.ae_eq`), and
satisfies `∫ |g| ≤ (C₀ / δ) ∫ |f| + |μ|{0 < s - a y ≤ δ}` for every `δ > 0`
(`TraceData.integral_trace_le`), the estimate (1.19) of Temam and Strang, *Functions of bounded
deformation* (1980), Lemma 1.1.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {a : E d → ℝ} {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}

/-- `g` is the trace of `f` on the graph of `a`: the `L¹` limit of the slice averages. -/
def IsTrace (a : E d → ℝ) (f : ℝ × E d → ℝ) (g : E d → ℝ) : Prop :=
  Integrable g ∧ Tendsto (fun δ => ∫ y, |sliceAvg a f δ y - g y|) (𝓝[>] 0) (𝓝 0)

theorem TraceData.integrable_sliceAvg (h : TraceData a f μ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (sliceAvg a f δ) :=
  integrable_sliceInt h.continuous h.integrable contDiff_traceRamp
    (fun t => abs_deriv_traceRamp_le t hδ)

/-- **Existence of the trace.** -/
theorem TraceData.exists_trace (h : TraceData a f μ) : ∃ g, IsTrace a f g := by
  haveI := isFiniteMeasure_variation_signed μ
  have hd : Measurable fun p : ℝ × E d => p.1 - a p.2 :=
    measurable_fst.sub (h.continuous.measurable.comp measurable_snd)
  have hm : Tendsto (fun δ => μ.variation.real (aboveStrip a δ)) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_strip μ.variation hd)
    simpa [Function.comp_def, Measure.real, aboveStrip] using this
  obtain ⟨g, hg, hlim⟩ := exists_integrable_tendsto_of_cauchy (ν := volume)
    (F := sliceAvg a f) (fun δ hδ => h.integrable_sliceAvg hδ) hm
    (fun δ ε hε hεδ => h.integral_abs_sub_le hε hεδ)
  exact ⟨g, hg, hlim⟩

/-- The trace is unique almost everywhere. -/
theorem IsTrace.ae_eq (h : TraceData a f μ) {g₁ g₂ : E d → ℝ} (h₁ : IsTrace a f g₁)
    (h₂ : IsTrace a f g₂) : g₁ =ᵐ[volume] g₂ := by
  have hle : ∀ δ, 0 < δ → ∫ y, |g₁ y - g₂ y| ≤
      (∫ y, |sliceAvg a f δ y - g₁ y|) + ∫ y, |sliceAvg a f δ y - g₂ y| := fun δ hδ => by
    have hT := h.integrable_sliceAvg hδ
    have e1 : Integrable (fun y => |sliceAvg a f δ y - g₁ y|) := (hT.sub h₁.1).abs
    have e2 : Integrable (fun y => |sliceAvg a f δ y - g₂ y|) := (hT.sub h₂.1).abs
    rw [← integral_add e1 e2]
    refine integral_mono ((h₁.1.sub h₂.1).abs) ((hT.sub h₁.1).abs.add (hT.sub h₂.1).abs)
      fun y => ?_
    have := abs_sub_le (g₁ y) (sliceAvg a f δ y) (g₂ y)
    rw [abs_sub_comm (g₁ y) (sliceAvg a f δ y)] at this
    exact this
  have hlim : Tendsto (fun δ => (∫ y, |sliceAvg a f δ y - g₁ y|) +
      ∫ y, |sliceAvg a f δ y - g₂ y|) (𝓝[>] 0) (𝓝 0) := by
    simpa using h₁.2.add h₂.2
  have h0 : ∫ y, |g₁ y - g₂ y| ≤ 0 :=
    ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hle δ hδ)
  have h1 : ∫ y, |g₁ y - g₂ y| = 0 := le_antisymm h0 (integral_nonneg fun y => abs_nonneg _)
  have h2 := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _)
    (h₁.1.sub h₂.1).abs).1 h1
  filter_upwards [h2] with y hy
  simpa [sub_eq_zero] using hy

/-- **The estimate (1.19).** `∫ |g| ≤ (C₀ / δ) ∫ |f| + |μ|{0 < s - a y ≤ δ}` for every `δ > 0`. -/
theorem TraceData.integral_trace_le (h : TraceData a f μ) {g : E d → ℝ} (hg : IsTrace a f g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ y, |g y| ≤ traceConst / δ * (∫ p, |f p|) + μ.variation.real (aboveStrip a δ) := by
  have hT := h.integrable_sliceAvg hδ
  -- the bound for the slice average at scale `δ`
  have hTb : ∫ y, |sliceAvg a f δ y| ≤ traceConst / δ * (∫ p, |f p|) := by
    have hfa : Integrable fun p : ℝ × E d => |f p| := h.integrable.abs
    have hslice := ae_integrable_slices a hfa
    have hint := integrable_integral_slices a hfa
    rw [integral_eq_integral_slices a hfa, ← integral_const_mul]
    refine integral_mono_ae hT.abs (hint.const_mul _) ?_
    filter_upwards [hslice] with y hy
    have hy' : Integrable (fun t => traceConst / δ * |f (a y + t, y)|) := hy.const_mul _
    calc |sliceAvg a f δ y| = ‖∫ t, f (a y + t, y) * deriv (traceRamp δ) t‖ := by
          simp [sliceAvg, sliceInt]
      _ ≤ ∫ t, traceConst / δ * |f (a y + t, y)| := by
          refine norm_integral_le_of_norm_le hy' (Eventually.of_forall fun t => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          calc |f (a y + t, y)| * |deriv (traceRamp δ) t| ≤ |f (a y + t, y)| * (traceConst / δ) :=
                mul_le_mul_of_nonneg_left (abs_deriv_traceRamp_le t hδ) (abs_nonneg _)
            _ = traceConst / δ * |f (a y + t, y)| := mul_comm _ _
      _ = traceConst / δ * ∫ t, |f (a y + t, y)| := integral_const_mul _ _
  have hle : ∀ ε, 0 < ε → ε ≤ δ → ∫ y, |g y| ≤
      (∫ y, |sliceAvg a f ε y - g y|) + (μ.variation.real (aboveStrip a δ) +
        ∫ y, |sliceAvg a f δ y|) := fun ε hε hεδ => by
    have hTε := h.integrable_sliceAvg hε
    have h1 := h.integral_abs_sub_le hε hεδ
    have h2 : ∫ y, |g y| ≤ ∫ y, (|sliceAvg a f ε y - g y| +
        (|sliceAvg a f δ y - sliceAvg a f ε y| + |sliceAvg a f δ y|)) := by
      refine integral_mono hg.1.abs ((hTε.sub hg.1).abs.add
        (((hT.sub hTε).abs).add hT.abs)) fun y => ?_
      have e1 := abs_sub_le (g y) (sliceAvg a f ε y) 0
      have e2 := abs_sub_le (sliceAvg a f ε y) (sliceAvg a f δ y) 0
      simp only [sub_zero, zero_sub, abs_neg] at e1 e2
      rw [abs_sub_comm (g y)] at e1
      rw [abs_sub_comm (sliceAvg a f ε y)] at e2
      linarith
    have i1 : Integrable (fun y => |sliceAvg a f ε y - g y|) := (hTε.sub hg.1).abs
    have i2 : Integrable (fun y => |sliceAvg a f δ y - sliceAvg a f ε y|) := (hT.sub hTε).abs
    have i3 : Integrable (fun y => |sliceAvg a f δ y|) := hT.abs
    have i23 : Integrable (fun y => |sliceAvg a f δ y - sliceAvg a f ε y| +
        |sliceAvg a f δ y|) := i2.add i3
    rw [integral_add i1 i23, integral_add i2 i3] at h2
    linarith
  have hlim : Tendsto (fun ε => (∫ y, |sliceAvg a f ε y - g y|) +
      (μ.variation.real (aboveStrip a δ) + ∫ y, |sliceAvg a f δ y|)) (𝓝[>] 0)
      (𝓝 (0 + (μ.variation.real (aboveStrip a δ) + ∫ y, |sliceAvg a f δ y|))) :=
    hg.2.add tendsto_const_nhds
  have := ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using hle ε hε.1 hε.2)
  linarith

end

end AnalysisBase.BoundedVariation
