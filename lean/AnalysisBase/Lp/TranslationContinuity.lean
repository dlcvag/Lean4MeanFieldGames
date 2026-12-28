/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Translation
import AnalysisBase.Lp.Mollification

/-!
# Continuity of translation in `L^p`, and shifted mollification

For a finite-dimensional real normed space `E` with an additive Haar measure `μ`, `1 ≤ p < ∞` and
`f ∈ L^p(μ)`: if `ρ_n` are smooth, nonnegative, of integral one, with support in the ball of radius
`1/(n+1)`, and `h_n → 0`, then `tendsto_eLpNorm_shifted_mollify` says
`‖(f ⋆ ρ_n)(· + h_n) - f‖_p → 0` (the mollified function, evaluated at a point shifted by `h_n`,
converges to `f`).

The proof combines `AnalysisBase.Lp.mollifier_tendsto_lp_of_haar` with the continuity of
translation, `AnalysisBase.Lp.tendsto_eLpNorm_translate_sub` (in `AnalysisBase.Lp.Translation`,
which this file imports, together with `exists_translate_eLpNorm_lt`).

Two more statements are for a function with values in any normed group, as `h → 0` in `E` itself:
`tendsto_eLpNorm_translate`, `‖f(· + h) - f‖_p → 0`, and `tendsto_eLpNorm_translate_neg`,
`‖f(· - h) - f‖_p → 0`. They are proved from Mathlib's `Continuous.compMeasurePreservingLp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology Pointwise Convolution

namespace AnalysisBase.Lp

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Shifted mollification converges in `L^p`**: `‖(f ⋆ ρ_n)(· + h_n) - f‖_p → 0` for `h_n → 0`. -/
theorem tendsto_eLpNorm_shifted_mollify {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {ρ : ℕ → E → ℝ} (hρ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)))
    (hρ_int : ∀ n, ∫ x, ρ n x ∂μ = 1) (hρ_nonneg : ∀ n x, 0 ≤ ρ n x) {f : E → ℝ}
    (hf : MemLp f p μ) {h : ℕ → E} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ρ n) (x + h n) - f x)
      p μ) atTop (𝓝 0) := by
  obtain ⟨-, hmem, -, hconv⟩ := mollifier_tendsto_lp_of_haar
    (μ := μ) hp_one hp_top hρ_smooth hρ_supp hρ_int hρ_nonneg hf
  have hcomm : ∀ n x, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ρ n) x =
      ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x := fun n x =>
    convolution_lsmul_comm μ f (ρ n) x
  have hT := tendsto_eLpNorm_translate_sub hp_one hp_top hf hh
  have hsum := hconv.add hT
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => bot_le) (fun n => ?_)
  have hgm : AEStronglyMeasurable (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x)
      μ := ((hmem n).aestronglyMeasurable.sub hf.aestronglyMeasurable)
  have hfm : AEStronglyMeasurable (fun x => f (x + h n) - f x) μ :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right μ (h n)).quasiMeasurePreserving).sub hf.aestronglyMeasurable
  have e1 : eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (x + h n) -
      f (x + h n)) p μ = eLpNorm (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x)
      p μ :=
    eLpNorm_comp_measurePreserving (g := fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x -
      f x) (p := p) hgm (measurePreserving_add_right μ (h n))
  have e2 : (fun x => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ρ n) (x + h n) - f x) =
      fun x => (((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (x + h n) - f (x + h n)) +
        (f (x + h n) - f x) := by
    funext x; rw [hcomm]; ring
  rw [e2]
  refine (eLpNorm_add_le hp_one).trans (le_of_eq ?_)
  rw [show (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (x + h n) - f (x + h n)) =
      (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) ∘
        (fun x => x + h n) from rfl,
      eLpNorm_comp_measurePreserving hgm (measurePreserving_add_right μ (h n))]

end

/-- **Continuity of translation in `Lᵖ`** (ported and generalized from
`LpSpaces/Translation.lean`, `translation_continuous_Lp`).

For a finite-dimensional real normed space `E` with a Borel additive Haar measure `μ`, a normed
target `F`, `1 ≤ p < ∞`, and `f ∈ Lᵖ(μ; F)`, the `Lᵖ`-distance between the translate
`x ↦ f (x + h)` and `f` tends to `0` as `h → 0`. -/
theorem tendsto_eLpNorm_translate
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → F} (hf : MemLp f p μ) :
    Tendsto (fun h : E => eLpNorm (fun x => f (x + h) - f x) p μ) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp_one⟩
  let u : Lp F p μ := hf.toLp f
  let translateMap : C(E, C(E, E)) :=
    ContinuousMap.curry ⟨fun q : E × E => q.2 + q.1, continuous_snd.add continuous_fst⟩
  let shift : E → Lp F p μ := fun h =>
    Lp.compMeasurePreserving (translateMap h) (measurePreserving_add_right μ h) u
  have hcont : Continuous shift :=
    continuous_const.compMeasurePreservingLp translateMap.continuous
      (fun h => measurePreserving_add_right μ h) hp_top
  have hshift0 : shift 0 = u := by
    apply Lp.ext
    have h0 : ⇑(shift 0) =ᵐ[μ] fun x => (⇑u) (translateMap 0 x) :=
      Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ 0)
    filter_upwards [h0] with x hx
    simpa [translateMap] using hx
  have htend_lp : Tendsto shift (𝓝 0) (𝓝 u) := by
    simpa [hshift0] using hcont.tendsto 0
  have htend_eLp : Tendsto (fun h : E => eLpNorm (⇑(shift h) - ⇑u) p μ) (𝓝 0) (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' shift u).mp htend_lp
  refine htend_eLp.congr fun h => ?_
  apply eLpNorm_congr_ae
  have h_comp_ae : ⇑(shift h) =ᵐ[μ] fun x => f (x + h) :=
    (Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ h)).trans
      ((measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [h_comp_ae, hf.coeFn_toLp] with x hx1 hx2
  simp [u, hx1, hx2]

/-- **Continuity of translation by `-h` in `Lᵖ`** (ported and generalized from
`LpSpaces/Translation.lean`). The name `tendsto_eLpNorm_translate_sub` belongs to the
sequential, real-valued statement in `AnalysisBase.Lp.Translation`, so this one ends in `_neg`.

Under the same hypotheses as `tendsto_eLpNorm_translate`,
`eLpNorm (fun x => f (x - h) - f x) p μ → 0` as `h → 0`. -/
theorem tendsto_eLpNorm_translate_neg
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → F} (hf : MemLp f p μ) :
    Tendsto (fun h : E => eLpNorm (fun x => f (x - h) - f x) p μ) (𝓝 0) (𝓝 0) := by
  have hneg : Tendsto (fun h : E => -h) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := E)).tendsto 0
  have hcomp := (tendsto_eLpNorm_translate hp_one hp_top hf).comp hneg
  refine hcomp.congr fun h => ?_
  simp only [Function.comp_apply, sub_eq_add_neg]

end

end AnalysisBase.Lp
