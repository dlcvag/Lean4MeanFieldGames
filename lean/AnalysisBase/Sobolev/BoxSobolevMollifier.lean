/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Mollification
import AnalysisBase.Lp.MollifierSequence

/-!
# Convergence of mollifiers in `L^p` on a finite-dimensional normed space

`AnalysisBase.Lp.mollifier_tendsto_lp` is stated on `EuclideanSpace ℝ (Fin d)`. The boxes of the
library live in `Fin N → ℝ` and the time cylinders in `ℝ × (Fin N → ℝ)`, so the same statement
is needed on a general finite-dimensional real normed space `E` with an additive Haar measure `μ`.
The proof is `AnalysisBase.Lp.mollifier_tendsto_lp_of_haar` (Brezis, Theorem 4.22, with the
space and the measure as parameters), of which `AnalysisBase.Lp.mollifier_tendsto_lp` is the
Euclidean case; this file keeps the box-qualified name and the standard bump sequence.

* `mollifierBump E n`: the standard mollifier with outer radius `1 / (n + 1)`,
  `mollifier E μ n = (mollifierBump E n).normed μ`, with its properties
  `mollifier_props`.
* `mollifier_tendsto_lp_of_haar`: for `f ∈ L^p(μ)`, `1 ≤ p < ∞`, `ρₙ ⋆ f` is smooth, in `L^p`,
  of norm at most `‖f‖`, and tends to `f` in `L^p`.
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Metric
open scoped ENNReal NNReal Topology Pointwise Convolution

namespace AnalysisBase.Sobolev.BoxSobolev

set_option linter.unusedSectionVars false

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convergence of mollifiers in $L^p$ for a Haar measure** (Brezis, Theorem 4.22, p. 109): the
box-qualified name of `AnalysisBase.Lp.mollifier_tendsto_lp_of_haar`, which has the proof. -/
theorem mollifier_tendsto_lp_of_haar {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {ρ : ℕ → E → ℝ}
    (hρ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (hρ_supp : ∀ n, tsupport (ρ n) ⊆
      Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1)))
    (hρ_int : ∀ n, ∫ x, ρ n x ∂μ = 1)
    (hρ_nonneg : ∀ n x, 0 ≤ ρ n x)
    {f : E → ℝ}
    (hf : MemLp f p μ) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) ∧
    (∀ n, MemLp ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ) ∧
    (∀ n, eLpNorm ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ ≤
      eLpNorm f p μ) ∧
    Tendsto
      (fun n => eLpNorm
        (fun x => ((ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - f x) p μ)
      atTop (𝓝 0) :=
  AnalysisBase.Lp.mollifier_tendsto_lp_of_haar hp_one hp_top hρ_smooth hρ_supp hρ_int
    hρ_nonneg hf

/-- The standard mollifier bump of outer radius `1 / (n + 1)`: the box-qualified name of
`AnalysisBase.Lp.mollifierBump`, which has the definition. -/
abbrev mollifierBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : ContDiffBump (0 : E) :=
  AnalysisBase.Lp.mollifierBump E n

/-- The mollifier: the box-qualified name of `AnalysisBase.Lp.mollifier`. -/
abbrev mollifier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) : E → ℝ :=
  AnalysisBase.Lp.mollifier E μ n

/-- Smoothness, support, normalisation and positivity of the mollifiers: the box-qualified name
of `AnalysisBase.Lp.mollifier_props`. -/
theorem mollifier_props (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (mollifier E μ n)) ∧
    (∀ n, tsupport (mollifier E μ n) ⊆ Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1))) ∧
    (∀ n, ∫ x, mollifier E μ n x ∂μ = 1) ∧
    (∀ n x, 0 ≤ mollifier E μ n x) :=
  AnalysisBase.Lp.mollifier_props E μ

end

end

end AnalysisBase.Sobolev.BoxSobolev
