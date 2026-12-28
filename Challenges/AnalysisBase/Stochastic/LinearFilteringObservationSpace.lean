/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering

/-!
# Challenge: the closed span of the observations (Øksendal, Lemma 6.2.4)

Target statement for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.4, in the
one-dimensional linear filtering problem (6.2.3), (6.2.4) (`IsLinearFilteringProblem`).

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff`: for
  `T ≥ 0`, the closure `L(Z, T)` in `L²(P)` of the linear combinations
  `c₀ + c₁ Z_{t₁} + ⋯ + c_k Z_{t_k}`, `0 ≤ tᵢ ≤ T`, is the set of the random variables
  `c₀ + ∫_0^T f(t) dZ_t`, `f ∈ L²[0, T]`, `c₀ ∈ ℝ`, where
  `∫_0^T f dZ = ∫_0^T f(t) G(t) X_t dt + ∫_0^T f(t) D(t) dV_t`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The closed span of the observations** (Øksendal, Lemma 6.2.4): in the one-dimensional
linear filtering problem (6.2.3), (6.2.4), for `T ≥ 0`, an element `Y` of `L²(P)` lies in the
closure `L(Z, T)` of the span of `1` and the observations `Z_t`, `t ≤ T`, if and only if
`Y = c₀ + ∫_0^T f(t) dZ_t` almost surely for some `c₀ ∈ ℝ` and some `f ∈ L²[0, T]`,
where `∫_0^T f dZ = ∫_0^T f(t) G(t) X_t dt + ∫_0^T f(t) D(t) dV_t`. -/
theorem IsLinearFilteringProblem.mem_closure_span_observations_iff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) (Y : Lp ℝ 2 P) :
    Y ∈ (Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
        ∃ t ≤ T, (W : Ω → ℝ) =ᵐ[P] Z t}).topologicalClosure ↔
      ∃ (c₀ : ℝ) (f : ℝ≥0 → ℝ), MemLp f 2 (timeVolume 0 T) ∧
        (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + (∫ t, f t * G t * X t ω ∂(timeVolume 0 T) +
          itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) := by
  sorry

end AnalysisBase.Stochastic
