/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation

/-!
# Challenge: the Brownian motion of the innovations (Øksendal, Lemma 6.2.6)

Target statements for Øksendal, *Stochastic Differential Equations*, Section 6.2, Step 3 and
Lemma 6.2.6, in the one-dimensional linear filtering problem (6.2.3), (6.2.4)
(`IsLinearFilteringProblem`), where `X̂` is a jointly measurable version of the estimate
`X̂_s = P_{L(Z, s)}(X_s)` (`IsFilteringEstimate`) and `N_t = Z_t - ∫_0^t G(s) X̂_s ds` is the
innovation process (`innovation`).

The process `R` of Step 3 is defined by `dR_t = D(t)⁻¹ dN_t`, `R_0 = 0` (6.2.14). By (6.2.13),
`dN_t = G(t) (X_t - X̂_t) dt + D(t) dV_t`, so `R_t = ∫_0^t D⁻¹ dN` is
`∫_0^t D(s)⁻¹ G(s) (X_s - X̂_s) ds + ∫_0^t D(s)⁻¹ D(s) dV_s`, almost surely for each `t`.

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_ae_eq`: (6.2.13).
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_continuous_normalizedInnovation`: the
  process `R` has a version with continuous paths.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isBrownianReal_normalizedInnovation`:
  Lemma 6.2.6, every version of `R` with continuous paths is a Brownian motion.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq`:
  `L(R, t) = L(N, t)` (p. 97).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The innovation process as an Itô process** (Øksendal (6.2.13)): in the one-dimensional
linear filtering problem, `dN_t = G(t) (X_t - X̂_t) dt + D(t) dV_t`, that is,
`N_t = ∫_0^t G(s) (X_s - X̂_s) ds + ∫_0^t D(s) dV_s` almost surely, for each `t`. -/
theorem IsLinearFilteringProblem.innovation_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    innovation Z Xhat G t =ᵐ[P] fun ω ↦
      ∫ s, G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
        itoIntegral V ℱ P 0 t (fun s _ ↦ D s) ω := by
  sorry

/-- **The process `R` of Step 3 exists** (Øksendal (6.2.14)): in the one-dimensional linear
filtering problem there is a jointly measurable process `R` with every path continuous and, for
each `t`, `R_t = ∫_0^t D⁻¹ dN = ∫_0^t D⁻¹ G (X - X̂) ds + ∫_0^t D⁻¹ D dV` almost surely. -/
theorem IsLinearFilteringProblem.exists_continuous_normalizedInnovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) :
    ∃ R : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry R) ∧ (∀ ω, Continuous fun t ↦ R t ω) ∧
      ∀ t, R t =ᵐ[P] fun ω ↦
        ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
          itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω := by
  sorry

/-- **`R` is a 1-dimensional Brownian motion** (Øksendal, Lemma 6.2.6): in the one-dimensional
linear filtering problem, let `R` be a process with almost every path continuous and, for each
`t`, `R_t = ∫_0^t D⁻¹ dN = ∫_0^t D⁻¹ G (X - X̂) ds + ∫_0^t D⁻¹ D dV` almost surely (6.2.14). Then
`R` is a Brownian motion. -/
theorem IsLinearFilteringProblem.isBrownianReal_normalizedInnovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω)
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) :
    IsBrownianReal R P := by
  sorry

/-- **`R` and the innovation process span the same space** (Øksendal, p. 97): in the
one-dimensional linear filtering problem, for the process `R` of (6.2.14), `L(R, t) = L(N, t)`
for all `t ≥ 0`. -/
theorem IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) (t : ℝ≥0) :
    linearClosedSpan R P t = linearClosedSpan (innovation Z Xhat G) P t := by
  sorry

end AnalysisBase.Stochastic
