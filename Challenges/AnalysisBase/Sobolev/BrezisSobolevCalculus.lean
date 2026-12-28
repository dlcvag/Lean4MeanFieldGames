/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Challenge: the chain rule and the change of variables in `W^{1,p}`

Propositions 9.5 and 9.6 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, on the project's Sobolev spaces `AnalysisBase.Sobolev.W1p`, for `1 ≤ p ≤ ∞`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

/-- **Differentiation of a composition** (Brezis, Proposition 9.5), on `W^{1,p}(Ω)` for
`1 ≤ p ≤ ∞`. If `F ∈ C¹(ℝ)`, `F 0 = 0` and `|F'| ≤ M`, then for `u ∈ W^{1,p}(Ω)` there is
`v ∈ W^{1,p}(Ω)` whose value is `F ∘ u` and whose weak gradient is `F'(u) ∇u`. -/
theorem w1p_exists_comp_contDiff
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {M : ℝ} (hM : ∀ t, |deriv F t| ≤ M) (u : W1p mu Omega p) :
    ∃ v : W1p mu Omega p,
      (TauCeti.W1p.value v : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => F (TauCeti.W1p.value u x)) ∧
      (TauCeti.W1p.gradient v : E → E) =ᵐ[mu.restrict Omega]
        (fun x => deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) := by
  sorry

/-- **Change of variables** (Brezis, Proposition 9.6), on `W^{1,p}` for `1 ≤ p ≤ ∞`. Let `Ψ` be
a bijection of the open set `U` onto the open set `V`, of class `C¹` on `U`, with inverse `g` of
class `C¹` on `V`, and with bounded derivatives `‖DΨ‖ ≤ M` on `U` and `‖Dg‖ ≤ K` on `V`. For
`u ∈ W^{1,p}(V)` there is `w ∈ W^{1,p}(U)` with value `u ∘ Ψ` and weak gradient
`(DΨ)ᵀ (∇u ∘ Ψ)`, that is `∂_{y_j}(u ∘ Ψ) = Σ_i (∂_{x_i} u ∘ Ψ) ∂_{y_j} Ψ_i`. -/
theorem w1p_exists_comp_c1Diffeo
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {Ψ g : E → E}
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hg : ContDiffOn ℝ 1 g V)
    (hgΨ : ∀ x ∈ (U : Set E), g (Ψ x) = x) (hΨg : ∀ y ∈ (V : Set E), Ψ (g y) = y)
    (hΨmaps : ∀ x ∈ (U : Set E), Ψ x ∈ (V : Set E)) (hgmaps : ∀ y ∈ (V : Set E), g y ∈ (U : Set E))
    {M K : ℝ≥0} (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ x‖ ≤ M)
    (hK : ∀ y ∈ (V : Set E), ‖fderiv ℝ g y‖ ≤ K) (u : W1p mu V p) :
    ∃ w : W1p mu U p,
      (TauCeti.W1p.value w : E → ℝ) =ᵐ[mu.restrict U] (fun x => TauCeti.W1p.value u (Ψ x)) ∧
      (TauCeti.W1p.gradient w : E → E) =ᵐ[mu.restrict U]
        (fun x => (fderiv ℝ Ψ x).adjoint (TauCeti.W1p.gradient u (Ψ x))) := by
  sorry

end AnalysisBase.Sobolev
