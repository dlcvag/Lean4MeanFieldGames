/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Ehrling's lemma, and compactness of `W^{1,p}(Ω) → L^∞(Ω)` for `p > n + 1`

The abstract Ehrling lemma for a compact operator followed by an injective bounded operator, and
the compactness of the map `u ↦ u` from `W^{1,p}(Ω)` to `L^∞(Ω)` on a bounded open subset of
`ℝ^(n+1)` with Lipschitz boundary, for `n + 1 < p ≤ ∞`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- **Ehrling's lemma.** Let `T : X →L Y` be a compact operator and `J : Y →L Z` an injective
bounded operator. Then for every `ε > 0` there is `C ≥ 0` with
`‖T x‖ ≤ ε ‖x‖ + C ‖J (T x)‖` for all `x`. -/
theorem exists_norm_le_eps_mul_add_of_isCompactOperator
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {J : Y →L[ℝ] Z} (hJ : Function.Injective J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ ε * ‖x‖ + C * ‖J (T x)‖ := by
  sorry

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- **Compact embedding `W^{1,p}(Ω) → L^∞(Ω)` for `n + 1 < p ≤ ∞`** on a bounded open set with
Lipschitz boundary. -/
theorem exists_isCompactOperator_valueTop_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ ⊤ (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator T ∧ ∀ u : W1p volume Ω p,
        (T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          TauCeti.W1p.value u := by
  sorry

end AnalysisBase.Sobolev
