/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Rellich–Kondrachov compactness into `L^q`

Theorem 9.16 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
for the exponents `q < ∞`. `Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary in the
sense of `AnalysisBase.Domains.HasLipschitzBoundary`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- **Brezis, Theorem 9.16 (Rellich–Kondrachov).** Let `Ω ⊆ ℝ^(n+1)` be bounded and open with
Lipschitz boundary, `1 ≤ p < ∞` and `1 ≤ q < ∞` with `1 / p < 1 / q + 1 / (n + 1)`. Then the
value map `W^{1,p}(Ω) → L^q(Ω)` is a compact operator. -/
theorem exists_isCompactOperator_value_lp
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p⁻¹ < q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator T ∧ ∀ u : W1p volume Ω p,
        (T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          TauCeti.W1p.value u := by
  sorry

end AnalysisBase.Sobolev
