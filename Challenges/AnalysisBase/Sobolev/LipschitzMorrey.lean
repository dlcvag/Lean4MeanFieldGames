/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Morrey's inequality on bounded Lipschitz domains

`Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary and `n + 1 < p ≤ ∞`. Every
`u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function on `ℝ^(n+1)` that is bounded by
`C ‖u‖` and Hölder continuous of exponent `1 - (n + 1) / p` with constant `C ‖u‖`. In particular
`‖u‖_{L^∞(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`, which in dimension one holds for every `p`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- **Morrey's inequality** on a bounded Lipschitz domain, for `n + 1 < p ≤ ∞`. -/
theorem exists_holder_ae_eq_value_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p, ∃ f : Ambient (n + 1) → ℝ,
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f ∧
        (∀ x, |f x| ≤ C * ‖u‖) ∧
        ∀ x y, |f x - f y| ≤
          C * ‖u‖ * dist x y ^ ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / p).toNNReal : ℝ)) := by
  sorry

/-- `W^{1,p}(Ω) ⊆ L^∞(Ω)` on a bounded Lipschitz domain, for `n + 1 < p ≤ ∞`, and for every `p`
in dimension one. -/
theorem exists_eLpNorm_top_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  sorry

end AnalysisBase.Sobolev
