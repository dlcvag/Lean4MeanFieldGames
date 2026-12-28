/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Sobolev embeddings into `L^q` on a bounded Lipschitz domain

Corollary 9.14 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, for the exponents `q < ∞`. `Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz
boundary in the sense of `AnalysisBase.Domains.HasLipschitzBoundary`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- **Sobolev embedding** on a bounded Lipschitz domain, for `1 ≤ p < ∞`, `1 ≤ q < ∞` and
`1 / p ≤ 1 / q + 1 / (n + 1)`: `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem exists_eLpNorm_value_le_enorm
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  sorry

end AnalysisBase.Sobolev
