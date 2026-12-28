/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Lp.Tails

/-!
# Challenge: the Kolmogorov–Riesz compactness theorem
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Kolmogorov–Riesz.** For `1 ≤ p < ∞`, a family in `Lᵖ(ℝᵈ)` is totally bounded if and only if it
is bounded, has uniform tails outside balls, and is uniformly continuous under translation. -/
theorem totallyBounded_iff_kolmogorov_riesz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume) :
    TotallyBounded (Set.range fun i => (hf i).toLp (f i)) ↔
      Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)) ∧
      HasUniformLpTails p f ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
        eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε := by
  sorry

end AnalysisBase.Lp
