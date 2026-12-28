/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Systems.ExtendedInverse

/-!
# Challenge: the extended inverse of a strictly increasing coupling
-/

open Filter Metric Set

namespace MFG.Systems

/-- Under continuity, strict monotonicity and unboundedness above on `[0, ∞)`, the extended
inverse `g⁻¹` is well-defined and unique. -/
theorem existsUnique_isExtendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    ∃! gInv : ℝ → ℝ, IsExtendedInverse g gInv := by
  sorry

/-- `g (g⁻¹ z) = z` for `z ≥ g 0`. -/
theorem g_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0))
    {z : ℝ} (hz : g 0 ≤ z) :
    g (extendedInverse g z) = z := by
  sorry

/-- The extended inverse is monotone. -/
theorem monotone_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    Monotone (extendedInverse g) := by
  sorry

/-- The extended inverse is continuous. -/
theorem continuous_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    Continuous (extendedInverse g) := by
  sorry

/-- Pointwise complementarity equivalence:
`m ≥ 0 ∧ -z + g m ≥ 0 ∧ m * (-z + g m) = 0 ↔ m = g⁻¹(z)`. -/
theorem complementarity_iff_eq_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0))
    (m z : ℝ) :
    (0 ≤ m ∧ 0 ≤ -z + g m ∧ m * (-z + g m) = 0) ↔ m = extendedInverse g z := by
  sorry

/-- Power bounds: `(z - g 0)₊^{1/β} / C - C ≤ g⁻¹ z ≤ C (z - g 0)₊^{1/β} + C`. -/
theorem extendedInverse_rpow_bounds {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_growth : ∃ C : ℝ, 1 < C ∧ ∀ m : ℝ, 0 ≤ m → C⁻¹ * m ^ β - C ≤ g m ∧ g m ≤ C * m ^ β + C) :
    ∃ C : ℝ, 1 < C ∧ ∀ z : ℝ,
      (max (z - g 0) 0) ^ (1 / β) / C - C ≤ extendedInverse g z ∧
      extendedInverse g z ≤ C * (max (z - g 0) 0) ^ (1 / β) + C := by
  sorry

end MFG.Systems
