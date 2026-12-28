/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowthSeparable
import MFG.Weak.PowerGrowthApriori

/-!
# The a priori bound for the separable Hamiltonian

The uniform a priori bound `MFG.Weak.PowerGrowth.uniform_estimates` for the separable Hamiltonian
`H(x, p, m) = H₀(x, p) - g(m)` of `MFG.Systems.PowerGrowthSeparable`. The constant depends only on
the dimension `d`, the growth constant `C`, the exponents `α`, `β` and a bound `R` for `‖V‖`, and is
quantified before `H₀`, `D` and `g`.
-/

open MeasureTheory
open MFG.Systems.PowerGrowth

namespace MFG.Weak.PowerGrowth

/-- Uniform bound for the separable Hamiltonian: one constant `C₁`, depending on `d`, `C`, `α`, `β`
and `R` only, bounds every solution `w ∈ K` of `0 ≤ (A + ε J)(w)(v - w)` for all `v ∈ K`, for every
`ε ≥ 0`, every `V` with `‖V‖ ≤ R`, and every `H₀`, `D`, `g` satisfying the separable conditions
with constants `C`, `α`, `β`. -/
theorem uniform_estimates_separable (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (H₀ : Point d → Point d → ℝ) (D : Point d → Point d → Point d) (g : ℝ → ℝ)
        (hH : SeparableHamiltonian H₀ D) (hg : SeparableCoupling g)
        (hs : SeparableGrowth H₀ D g C α β)
        (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K (hs.hypothesisPowerGrowth hC hα hβ),
            (∀ v ∈ K (hs.hypothesisPowerGrowth hC hα hβ),
              0 ≤ regularizedOperator (hypothesisMonotone_separable hH hg)
                (hs.hypothesisPowerGrowth hC hα hβ) hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar β + ‖w.2‖ ^ gammaBar α β ≤ C₁ ∧ ‖w‖ ≤ C₁ := by
  obtain ⟨C₁, hC₁, h⟩ := uniform_estimates d (C := 2 * C) (α := α) (β := β) (R := R)
    (by positivity) hα hβ hR
  exact ⟨C₁, hC₁, fun H₀ D g hH hg hs V hV hVR ε hε w hw hvi =>
    h _ _ (hypothesisMonotone_separable hH hg) (hs.hypothesisPowerGrowth hC hα hβ)
      rfl rfl rfl V hV hVR ε hε w hw hvi⟩

end MFG.Weak.PowerGrowth
