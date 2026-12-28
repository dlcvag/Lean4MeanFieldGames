/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthExistence
import AnalysisBase.Monotone.VanishingRegularization
import Papers.FerreiraGomesUcer2025.SimplePower.Apriori

/-!
# Vanishing value-function regularization

The reciprocal-parameter variational solutions are uniformly bounded in the reflexive
product space. The library's vanishing-regularization theorem therefore gives a strong
variational solution for the unregularized mean-field game operator.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The unregularized mean-field game operator has a strong variational solution. -/
theorem exists_unregularized_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow, 0 ≤ A hmon hpow hV w (v - w) :=
  MFG.Weak.PowerGrowth.exists_unregularized_vi hmon.toLib hpow.toLib hV

end Papers.FerreiraGomesUcer2025.SimplePower
