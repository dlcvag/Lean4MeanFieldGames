/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Bridge
import MFG.Systems.PowerGrowthEstimates

/-!
# Convexity and density monotonicity

Lasry–Lions monotonicity gives monotonicity of the momentum derivative at each positive
density, and antitonicity in the density at each momentum. Restriction to affine lines
then gives convexity in momentum and its supporting-hyperplane inequality.

The proofs apply the library theorems of
`MFG.Systems.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The Hamiltonian is antitone in the positive density, uniformly in momentum. -/
theorem hamiltonian_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (H x p) (Ioi 0) :=
  MFG.Systems.PowerGrowth.hamiltonian_antitone hmon.toLib

/-- At a fixed positive density the actual momentum derivative is monotone. -/
theorem momentum_derivative_monotone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      0 ≤ dotProduct (DpH x p m - DpH x q m) (p - q) :=
  MFG.Systems.PowerGrowth.momentum_derivative_monotone hmon.toLib

/-- At every positive density the Hamiltonian is convex in momentum. -/
theorem hamiltonian_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      ConvexOn ℝ univ (fun p => H x p m) :=
  MFG.Systems.PowerGrowth.hamiltonian_convex hmon.toLib

/-- The actual momentum derivative defines a supporting hyperplane. -/
theorem hamiltonian_supporting {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      H x p m + dotProduct (DpH x p m) (q - p) ≤ H x q m :=
  MFG.Systems.PowerGrowth.hamiltonian_supporting hmon.toLib

end Papers.FerreiraGomesUcer2025.SimplePower
