/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Bridge
import MFG.Systems.PowerGrowthEstimates

/-!
# Pointwise estimates for simple power growth

The momentum space has the supremum norm. The resulting dimension factor occurs in the
dot-product estimate, and hence in the Hamiltonian growth constant.

The proofs apply the library theorems of
`MFG.Systems.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The dot product is controlled by the supremum norms and the dimension. -/
theorem abs_dotProduct_le {d : ℕ} (q p : Point d) :
    |dotProduct q p| ≤ (d : ℝ) * ‖q‖ * ‖p‖ :=
  MFG.Systems.PowerGrowth.abs_dotProduct_le q p

/-- The simple-power assumptions give an explicit upper Hamiltonian bound. -/
theorem hamiltonian_upper {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) :=
  MFG.Systems.PowerGrowth.hamiltonian_upper hreg.toLib hpow.toLib

/-- The lower and upper Hamiltonian estimates give absolute polynomial growth. -/
theorem hamiltonian_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      |H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) :=
  MFG.Systems.PowerGrowth.hamiltonian_abs hreg.toLib hpow.toLib

/-- Multiplying the drift estimate by a positive density gives flux growth. -/
theorem flux_growth {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖m • DpH x p m‖ ≤ hpow.C * (m * ‖p‖ ^ (hpow.α - 1) +
        m ^ (hpow.β - hpow.β / hpow.α + 1) + m) :=
  MFG.Systems.PowerGrowth.flux_growth hpow.toLib

/-- The zero-momentum bound controls the density coercivity integrand. -/
theorem zero_momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤ -H x 0 m * m :=
  MFG.Systems.PowerGrowth.zero_momentum_coercivity hpow.toLib

/-- A convenient rearrangement of the momentum coercivity assumption. -/
theorem momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖p‖ ^ hpow.α / hpow.C ≤ H x p m + hpow.C * (m ^ hpow.β + 1) :=
  MFG.Systems.PowerGrowth.momentum_coercivity hpow.toLib

end Papers.FerreiraGomesUcer2025.SimplePower
