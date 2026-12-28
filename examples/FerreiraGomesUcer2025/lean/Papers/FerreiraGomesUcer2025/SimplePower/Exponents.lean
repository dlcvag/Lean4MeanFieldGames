/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Bridge
import MFG.Systems.PowerGrowth

/-!
# Exponents for simple power growth

The density exponent is `betaBar β`, the gradient exponent is `gammaBar α β`, and
`Real.conjExponent (gammaBar α β)` is the dual gradient exponent. The drift itself has
exponent `gammaBar α β / (α - 1)`; multiplication by the density gives the dual gradient
exponent by Hölder's inequality. These two exponents must not be confused.

The proofs apply the library theorems of
`MFG.Systems.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The density exponent exceeds one. -/
theorem betaBar_gt_one {β : ℝ} (hβ : 0 < β) : 1 < betaBar β :=
  MFG.Systems.PowerGrowth.betaBar_gt_one hβ

/-- The dual density exponent exceeds one. -/
theorem betaBar'_gt_one {β : ℝ} (hβ : 0 < β) : 1 < betaBar' β :=
  MFG.Systems.PowerGrowth.betaBar'_gt_one hβ

/-- The gradient exponent is the momentum power times the dual density exponent. -/
theorem gammaBar_eq {α β : ℝ} : gammaBar α β = α * betaBar' β :=
  MFG.Systems.PowerGrowth.gammaBar_eq

/-- The gradient exponent exceeds one. -/
theorem gammaBar_gt_one {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 < gammaBar α β :=
  MFG.Systems.PowerGrowth.gammaBar_gt_one hα hβ

/-- The density and dual density exponents are Hölder conjugate. -/
theorem betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    Real.HolderConjugate (betaBar β) (betaBar' β) :=
  MFG.Systems.PowerGrowth.betaBar_holderConjugate hβ

/-- Raising the density growth to its target exponent gives the density exponent. -/
theorem beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    β * betaBar' β = betaBar β :=
  MFG.Systems.PowerGrowth.beta_mul_betaBar' hβ

/-- The density power in the drift matches the library's mixed growth exponent. -/
theorem drift_density_exponent {α β : ℝ} (hα : 1 < α) :
    β - β / α = (α - 1) / α * β :=
  MFG.Systems.PowerGrowth.drift_density_exponent hα

/-- The gradient exponent and its dual are Hölder conjugate. -/
theorem gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderConjugate (gammaBar α β) (Real.conjExponent (gammaBar α β)) :=
  MFG.Systems.PowerGrowth.gammaBar_holderConjugate hα hβ

/-- The correct conjugate identity uses `gammaBar α β - 1`, not `α - 1`. -/
theorem gammaBar_sub_one_mul_conjExponent {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    (gammaBar α β - 1) * Real.conjExponent (gammaBar α β) = gammaBar α β :=
  MFG.Systems.PowerGrowth.gammaBar_sub_one_mul_conjExponent hα hβ

/-- The momentum power cancels against the drift's own integrability exponent. -/
theorem sub_one_mul_drift_exponent {α β : ℝ} (hα : 1 < α) :
    (α - 1) * (gammaBar α β / (α - 1)) = gammaBar α β :=
  MFG.Systems.PowerGrowth.sub_one_mul_drift_exponent hα

/-- Hölder multiplication of density and drift gives the dual gradient exponent. -/
theorem drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderTriple (betaBar β) (gammaBar α β / (α - 1))
      (Real.conjExponent (gammaBar α β)) :=
  MFG.Systems.PowerGrowth.drift_holderTriple hα hβ

/-- The density Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (betaBar β)) (ENNReal.ofReal (betaBar' β)) :=
  MFG.Systems.PowerGrowth.ofReal_betaBar_holderConjugate hβ

/-- The gradient Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (gammaBar α β))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) :=
  MFG.Systems.PowerGrowth.ofReal_gammaBar_holderConjugate hα hβ

/-- The density-times-drift Hölder triple in the exponent type used by `MemLp`. -/
theorem ofReal_drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderTriple (ENNReal.ofReal (betaBar β))
      (ENNReal.ofReal (gammaBar α β / (α - 1)))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) :=
  MFG.Systems.PowerGrowth.ofReal_drift_holderTriple hα hβ

/-- The gradient power identity in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_eq {α β : ℝ} (hα : 1 < α) :
    ENNReal.ofReal (gammaBar α β) = ENNReal.ofReal α * ENNReal.ofReal (betaBar' β) :=
  MFG.Systems.PowerGrowth.ofReal_gammaBar_eq hα

/-- The density power identity in the exponent type used by `MemLp`. -/
theorem ofReal_beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal β * ENNReal.ofReal (betaBar' β) = ENNReal.ofReal (betaBar β) :=
  MFG.Systems.PowerGrowth.ofReal_beta_mul_betaBar' hβ

end Papers.FerreiraGomesUcer2025.SimplePower
