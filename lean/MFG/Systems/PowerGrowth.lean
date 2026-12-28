/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Systems.PowerGrowth

/-!
# Hypotheses for periodic mean-field games with power growth

The setting of Ferreira, Gomes and Üçer (2025): a Hamiltonian `H x p m` of a space variable `x` in
the unit cube, a momentum `p`, and a positive density `m`, together with its momentum derivative
`DpH`. Coordinates are `Fin d → ℝ` with the supremum norm, and the cube `[0,1)^d` carries
Lebesgue measure, which is a probability measure. Functions on the torus enter through the cube
representatives of `MFG.Weak.PowerGrowth`.

* `MFG.Systems.PowerGrowth.RegularityH`: the standing regularity (H1).
* `MFG.Systems.PowerGrowth.HypothesisMonotone`: (H1) and Lasry–Lions monotonicity (A1).
* `MFG.Systems.PowerGrowth.HypothesisPowerGrowth`: the three simple power-growth bounds (A2),
  with their constants `C`, `α`, `β`.
* `MFG.Systems.PowerGrowth.simpleFlux`: the flux `m • DpH`, extended by zero at density zero.
* the exponents `betaBar β = β + 1` (density), `gammaBar α β = α (β + 1) / β` (value gradient) and
  `betaBar' β = (β + 1) / β` (dual density), and the Hölder identities between them.

The definitions are in `MFG.Spec.Systems.PowerGrowth`, and this file proves their first
properties. They are the library copies of the definitions that the paper's challenge states for
itself. The paper's package proves that the two agree.
-/

open MeasureTheory

namespace MFG.Systems.PowerGrowth

noncomputable section

variable {d : ℕ}

/-- The coordinate unit cube has Lebesgue measure one, including in dimension zero. -/
theorem cubeMeasure_univ (d : ℕ) : cubeMeasure d Set.univ = 1 := by
  simp [cubeMeasure, UnitCube, Real.volume_pi_Ico]

/-! ### Exponents

The density exponent is `betaBar β`, the gradient exponent is `gammaBar α β`, and
`Real.conjExponent (gammaBar α β)` is the dual gradient exponent. The drift itself has
exponent `gammaBar α β / (α - 1)`; multiplication by the density gives the dual gradient
exponent by Hölder's inequality. These two exponents must not be confused. -/

/-- The density exponent exceeds one. -/
theorem betaBar_gt_one {β : ℝ} (hβ : 0 < β) : 1 < betaBar β := by
  dsimp [betaBar]
  linarith

/-- The dual density exponent exceeds one. -/
theorem betaBar'_gt_one {β : ℝ} (hβ : 0 < β) : 1 < betaBar' β := by
  exact (lt_div_iff₀ hβ).2 (by linarith)

/-- The gradient exponent is the momentum power times the dual density exponent. -/
theorem gammaBar_eq {α β : ℝ} : gammaBar α β = α * betaBar' β := by
  exact mul_div_assoc α (β + 1) β

/-- The gradient exponent exceeds one. -/
theorem gammaBar_gt_one {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 < gammaBar α β := by
  rw [gammaBar_eq]
  exact one_lt_mul_of_lt_of_le hα (betaBar'_gt_one hβ).le

/-- The density and dual density exponents are Hölder conjugate. -/
theorem betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    Real.HolderConjugate (betaBar β) (betaBar' β) := by
  simpa [betaBar, betaBar', Real.conjExponent] using
    Real.HolderConjugate.conjExponent (betaBar_gt_one hβ)

/-- Raising the density growth to its target exponent gives the density exponent. -/
theorem beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    β * betaBar' β = betaBar β := by
  simpa [betaBar] using (betaBar_holderConjugate hβ).sub_one_mul_conj

/-- The density power in the drift matches the library's mixed growth exponent. -/
theorem drift_density_exponent {α β : ℝ} (hα : 1 < α) :
    β - β / α = (α - 1) / α * β := by
  have hα0 : α ≠ 0 := (lt_trans zero_lt_one hα).ne'
  field_simp

/-- The gradient exponent and its dual are Hölder conjugate. -/
theorem gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderConjugate (gammaBar α β) (Real.conjExponent (gammaBar α β)) := by
  exact Real.HolderConjugate.conjExponent (gammaBar_gt_one hα hβ)

/-- The correct conjugate identity uses `gammaBar α β - 1`, not `α - 1`. -/
theorem gammaBar_sub_one_mul_conjExponent {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    (gammaBar α β - 1) * Real.conjExponent (gammaBar α β) = gammaBar α β := by
  exact (gammaBar_holderConjugate hα hβ).sub_one_mul_conj

/-- The momentum power cancels against the drift's own integrability exponent. -/
theorem sub_one_mul_drift_exponent {α β : ℝ} (hα : 1 < α) :
    (α - 1) * (gammaBar α β / (α - 1)) = gammaBar α β := by
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  exact mul_div_cancel₀ _ hα1

/-- Hölder multiplication of density and drift gives the dual gradient exponent. -/
theorem drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Real.HolderTriple (betaBar β) (gammaBar α β / (α - 1))
      (Real.conjExponent (gammaBar α β)) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β + 1 := by linarith
  refine ⟨?_, by dsimp [betaBar]; positivity, ?_⟩
  · dsimp [betaBar, gammaBar, Real.conjExponent]
    field_simp
    ring
  · dsimp [gammaBar]
    positivity

/-- The density Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_betaBar_holderConjugate {β : ℝ} (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (betaBar β)) (ENNReal.ofReal (betaBar' β)) := by
  exact (betaBar_holderConjugate hβ).ennrealOfReal

/-- The gradient Hölder pair in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_holderConjugate {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (gammaBar α β))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) := by
  exact (gammaBar_holderConjugate hα hβ).ennrealOfReal

/-- The density-times-drift Hölder triple in the exponent type used by `MemLp`. -/
theorem ofReal_drift_holderTriple {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    ENNReal.HolderTriple (ENNReal.ofReal (betaBar β))
      (ENNReal.ofReal (gammaBar α β / (α - 1)))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) := by
  exact (drift_holderTriple hα hβ).ennrealOfReal

/-- The gradient power identity in the exponent type used by `MemLp`. -/
theorem ofReal_gammaBar_eq {α β : ℝ} (hα : 1 < α) :
    ENNReal.ofReal (gammaBar α β) = ENNReal.ofReal α * ENNReal.ofReal (betaBar' β) := by
  rw [gammaBar_eq, ENNReal.ofReal_mul (le_trans zero_le_one hα.le)]

/-- The density power identity in the exponent type used by `MemLp`. -/
theorem ofReal_beta_mul_betaBar' {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal β * ENNReal.ofReal (betaBar' β) = ENNReal.ofReal (betaBar β) := by
  rw [← ENNReal.ofReal_mul hβ.le, beta_mul_betaBar' hβ]

end

end MFG.Systems.PowerGrowth
