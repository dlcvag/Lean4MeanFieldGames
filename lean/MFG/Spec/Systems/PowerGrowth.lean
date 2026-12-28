/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: hypotheses for periodic mean-field games with power growth

Definitions only. This file is part of the trusted specification layer.

The setting of Ferreira, Gomes and Üçer (2025): a Hamiltonian `H x p m` of a space variable `x` in
the unit cube, a momentum `p`, and a positive density `m`, together with its momentum derivative
`DpH`. Coordinates are `Fin d → ℝ` with the supremum norm, and the cube `[0,1)^d` carries
Lebesgue measure.

## Main definitions

* `MFG.Systems.PowerGrowth.Point`, `Field`, `Gradient`: coordinate space and functions on it.
* `MFG.Systems.PowerGrowth.UnitCube`, `cubeMeasure`, `MemLpPer`, `IsPeriodic`: the cube, its
  Lebesgue measure, integrability on it, and integer periodicity.
* `MFG.Systems.PowerGrowth.dotFunctional`: the functional `w ↦ q ⬝ w`.
* `MFG.Systems.PowerGrowth.betaBar`, `gammaBar`, `betaBar'`: the exponents.
* `MFG.Systems.PowerGrowth.RegularityH`: the standing regularity (H1).
* `MFG.Systems.PowerGrowth.HypothesisMonotone`: (H1) and Lasry–Lions monotonicity (A1).
* `MFG.Systems.PowerGrowth.HypothesisPowerGrowth`: the three simple power-growth bounds (A2).
* `MFG.Systems.PowerGrowth.simpleFlux`: the flux `m • DpH`, extended by zero at density zero.
* `MFG.Systems.PowerGrowth.Hfin`: the Hamiltonian extended to zero density by its supremum.

These definitions moved unchanged from `MFG.Systems.PowerGrowth` and
`MFG.Systems.PowerGrowthBoundary`, which import this file.
-/

open MeasureTheory

namespace MFG.Systems.PowerGrowth

noncomputable section

/-- Coordinate space with the supremum norm. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- Real functions on coordinate space. -/
abbrev Field (d : ℕ) := Point d → ℝ

/-- Vector fields on coordinate space. -/
abbrev Gradient (d : ℕ) := Point d → Point d

variable {d : ℕ}

/-- Integer periodicity of a function on coordinate space. -/
def IsPeriodic {X : Type*} (f : Point d → X) : Prop :=
  ∀ k : Fin d → ℤ, ∀ x, f (x + fun i => (k i : ℝ)) = f x

/-- The half-open unit cube `[0,1)^d`. -/
def UnitCube (d : ℕ) : Set (Point d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1

/-- Lebesgue measure on the unit cube. -/
abbrev cubeMeasure (d : ℕ) : Measure (Point d) := volume.restrict (UnitCube d)

/-- Integrability on the cube; periodicity is imposed separately. -/
abbrev MemLpPer {E : Type*} [NormedAddCommGroup E]
    (p : ENNReal) (f : Point d → E) : Prop := MemLp f p (cubeMeasure d)

/-- The linear functional `w ↦ q ⬝ w`, used to specify the momentum derivative. -/
def dotFunctional (q : Point d) : Point d →L[ℝ] ℝ :=
  ∑ i, q i • ContinuousLinearMap.proj i

/-- Density integrability exponent: `β + 1`. -/
def betaBar (β : ℝ) : ℝ := β + 1

/-- Gradient integrability exponent: `α (β + 1) / β`. -/
def gammaBar (α β : ℝ) : ℝ := α * (β + 1) / β

/-- Conjugate exponent for the potential: `(β + 1) / β`. -/
def betaBar' (β : ℝ) : ℝ := (β + 1) / β

/-- Standing regularity (H1), including the actual momentum derivative. -/
structure RegularityH
    (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop where
  periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)
  measurable_H : Measurable
    (fun (xpm : Point d × Point d × {m : ℝ // 0 < m}) =>
      let (x, p, m) := xpm
      H x p m)
  continuous_H_pm : ∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => H x p m)
    {pm | 0 < pm.2}
  hasFDerivAt_H_p : ∀ᵐ x ∂cubeMeasure d, ∀ (p : Point d) (m : ℝ), 0 < m →
    HasFDerivAt (fun q : Point d => H x q m) (dotFunctional (DpH x p m)) p
  continuous_DpH_pm : ∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => DpH x p m)
    {pm | 0 < pm.2}

/-- Regularity (H1) and Lasry–Lions monotonicity (A1). -/
structure HypothesisMonotone
    (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) : Prop
    extends RegularityH H DpH where
  monotone : ∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 < m₁ → 0 < m₂ →
    0 ≤ (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂)
      + dotProduct (m₁ • DpH x p₁ m₁ - m₂ • DpH x p₂ m₂) (p₁ - p₂)

/-- The three literal bounds in the simple power-growth assumption (A2), with their constants:
`C > 0`, `α > 1`, `β > 0`. -/
structure HypothesisPowerGrowth
    (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) where
  C : ℝ
  α : ℝ
  β : ℝ
  hC : 0 < C
  hα : 1 < α
  hβ : 0 < β
  H_zero_momentum_upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
    H x (0 : Point d) m ≤ -(m ^ β) / C + C
  DpH_upper : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)
  H_lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    H x p m ≥ (‖p‖ ^ α) / C - C * (m ^ β + 1)

/-- The flux `m • DpH`, extended by zero at density zero (and below). -/
def simpleFlux
    (DpH : Point d → Point d → ℝ → Point d)
    (x p : Point d) (m : ℝ) : Point d :=
  if 0 < m then m • DpH x p m else 0

/-- The Hamiltonian at positive density, and its positive-density supremum otherwise.
The real supremum is total; the results below establish its finiteness and limit meaning
on a common full-measure set under the simple-power hypotheses. -/
noncomputable def Hfin {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) (m : ℝ) : ℝ :=
  if 0 < m then H x p m else sSup (H x p '' Set.Ioi 0)

end

end MFG.Systems.PowerGrowth
