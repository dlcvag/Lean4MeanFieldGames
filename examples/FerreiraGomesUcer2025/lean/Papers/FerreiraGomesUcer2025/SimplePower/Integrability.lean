/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Bridge
import MFG.Systems.PowerGrowthIntegrability
import Papers.FerreiraGomesUcer2025.SimplePower.Exponents
import Papers.FerreiraGomesUcer2025.SimplePower.Growth

/-!
# Integrability under simple power growth

The Hamiltonian and its momentum derivative are measurable along almost everywhere
measurable fields with positive density. The derivative is obtained as a limit of
finite difference quotients, so its measurability needs no additional assumption.
The library's mixed growth estimates give the dual density and gradient exponents;
Hölder gives integrability of both nonlinear test-pair terms.

The proofs apply the library theorems of
`MFG.Systems.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The coordinate unit cube has Lebesgue measure one, including in dimension zero. -/
theorem cubeMeasure_univ (d : ℕ) : cubeMeasure d Set.univ = 1 :=
  MFG.Systems.PowerGrowth.cubeMeasure_univ d

/-- Joint measurability on positive densities gives measurability along measurable fields. -/
theorem aestronglyMeasurable_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => H x (Du x) (m x)) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.aestronglyMeasurable_hamiltonian hreg.toLib hm hDu hmpos

/-- The momentum derivative along measurable fields is the almost everywhere limit
of measurable finite difference quotients of the Hamiltonian. -/
theorem aestronglyMeasurable_momentum_derivative {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => DpH x (Du x) (m x)) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.aestronglyMeasurable_momentum_derivative hreg.toLib hm hDu hmpos

/-- Simple power growth puts the Hamiltonian in the dual density space. -/
theorem memLp_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    MemLp (fun x => H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_hamiltonian hreg.toLib hpow.toLib hm hDu hmpos

/-- Simple power growth puts the whole flux in the dual gradient space. -/
theorem memLp_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    MemLp (fun x => m x • DpH x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_flux hreg.toLib hpow.toLib hm hDu hmpos

/-- Every coordinate of the flux has the dual gradient exponent. -/
theorem memLp_flux_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) (i : Fin d) :
    MemLp (fun x => (m x • DpH x (Du x) (m x)) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_flux_component hreg.toLib hpow.toLib hm hDu hmpos i

/-- Pairing the Hamiltonian with an admissible density is integrable. -/
theorem integrable_hamiltonian_mul {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x)
    {ν : Field d}
    (hν : MemLp ν (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => H x (Du x) (m x) * ν x) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.integrable_hamiltonian_mul hreg.toLib hpow.toLib hm hDu hmpos hν

/-- Pairing the flux with an admissible gradient is integrable. -/
theorem integrable_flux_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x)
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (m x • DpH x (Du x) (m x)) (Dw x))
      (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.integrable_flux_dotProduct hreg.toLib hpow.toLib hm hDu hmpos hDw

end Papers.FerreiraGomesUcer2025.SimplePower
