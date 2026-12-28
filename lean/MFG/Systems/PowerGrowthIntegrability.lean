/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.GrowthExponents
import MFG.Systems.PowerGrowthEstimates

/-!
# Integrability under simple power growth

The Hamiltonian and its momentum derivative are measurable along almost everywhere
measurable fields with positive density. The derivative is obtained as a limit of
finite difference quotients, so its measurability needs no additional assumption.
The library's mixed growth estimates give the dual density and gradient exponents;
Hölder gives integrability of both nonlinear test-pair terms.
-/

open MeasureTheory Filter Topology

namespace MFG.Systems.PowerGrowth

private instance cubeMeasure_finite (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Joint measurability on positive densities gives measurability along measurable fields. -/
theorem aestronglyMeasurable_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => H x (Du x) (m x)) (cubeMeasure d) := by
  let positive : ℝ → {t : ℝ // 0 < t} := fun t =>
    ⟨if 0 < t then t else 1, by split_ifs with ht <;> positivity⟩
  have hpositive : Measurable positive := by
    apply Measurable.subtype_mk
    exact Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hcomp := hreg.measurable_H.comp_aemeasurable
    (aemeasurable_id.prodMk (hDu.aemeasurable.prodMk
      (hpositive.comp_aemeasurable hm.aemeasurable)))
  apply hcomp.aestronglyMeasurable.congr
  filter_upwards [hmpos] with x hx
  simp [positive, hx]

/-- The momentum derivative along measurable fields is the almost everywhere limit
of measurable finite difference quotients of the Hamiltonian. -/
theorem aestronglyMeasurable_momentum_derivative {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmpos : ∀ᵐ x ∂cubeMeasure d, 0 < m x) :
    AEStronglyMeasurable (fun x => DpH x (Du x) (m x)) (cubeMeasure d) := by
  have hH := aestronglyMeasurable_hamiltonian hreg hm hDu hmpos
  have hcoord : ∀ i : Fin d,
      AEStronglyMeasurable (fun x => DpH x (Du x) (m x) i) (cubeMeasure d) := by
    intro i
    let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let quotient : ℕ → Point d → ℝ := fun n x => (step n)⁻¹ *
      (H x (Du x + step n • Pi.basisFun ℝ (Fin d) i) (m x) - H x (Du x) (m x))
    have hq : ∀ n, AEStronglyMeasurable (quotient n) (cubeMeasure d) := by
      intro n
      exact ((aestronglyMeasurable_hamiltonian hreg hm
        (hDu.add aestronglyMeasurable_const) hmpos).sub hH).const_mul _
    apply aestronglyMeasurable_of_tendsto_ae atTop hq
    filter_upwards [hreg.hasFDerivAt_H_p, hmpos] with x hx hmx
    have hd := (hx (Du x) (m x) hmx).hasLineDerivAt (Pi.basisFun ℝ (Fin d) i)
    have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
    simpa [quotient, Function.comp_def, dotFunctional, Pi.basisFun_apply, Pi.single_apply] using
      hd.tendsto_slope_zero_right.comp hstep
  exact (AEMeasurable.of_eval fun i => (hcoord i).aemeasurable).aestronglyMeasurable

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
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) := by
  have hp := MemLp.of_eval hDu
  have hp' : MemLp Du
      (ENNReal.ofReal (hpow.α * ((hpow.β + 1) / (hpow.β + 1 - 1))))
      (cubeMeasure d) := by
    simpa [gammaBar, mul_div_assoc] using hp
  have hOne : MemLp (fun _ : Point d => (1 : ℝ))
      (ENNReal.ofReal ((hpow.β + 1) / (hpow.β + 1 - 1))) (cubeMeasure d) :=
    memLp_const 1
  have hH := aestronglyMeasurable_hamiltonian hreg hm.aestronglyMeasurable
    hp.aestronglyMeasurable hmpos
  have hC : 0 ≤ (3 * (d : ℝ) + 1) * hpow.C :=
    mul_nonneg (by positivity) hpow.hC.le
  have h := AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth hpow.hα
    (betaBar_gt_one hpow.hβ) hC hp' hm hOne hH (by
      filter_upwards [hamiltonian_abs hreg hpow, hmpos] with x hx hmx
      simpa [betaBar, abs_of_pos hmx] using hx (Du x) (m x) hmx)
  simpa [betaBar, betaBar'] using h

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
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) := by
  have hp := MemLp.of_eval hDu
  have hp' : MemLp Du
      (ENNReal.ofReal (hpow.α * ((hpow.β + 1) / (hpow.β + 1 - 1))))
      (cubeMeasure d) := by
    simpa [gammaBar, mul_div_assoc] using hp
  have hOne : MemLp (fun _ : Point d => (1 : ℝ))
      (ENNReal.ofReal ((hpow.β + 1) / (hpow.β + 1 - 1))) (cubeMeasure d) :=
    memLp_const 1
  have hD := aestronglyMeasurable_momentum_derivative hreg hm.aestronglyMeasurable
    hp.aestronglyMeasurable hmpos
  have hflux := AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth hpow.hα
    (betaBar_gt_one hpow.hβ) hpow.hC.le hp' hm hOne hD
  have hgrowth : ∀ᵐ x ∂cubeMeasure d,
      ‖DpH x (Du x) (m x)‖ ≤ hpow.C * (‖Du x‖ ^ (hpow.α - 1) +
        |m x| ^ ((hpow.α - 1) / hpow.α * (betaBar hpow.β - 1)) +
        |(1 : ℝ)| ^ ((hpow.α - 1) / hpow.α)) := by
    filter_upwards [hpow.DpH_upper, hmpos] with x hx hmx
    simpa [betaBar, abs_of_pos hmx, ← drift_density_exponent hpow.hα] using
      hx (Du x) (m x) hmx
  simpa [betaBar, gammaBar, Real.conjExponent, mul_div_assoc] using hflux hgrowth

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
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) := by
  exact (memLp_flux hreg hpow hm hDu hmpos).eval i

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
    Integrable (fun x => H x (Du x) (m x) * ν x) (cubeMeasure d) := by
  let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
  exact (memLp_hamiltonian hreg hpow hm hDu hmpos).integrable_mul hν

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
      (cubeMeasure d) := by
  let := (ofReal_gammaBar_holderConjugate hpow.hα hpow.hβ).symm
  exact integrable_finsetSum _ fun i _ =>
    (memLp_flux_component hreg hpow hm hDu hmpos i).integrable_mul (hDw i)

end MFG.Systems.PowerGrowth
