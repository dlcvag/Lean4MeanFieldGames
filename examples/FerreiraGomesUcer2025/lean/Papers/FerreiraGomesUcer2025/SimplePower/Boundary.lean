/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowthBoundary
import Papers.FerreiraGomesUcer2025.SimplePower.Convexity
import Papers.FerreiraGomesUcer2025.SimplePower.Integrability

/-!
# Finite Hamiltonian at zero density

The positive-density values have a finite supremum. Their antitonicity identifies
this supremum with the right limit at zero and with the challenge's extension.

The proofs apply the library theorems of
`MFG.Systems.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The Hamiltonian at positive density, and its positive-density supremum otherwise.
The real supremum is total; the results below establish its finiteness and limit meaning
on a common full-measure set under the simple-power hypotheses. -/
noncomputable def Hfin {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) (m : ℝ) : ℝ :=
  if 0 < m then H x p m else sSup (H x p '' Ioi 0)

/-- At positive density the finite extension retains the original Hamiltonian. -/
theorem Hfin_of_pos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : 0 < m) : Hfin H x p m = H x p m := by
  simp [Hfin, hm]

/-- The finite extension is constant on nonpositive densities. -/
theorem Hfin_of_nonpos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : m ≤ 0) : Hfin H x p m = Hfin H x p 0 := by
  simp [Hfin, not_lt.mpr hm]

/-- Positive-density values have a finite upper bound, uniformly in density. -/
theorem hamiltonian_bddAbove {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, BddAbove (H x p '' Ioi 0) :=
  MFG.Systems.PowerGrowth.hamiltonian_bddAbove hmon.toLib hpow.toLib

/-- The positive-density Hamiltonian has the finite right limit specified by `Hfin`. -/
theorem tendsto_hamiltonian_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p,
      Tendsto (H x p) (𝓝[>] (0 : ℝ)) (𝓝 (Hfin H x p 0)) :=
  MFG.Systems.PowerGrowth.tendsto_hamiltonian_zero hmon.toLib hpow.toLib

/-- Antitonicity in density extends to the closed half-line. -/
theorem hamiltonian_fin_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (Hfin H x p) (Ici 0) :=
  MFG.Systems.PowerGrowth.hamiltonian_fin_antitone hmon.toLib hpow.toLib

/-- The challenge's extended-real Hamiltonian is everywhere finite on the same full-measure set. -/
theorem hext_eq_coe_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, Hext H x p m = (Hfin H x p m : WithTop ℝ) := by
  filter_upwards [tendsto_hamiltonian_zero hmon hpow] with x hx
  intro p m
  by_cases hm : 0 < m
  · simp [Hext, Hfin, hm]
  · have ht := WithTop.continuous_coe.continuousAt.tendsto.comp (hx p)
    have he := Classical.epsilon_spec (show ∃ L : WithTop ℝ,
        Tendsto (fun m : ℝ => (H x p m : WithTop ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L) from
      ⟨(Hfin H x p 0 : WithTop ℝ), ht⟩)
    simpa [Hext, Hfin, hm] using tendsto_nhds_unique he ht

/-- Absolute polynomial growth remains valid at zero density. -/
theorem hamiltonian_fin_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      |Hfin H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) :=
  MFG.Systems.PowerGrowth.hamiltonian_fin_abs hmon.toLib hpow.toLib

/-- The coercive lower Hamiltonian bound remains valid at zero density. -/
theorem hamiltonian_fin_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖p‖ ^ hpow.α / hpow.C - hpow.C * (m ^ hpow.β + 1) ≤ Hfin H x p m :=
  MFG.Systems.PowerGrowth.hamiltonian_fin_lower hmon.toLib hpow.toLib

/-- The finite Hamiltonian along measurable fields is measurable, including at zero density. -/
theorem aestronglyMeasurable_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x => Hfin H x (Du x) (m x)) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.aestronglyMeasurable_Hfin hmon.toLib hpow.toLib hm hDu

/-- The finite Hamiltonian of nonnegative densities belongs to the dual density space. -/
theorem memLp_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => Hfin H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_Hfin hmon.toLib hpow.toLib hm hDu hmnonneg

/-- The finite Hamiltonian paired with an admissible density is integrable. -/
theorem integrable_Hfin_mul {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    {ν : Field d}
    (hν : MemLp ν (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => Hfin H x (Du x) (m x) * ν x) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.integrable_Hfin_mul hmon.toLib hpow.toLib hm hDu hmnonneg hν

/-- The canonical extended flux belongs to the dual gradient space. -/
theorem memLp_JsimpleExt {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    MemLp (fun x => JsimpleExt DpH x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_simpleFlux hreg.toLib hpow.toLib hm hDu

/-- Each coordinate of the canonical extended flux has the dual gradient exponent. -/
theorem memLp_JsimpleExt_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) (i : Fin d) :
    MemLp (fun x => JsimpleExt DpH x (Du x) (m x) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.memLp_simpleFlux_component hreg.toLib hpow.toLib hm hDu i

/-- The canonical extended flux paired with an admissible gradient is integrable. -/
theorem integrable_JsimpleExt_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (JsimpleExt DpH x (Du x) (m x)) (Dw x))
      (cubeMeasure d) :=
  MFG.Systems.PowerGrowth.integrable_simpleFlux_dotProduct hreg.toLib hpow.toLib hm hDu hDw

/-- The simple-power flux tends to zero at zero density, for every fixed
momentum on one full-measure set. -/
theorem tendsto_flux_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => m • DpH x p m) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  MFG.Systems.PowerGrowth.tendsto_flux_zero hpow.toLib

/-- Lasry–Lions monotonicity extends to the closed density half-space. -/
theorem monotone_boundary {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-Hfin H x p₁ m₁ + Hfin H x p₂ m₂) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₁ m₁ - JsimpleExt DpH x p₂ m₂) (p₁ - p₂) :=
  MFG.Systems.PowerGrowth.monotone_boundary hmon.toLib hpow.toLib

/-- The zero-extended flux is jointly continuous on nonnegative densities. -/
theorem continuousOn_JsimpleExt {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => JsimpleExt DpH x pm.1 pm.2)
        {pm | 0 ≤ pm.2} :=
  MFG.Systems.PowerGrowth.continuousOn_simpleFlux hreg.toLib hpow.toLib

/-- Every density slice of the finite Hamiltonian is convex in momentum. -/
theorem hamiltonian_fin_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ,
      ConvexOn ℝ univ (fun p => Hfin H x p m) :=
  MFG.Systems.PowerGrowth.hamiltonian_fin_convex hmon.toLib hpow.toLib

/-- Finiteness and convexity give continuity in momentum, including at zero density. -/
theorem continuous_Hfin_momentum {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ, Continuous (fun p => Hfin H x p m) :=
  MFG.Systems.PowerGrowth.continuous_Hfin_momentum hmon.toLib hpow.toLib

/-- The finite Hamiltonian is jointly continuous on the closed density half-space. -/
theorem continuousOn_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => Hfin H x pm.1 pm.2)
        {pm | 0 ≤ pm.2} :=
  MFG.Systems.PowerGrowth.continuousOn_Hfin hmon.toLib hpow.toLib

end Papers.FerreiraGomesUcer2025.SimplePower
