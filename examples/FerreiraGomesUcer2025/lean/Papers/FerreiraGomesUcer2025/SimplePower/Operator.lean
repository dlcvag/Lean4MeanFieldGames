/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthHemicontinuous
import Papers.FerreiraGomesUcer2025.SimplePower.Space
import Papers.FerreiraGomesUcer2025.SimplePower.Boundary

/-!
# The simple-power mean-field game operator

The three coefficients have the conjugate exponents needed for continuous `Lp`
pairings. Pulling these pairings back along the density, value and gradient projections
constructs the operator as a genuine continuous linear functional. Its value outside
the nonnegative cone is zero.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains
open scoped BigOperators ENNReal

namespace Papers.FerreiraGomesUcer2025.SimplePower


noncomputable section

/-- A native continuous `Lp` pairing agrees with its cube integral. -/
theorem cube_pairing_eq_integral {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f g : Field d} (hf : MemLpPer p f) (v : Lp ℝ q (torusMeasure d))
    (hg : cubeToTorus g = (v : UnitAddTorus (Fin d) → ℝ)) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d) p q
      (((cubeToTorus_memLp_iff f p).mpr hf).toLp (cubeToTorus f)) v =
        ∫ x, f x * g x ∂cubeMeasure d :=
  MFG.Weak.PowerGrowth.cube_pairing_eq_integral hf v hg

/-- The density coefficient belongs to the dual density space. -/
theorem memLp_densityCoefficient {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β))
      (fun x => -valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) :=
  MFG.Weak.PowerGrowth.memLp_densityCoefficient hmon.toLib hpow.toLib hV hw

/-- Each of the three terms defining the operator is integrable. -/
theorem integrable_operator_terms {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x)) (cubeMeasure d) ∧
    Integrable (fun x => (densityRep hpow w x - 1) * valueRep hpow z x)
      (cubeMeasure d) :=
  MFG.Weak.PowerGrowth.integrable_operator_terms hmon.toLib hpow.toLib hV hw z

/-- The full formula is integrable, so none of its integrals is a totalized junk value. -/
theorem integrable_operator_integrand {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    Integrable (fun x => (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x) (cubeMeasure d) :=
  MFG.Weak.PowerGrowth.integrable_operator_integrand hmon.toLib hpow.toLib hV hw z

/-- The integral formula defines a bounded linear functional in the test pair. -/
theorem exists_operator_functional {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    ∃ L : StrongDual ℝ (X hpow), ∀ z : X hpow,
      L z = ∫ x, (-valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
          densityRep hpow z x +
        dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow z x) +
        (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d :=
  MFG.Weak.PowerGrowth.exists_operator_functional hmon.toLib hpow.toLib hV hw

/-- The mean-field game operator on nonnegative densities, extended by zero elsewhere. -/
def A {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    (w : X hpow) : StrongDual ℝ (X hpow) :=
  MFG.Weak.PowerGrowth.A hmon.toLib hpow.toLib hV w

/-- On the admissible set the operator is the prescribed single cube integral. -/
theorem A_apply {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) (z : X hpow) :
    A hmon hpow hV w z = ∫ x, (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
        densityRep hpow z x +
      dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow z x) +
      (densityRep hpow w x - 1) * valueRep hpow z x ∂cubeMeasure d :=
  MFG.Weak.PowerGrowth.A_apply hmon.toLib hpow.toLib hV hw z

/-- Off the nonnegative cone the total operator is zero. -/
theorem A_of_not_mem {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∉ K hpow) : A hmon hpow hV w = 0 :=
  MFG.Weak.PowerGrowth.A_of_not_mem hmon.toLib hpow.toLib hV hw

/-- At density one and zero value function, the difference pairing cancels `u` and `V`.
The resulting coercivity integrand is integrable. -/
theorem A_sub_base {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    let w₀ : X hpow := (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
    let f : Field d := fun x =>
      (dotProduct (JsimpleExt DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow w x) -
        densityRep hpow w x * Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) +
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
        densityRep hpow w x * H x 0 1 - H x 0 1 -
        dotProduct (DpH x 0 1) (gradientRep hpow w x)
    Integrable f (cubeMeasure d) ∧
      (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) =
        ∫ x, f x ∂cubeMeasure d :=
  MFG.Weak.PowerGrowth.A_sub_base hmon.toLib hpow.toLib hV hw

end

/-- The operator's difference pairing is nonnegative at almost every spatial point. -/
theorem operator_integrand_difference_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₁ m₂ u₁ u₂ V : ℝ) (p₁ p₂ : Point d),
      0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ ((-u₁ - Hfin H x p₁ m₁ + V) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₁ m₁) (p₁ - p₂) + (m₁ - 1) * (u₁ - u₂)) -
        ((-u₂ - Hfin H x p₂ m₂ + V) * (m₁ - m₂) +
        dotProduct (JsimpleExt DpH x p₂ m₂) (p₁ - p₂) + (m₂ - 1) * (u₁ - u₂)) :=
  MFG.Weak.PowerGrowth.operator_integrand_difference_nonneg hmon.toLib hpow.toLib

/-- The mean-field game operator is monotone on nonnegative densities. -/
theorem isMonotoneOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsMonotoneOperator (K hpow) (A hmon hpow hV) :=
  MFG.Weak.PowerGrowth.isMonotoneOperator_A hmon.toLib hpow.toLib hV

/-- Every operator integrand is continuous along segments with nonnegative densities. -/
theorem operator_integrand_segment_continuous {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₀ m₁ u₀ u₁ V η ν : ℝ) (p₀ p₁ q : Point d),
      0 ≤ m₀ → 0 ≤ m₁ →
      ContinuousOn (fun t : ℝ =>
        (-((1 - t) * u₀ + t * u₁) -
          Hfin H x ((1 - t) • p₀ + t • p₁) ((1 - t) * m₀ + t * m₁) + V) * η +
        dotProduct (JsimpleExt DpH x ((1 - t) • p₀ + t • p₁)
          ((1 - t) * m₀ + t * m₁)) q +
        (((1 - t) * m₀ + t * m₁) - 1) * ν) (Icc 0 1) :=
  MFG.Weak.PowerGrowth.operator_integrand_segment_continuous hmon.toLib hpow.toLib

/-- Dominated convergence gives continuity of the integrated operator pairing along segments. -/
theorem continuousOn_integral_operator_segment {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m₀ m₁ u₀ u₁ V η ν : Field d} {p₀ p₁ q : Gradient d}
    (hm₀ : MemLp m₀ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hm₁ : MemLp m₁ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hu₀ : MemLp u₀ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hu₁ : MemLp u₁ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hη : MemLp η (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hν : MemLp ν (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hn₀ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₀ x)
    (hn₁ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₁ x) :
    ContinuousOn (fun t : ℝ => ∫ x,
      (-((1 - t) * u₀ x + t * u₁ x) -
        Hfin H x ((1 - t) • p₀ x + t • p₁ x) ((1 - t) * m₀ x + t * m₁ x) + V x) *
        η x +
      dotProduct (JsimpleExt DpH x ((1 - t) • p₀ x + t • p₁ x)
        ((1 - t) * m₀ x + t * m₁ x)) (q x) +
      (((1 - t) * m₀ x + t * m₁ x) - 1) * ν x ∂cubeMeasure d) (Icc 0 1) :=
  MFG.Weak.PowerGrowth.continuousOn_integral_operator_segment hmon.toLib hpow.toLib
    hm₀ hm₁ hu₀ hu₁ hV hη hν hp₀ hp₁ hq hn₀ hn₁

/-- The mean-field game operator is hemicontinuous on nonnegative densities. -/
theorem isHemicontinuousOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsHemicontinuousOperator (K hpow) (A hmon hpow hV) :=
  MFG.Weak.PowerGrowth.isHemicontinuousOperator_A hmon.toLib hpow.toLib hV

end Papers.FerreiraGomesUcer2025.SimplePower
