/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthSpace
import Papers.FerreiraGomesUcer2025.SimplePower.Exponents
import Papers.FerreiraGomesUcer2025.SimplePower.Integrability
import AnalysisBase.Sobolev.TorusCube
import AnalysisBase.Lp.NonnegCone

/-!
# The product space for simple power growth

The density and Sobolev classes live on the normalized torus. Their three fixed
representatives are obtained by composing Mathlib's measurable representatives with the
quotient map. All representative identities used for linearity are almost-everywhere identities.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open scoped ENNReal
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.SimplePower


noncomputable section

section Space

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d}

/-- The density exponent defines a normed `Lp` space. -/
instance densityExponentFact (hpow : HypothesisPowerGrowth H DpH) :
    Fact (1 ≤ ENNReal.ofReal (betaBar hpow.β)) :=
  ⟨ENNReal.one_le_ofReal.mpr (betaBar_gt_one hpow.hβ).le⟩

/-- The Sobolev exponent defines a normed `Lp` space. -/
instance gradientExponentFact (hpow : HypothesisPowerGrowth H DpH) :
    Fact (1 ≤ ENNReal.ofReal (gammaBar hpow.α hpow.β)) :=
  ⟨ENNReal.one_le_ofReal.mpr (gammaBar_gt_one hpow.hα hpow.hβ).le⟩

/-- The product of density and value-function spaces used by the variational inequality. -/
abbrev X (hpow : HypothesisPowerGrowth H DpH) :=
  Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) ×
    AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β))

/-- The constraint is nonnegativity of the density class. -/
abbrev K (hpow : HypothesisPowerGrowth H DpH) : Set (X hpow) :=
  {w | 0 ≤ᵐ[torusMeasure d] (w.1 : UnitAddTorus (Fin d) → ℝ)}

/-- The product space is reflexive in the form needed by `exists_strong_vi`. -/
theorem reflexive_X (hpow : HypothesisPowerGrowth H DpH) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X hpow)) :=
  MFG.Weak.PowerGrowth.reflexive_X hpow.toLib

/-- The nonnegative density constraint is convex. -/
theorem convex_K (hpow : HypothesisPowerGrowth H DpH) : Convex ℝ (K hpow) :=
  MFG.Weak.PowerGrowth.convex_K hpow.toLib

/-- The nonnegative density constraint is norm closed. -/
theorem isClosed_K (hpow : HypothesisPowerGrowth H DpH) : IsClosed (K hpow) :=
  MFG.Weak.PowerGrowth.isClosed_K hpow.toLib

/-- The constant density one and value function zero satisfy the constraint. -/
theorem basePoint_mem_K (hpow : HypothesisPowerGrowth H DpH) :
    (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0) ∈ K hpow :=
  MFG.Weak.PowerGrowth.basePoint_mem_K hpow.toLib

/-- The admissible set is nonempty. -/
theorem nonempty_K (hpow : HypothesisPowerGrowth H DpH) : (K hpow).Nonempty :=
  MFG.Weak.PowerGrowth.nonempty_K hpow.toLib

/-- The fixed density representative in the paper's coordinate space. -/
def densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => w.1 (torusQuotient d (WithLp.toLp 2 x))

/-- The fixed value-function representative in the paper's coordinate space. -/
def valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => AnalysisBase.Sobolev.Torus.value w.2 (torusQuotient d (WithLp.toLp 2 x))

/-- The fixed weak-gradient representative in the paper's coordinate space. -/
def gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Gradient d :=
  fun x i => AnalysisBase.Sobolev.Torus.gradient i w.2 (torusQuotient d (WithLp.toLp 2 x))

/-- Transferring the density representative back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (densityRep hpow w) = (w.1 : UnitAddTorus (Fin d) → ℝ) :=
  MFG.Weak.PowerGrowth.cubeToTorus_densityRep hpow.toLib w

/-- Transferring the value representative back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (valueRep hpow w) =
      (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ) :=
  MFG.Weak.PowerGrowth.cubeToTorus_valueRep hpow.toLib w

/-- Transferring a gradient component back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) :
    cubeToTorus (fun x => gradientRep hpow w x i) =
      (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ) :=
  MFG.Weak.PowerGrowth.cubeToTorus_gradientRep hpow.toLib w i

/-- The fixed density representative is globally measurable. -/
theorem measurable_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (densityRep hpow w) :=
  MFG.Weak.PowerGrowth.measurable_densityRep hpow.toLib w

/-- The fixed value representative is globally measurable. -/
theorem measurable_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (valueRep hpow w) :=
  MFG.Weak.PowerGrowth.measurable_valueRep hpow.toLib w

/-- The fixed weak gradient is globally measurable. -/
theorem measurable_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (gradientRep hpow w) :=
  MFG.Weak.PowerGrowth.measurable_gradientRep hpow.toLib w

/-- The fixed density representative has the density exponent on the cube. -/
theorem memLp_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar hpow.β)) (densityRep hpow w) :=
  MFG.Weak.PowerGrowth.memLp_densityRep hpow.toLib w

/-- The fixed value representative has the Sobolev exponent on the cube. -/
theorem memLp_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (valueRep hpow w) :=
  MFG.Weak.PowerGrowth.memLp_valueRep hpow.toLib w

/-- Every fixed gradient component has the Sobolev exponent on the cube. -/
theorem memLp_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) (i : Fin d) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (fun x => gradientRep hpow w x i) :=
  MFG.Weak.PowerGrowth.memLp_gradientRep hpow.toLib w i

/-- Admissible density representatives are nonnegative almost everywhere on the cube. -/
theorem densityRep_nonneg (hpow : HypothesisPowerGrowth H DpH) {w : X hpow}
    (hw : w ∈ K hpow) : ∀ᵐ x ∂cubeMeasure d, 0 ≤ densityRep hpow w x :=
  MFG.Weak.PowerGrowth.densityRep_nonneg hpow.toLib hw

/-- The chosen gradient satisfies the paper's periodic integration-by-parts equation. -/
theorem hasWeakDerivPer_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) :
    HasWeakDerivPer i (valueRep hpow w) (fun x => gradientRep hpow w x i) := by
  obtain ⟨hmem, hweak⟩ := MFG.Weak.PowerGrowth.hasWeakDeriv_valueRep hpow.toLib w i
  exact ⟨hmem, fun φ => hweak φ φ.smooth φ.periodic⟩

/-- The chosen representatives form a Sobolev function in the challenge's sense. -/
theorem hasSobolevGradient_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    HasSobolevGradient (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (valueRep hpow w) (gradientRep hpow w) :=
  ⟨memLp_valueRep hpow w, hasWeakDerivPer_valueRep hpow w, memLp_gradientRep hpow w⟩

/-- Every admissible pair yields all regularity required in the final paper statement. -/
theorem solutionRegularity_representatives (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    SolutionRegularity hpow.α hpow.β (densityRep hpow w) (valueRep hpow w)
      (gradientRep hpow w) :=
  ⟨memLp_densityRep hpow w, densityRep_nonneg hpow hw, hasSobolevGradient_valueRep hpow w⟩

/-- The Sobolev exponent dominates the dual density exponent. -/
theorem betaBar'_le_gammaBar (hpow : HypothesisPowerGrowth H DpH) :
    betaBar' hpow.β ≤ gammaBar hpow.α hpow.β :=
  MFG.Weak.PowerGrowth.betaBar'_le_gammaBar hpow.toLib

/-- The density exponent dominates the dual Sobolev exponent. -/
theorem gammaBar_conjExponent_le_betaBar (hpow : HypothesisPowerGrowth H DpH) :
    Real.conjExponent (gammaBar hpow.α hpow.β) ≤ betaBar hpow.β :=
  MFG.Weak.PowerGrowth.gammaBar_conjExponent_le_betaBar hpow.toLib

/-- On the unit cube, the Sobolev exponent embeds into the dual density exponent. -/
theorem memLp_densityDual_of_memLp_gradient (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) f :=
  MFG.Weak.PowerGrowth.memLp_densityDual_of_memLp_gradient hpow.toLib hf

/-- On the unit cube, the density exponent embeds into the dual Sobolev exponent. -/
theorem memLp_gradientDual_of_memLp_density (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (betaBar hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) f :=
  MFG.Weak.PowerGrowth.memLp_gradientDual_of_memLp_density hpow.toLib hf

/-- The value representative can be paired with every density class. -/
theorem memLp_valueRep_densityDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) (valueRep hpow w) :=
  MFG.Weak.PowerGrowth.memLp_valueRep_densityDual hpow.toLib w

/-- The density representative can be paired with every value-function class. -/
theorem memLp_densityRep_gradientDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β)))
      (densityRep hpow w) :=
  MFG.Weak.PowerGrowth.memLp_densityRep_gradientDual hpow.toLib w

/-- The densityRep is integer-periodic because it factors through the quotient. -/
theorem periodic_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (densityRep hpow w) :=
  MFG.Weak.PowerGrowth.periodic_densityRep hpow.toLib w

/-- The cube and torus extended norms of the densityRep agree at every exponent. -/
theorem eLpNorm_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (densityRep hpow w) p (cubeMeasure d) =
      eLpNorm (w.1 : UnitAddTorus (Fin d) → ℝ) p (torusMeasure d) :=
  MFG.Weak.PowerGrowth.eLpNorm_densityRep hpow.toLib w p

/-- The valueRep is integer-periodic because it factors through the quotient. -/
theorem periodic_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (valueRep hpow w) :=
  MFG.Weak.PowerGrowth.periodic_valueRep hpow.toLib w

/-- The cube and torus extended norms of the valueRep agree at every exponent. -/
theorem eLpNorm_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (valueRep hpow w) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d) :=
  MFG.Weak.PowerGrowth.eLpNorm_valueRep hpow.toLib w p

/-- The gradient representative is integer-periodic because it factors through the quotient. -/
theorem periodic_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (gradientRep hpow w) :=
  MFG.Weak.PowerGrowth.periodic_gradientRep hpow.toLib w

/-- The cube and torus extended norms of every gradient component agree. -/
theorem eLpNorm_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) (p : ℝ≥0∞) :
    eLpNorm (fun x => gradientRep hpow w x i) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d) :=
  MFG.Weak.PowerGrowth.eLpNorm_gradientRep hpow.toLib w i p

/-- Fixed densityRep representatives commute with add almost everywhere. -/
theorem densityRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x + densityRep hpow z x :=
  MFG.Weak.PowerGrowth.densityRep_add hpow.toLib w z

/-- Fixed densityRep representatives commute with sub almost everywhere. -/
theorem densityRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x - densityRep hpow z x :=
  MFG.Weak.PowerGrowth.densityRep_sub hpow.toLib w z

/-- Fixed densityRep representatives commute with smul almost everywhere. -/
theorem densityRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    densityRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • densityRep hpow w x :=
  MFG.Weak.PowerGrowth.densityRep_smul hpow.toLib c w

/-- Fixed valueRep representatives commute with add almost everywhere. -/
theorem valueRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w + z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x + valueRep hpow z x :=
  MFG.Weak.PowerGrowth.valueRep_add hpow.toLib w z

/-- Fixed valueRep representatives commute with sub almost everywhere. -/
theorem valueRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w - z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x - valueRep hpow z x :=
  MFG.Weak.PowerGrowth.valueRep_sub hpow.toLib w z

/-- Fixed valueRep representatives commute with smul almost everywhere. -/
theorem valueRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    valueRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • valueRep hpow w x :=
  MFG.Weak.PowerGrowth.valueRep_smul hpow.toLib c w

/-- Fixed gradient representatives commute with add almost everywhere. -/
theorem gradientRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x + gradientRep hpow z x :=
  MFG.Weak.PowerGrowth.gradientRep_add hpow.toLib w z

/-- Fixed gradient representatives commute with sub almost everywhere. -/
theorem gradientRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x - gradientRep hpow z x :=
  MFG.Weak.PowerGrowth.gradientRep_sub hpow.toLib w z

/-- Fixed gradient representatives commute with smul almost everywhere. -/
theorem gradientRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    gradientRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • gradientRep hpow w x :=
  MFG.Weak.PowerGrowth.gradientRep_smul hpow.toLib c w

/-- Fixed densityRep representatives commute with affine segments almost everywhere. -/
theorem densityRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    densityRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • densityRep hpow w x + t • densityRep hpow z x :=
  MFG.Weak.PowerGrowth.densityRep_segment hpow.toLib w z t

/-- Fixed valueRep representatives commute with affine segments almost everywhere. -/
theorem valueRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    valueRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • valueRep hpow w x + t • valueRep hpow z x :=
  MFG.Weak.PowerGrowth.valueRep_segment hpow.toLib w z t

/-- Fixed gradientRep representatives commute with affine segments almost everywhere. -/
theorem gradientRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    gradientRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • gradientRep hpow w x + t • gradientRep hpow z x :=
  MFG.Weak.PowerGrowth.gradientRep_segment hpow.toLib w z t

/-- The reference pair has density one almost everywhere. -/
theorem densityRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    densityRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 1 :=
  MFG.Weak.PowerGrowth.densityRep_basePoint hpow.toLib

/-- The reference pair has value function zero almost everywhere. -/
theorem valueRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    valueRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0 :=
  MFG.Weak.PowerGrowth.valueRep_basePoint hpow.toLib

/-- The reference pair has gradient zero almost everywhere. -/
theorem gradientRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    gradientRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0 :=
  MFG.Weak.PowerGrowth.gradientRep_basePoint hpow.toLib

/-- The density energy of an admissible pair is integrable. -/
theorem integrable_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (fun x => densityRep hpow w x ^ betaBar hpow.β) (cubeMeasure d) :=
  MFG.Weak.PowerGrowth.integrable_densityRep_rpow hpow.toLib hw

/-- The density energy is exactly the corresponding power of the density norm. -/
theorem integral_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    (∫ x, densityRep hpow w x ^ betaBar hpow.β ∂cubeMeasure d) =
      ‖w.1‖ ^ betaBar hpow.β :=
  MFG.Weak.PowerGrowth.integral_densityRep_rpow hpow.toLib hw

end Space

end

end Papers.FerreiraGomesUcer2025.SimplePower
