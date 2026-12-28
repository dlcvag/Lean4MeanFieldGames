/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Interface.Systems.PowerGrowth
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Specification: the product space for power growth

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `MFG.Weak.PowerGrowth.X`: the space `L^{β̄} × W^{1,γ̄}` of the normalized torus, for the
  exponents `β̄ = β + 1` and `γ̄ = α (β + 1) / β` of a power-growth hypothesis.
* `MFG.Weak.PowerGrowth.K`: the pairs whose density class is nonnegative almost everywhere.
* `MFG.Weak.PowerGrowth.densityRep`, `valueRep`, `gradientRep`: the fixed representatives on
  coordinate space of the density, the value function and its weak gradient, obtained by composing
  Mathlib's representatives with the quotient map onto the torus.

The instances `densityExponentFact` and `gradientExponentFact` record that both exponents are at
least one, so that the `Lp` and Sobolev spaces are normed. Everything here moved unchanged from
`MFG.Weak.PowerGrowthSpace`, which imports this file.
-/

open MeasureTheory
open scoped ENNReal
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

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

/-- The fixed density representative in the paper's coordinate space. -/
def densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => w.1 (torusQuotient d (WithLp.toLp 2 x))

/-- The fixed value-function representative in the paper's coordinate space. -/
def valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Field d :=
  fun x => AnalysisBase.Sobolev.Torus.value w.2 (torusQuotient d (WithLp.toLp 2 x))

/-- The fixed weak-gradient representative in the paper's coordinate space. -/
def gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) : Gradient d :=
  fun x i => AnalysisBase.Sobolev.Torus.gradient i w.2 (torusQuotient d (WithLp.toLp 2 x))

end Space

end

end MFG.Weak.PowerGrowth
