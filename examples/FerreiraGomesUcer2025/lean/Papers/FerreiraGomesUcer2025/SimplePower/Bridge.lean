/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Spec.Definitions
import MFG.Systems.PowerGrowth

/-!
# The bridge to the library

The paper's definitions (`Spec/Definitions.lean`) and the library's definitions of the simple-power
case, `MFG.Systems.PowerGrowth`, are copies of each other. This file proves that they agree: the
coordinate space, the cube and its measure, the periodicity predicate, the momentum functional, the
three exponents and the extended flux are equal (by `rfl`), and the hypotheses of the paper convert
field by field to the hypotheses of the library
(`RegularityH.toLib`, `HypothesisMonotone.toLib`, `HypothesisPowerGrowth.toLib`).

The proofs of this package then apply the library theorems of `MFG.Systems.PowerGrowth` and
`MFG.Weak.PowerGrowth` to the converted hypotheses.
-/

open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.SimplePower

section Definitions

variable {d : ℕ}

/-- The paper's coordinate space is the library's. -/
theorem point_eq_lib : Point d = MFG.Systems.PowerGrowth.Point d := rfl

/-- The paper's unit cube is the library's. -/
theorem unitCube_eq_lib : UnitCube d = MFG.Systems.PowerGrowth.UnitCube d := rfl

/-- The paper's cube measure is the library's. -/
theorem cubeMeasure_eq_lib : cubeMeasure d = MFG.Systems.PowerGrowth.cubeMeasure d := rfl

/-- The paper's periodicity predicate is the library's. -/
theorem isPeriodic_iff_lib {X : Type*} (f : Point d → X) :
    IsPeriodic f ↔ MFG.Systems.PowerGrowth.IsPeriodic f := Iff.rfl

/-- The paper's momentum functional is the library's. -/
theorem dotFunctional_eq_lib (q : Point d) :
    dotFunctional q = MFG.Systems.PowerGrowth.dotFunctional q := rfl

/-- The paper's density exponent is the library's. -/
theorem betaBar_eq_lib (β : ℝ) : betaBar β = MFG.Systems.PowerGrowth.betaBar β := rfl

/-- The paper's gradient exponent is the library's. -/
theorem gammaBar_eq_lib (α β : ℝ) :
    gammaBar α β = MFG.Systems.PowerGrowth.gammaBar α β := rfl

/-- The paper's dual density exponent is the library's. -/
theorem betaBar'_eq_lib (β : ℝ) : betaBar' β = MFG.Systems.PowerGrowth.betaBar' β := rfl

/-- The paper's extended simple flux is the library's. -/
theorem jsimpleExt_eq_lib (DpH : Point d → Point d → ℝ → Point d) :
    JsimpleExt DpH = MFG.Systems.PowerGrowth.simpleFlux DpH := rfl

end Definitions

end Papers.FerreiraGomesUcer2025.SimplePower

namespace StationaryMFGChallenge.Hamiltonian

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- The paper's standing regularity (H1) is the library's. -/
theorem RegularityH.toLib (h : RegularityH H DpH) :
    MFG.Systems.PowerGrowth.RegularityH H DpH :=
  ⟨h.periodic_H, h.measurable_H, h.continuous_H_pm, h.hasFDerivAt_H_p, h.continuous_DpH_pm⟩

/-- The paper's (H1) and (A1) are the library's. -/
theorem HypothesisMonotone.toLib (h : HypothesisMonotone H DpH) :
    MFG.Systems.PowerGrowth.HypothesisMonotone H DpH :=
  ⟨h.toRegularityH.toLib, h.monotone⟩

/-- The paper's simple power-growth bundle (A2), with its constants, is the library's. -/
abbrev HypothesisPowerGrowth.toLib (h : HypothesisPowerGrowth H DpH) :
    MFG.Systems.PowerGrowth.HypothesisPowerGrowth H DpH where
  C := h.C
  α := h.α
  β := h.β
  hC := h.hC
  hα := h.hα
  hβ := h.hβ
  H_zero_momentum_upper := h.H_zero_momentum_upper
  DpH_upper := h.DpH_upper
  H_lower := h.H_lower

end StationaryMFGChallenge.Hamiltonian
