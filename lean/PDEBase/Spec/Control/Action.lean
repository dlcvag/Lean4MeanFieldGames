/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Path

/-!
# Specification: velocities, paths and the gradients of a Lagrangian

Definitions only, part of the trusted specification layer. They were moved here unchanged from
`PDEBase.Control.ActionValueBasics` (`Admissible`) and `PDEBase.Control.FirstVariation` (`DxL`,
`DvL`) (`docs/SPEC_CHANGES.md`, 11 December 2026), so that the statements of Appendix D of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, can be challenges. `Euc` and
`path` are defined in `PDEBase.Spec.Control.Path`, which this file imports.

## Main definitions

* `PDEBase.Control.Admissible`: a velocity in `L^r(t, T)`.
* `PDEBase.Control.DxL`, `PDEBase.Control.DvL`: the position and velocity gradients of `L`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-- A velocity `ω` is admissible from time `t` (for the horizon `T`, exponent `r`) if it lies in
`L^r(t, T)`. Only its values a.e. on `(t, T]` matter. -/
def Admissible (r T t : ℝ) (ω : ℝ → Euc d) : Prop :=
  MemLp ω (ENNReal.ofReal r) (volume.restrict (Ioc t T))

/-- The position gradient `∂ₓL x v`. -/
def DxL (L : Euc d → Euc d → ℝ) (x v : Euc d) : Euc d := gradient (fun y => L y v) x

/-- The velocity gradient `∂ᵥL x v`. -/
def DvL (L : Euc d → Euc d → ℝ) (x v : Euc d) : Euc d := gradient (L x) v

end PDEBase.Control

end
