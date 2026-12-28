/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the explicit correctors of Examples 4.42 and 4.43

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Examples 4.42 and 4.43
(`chapter-periodic.tex`, lines 2773–2863): the potential `V(y) = 1 - cos(4πy)`, its primitive,
and the explicit `1`-periodic solutions `v₁` and `v₂` of the cell problems of the two examples.

## Main definitions

* `PDEBase.HamiltonJacobi.correctorPotentialCos`
* `PDEBase.HamiltonJacobi.cosPrim`
* `PDEBase.HamiltonJacobi.correctorEx2V1`, `PDEBase.HamiltonJacobi.correctorEx2V2`
* `PDEBase.HamiltonJacobi.correctorEx3V1`, `PDEBase.HamiltonJacobi.correctorEx3V2`
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The 1D periodic potential `V(y) = 1 - cos(4πy)` from Examples 4.42 and 4.43
(Tran, `chapter-periodic.tex`, line 2780). -/
def correctorPotentialCos (y : ℝ) : ℝ := 1 - Real.cos (4 * Real.pi * y)

/-- The primitive `y - sin(4πy)/(4π)` of `correctorPotentialCos` that vanishes at `0`, the
function `∫₀^y V` of Examples 4.42 and 4.43 (Tran, `chapter-periodic.tex`, lines 2800–2802). -/
def cosPrim (y : ℝ) : ℝ := y - Real.sin (4 * Real.pi * y) / (4 * Real.pi)

/-- The explicit `1`-periodic `C¹` solution `v₁` of `|v'| - V = 0` from Example 4.42
(Tran, `chapter-periodic.tex`, lines 2800–2808). -/
def correctorEx2V1 (y : ℝ) : ℝ :=
  cosPrim |Int.fract (y + 1 / 2) - 1 / 2|

/-- The half-period translate `v₂(y) = v₁(y + 1/2)` from Example 4.42
(Tran, `chapter-periodic.tex`, lines 2813–2816). -/
def correctorEx2V2 (y : ℝ) : ℝ :=
  correctorEx2V1 (y + 1 / 2)

/-- The explicit `1`-periodic continuous viscosity solution `v₁` of `|p + v'| - V = 0` from
Example 4.43 (Tran, `chapter-periodic.tex`, lines 2840–2850). -/
def correctorEx3V1 (p ybar y : ℝ) : ℝ :=
  let r := Int.fract (y - (ybar - 1)) + (ybar - 1)
  if 0 ≤ r then cosPrim r - p * r else -cosPrim r - p * r

/-- The half-period translate `v₂(y) = v₁(y + 1/2)` from Example 4.43
(Tran, `chapter-periodic.tex`, lines 2853–2857). -/
def correctorEx3V2 (p ybar y : ℝ) : ℝ :=
  correctorEx3V1 p ybar (y + 1 / 2)

end PDEBase.HamiltonJacobi

end
