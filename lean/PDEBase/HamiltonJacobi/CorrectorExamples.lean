/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift
import PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples
import PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness

/-!
# Explicit Solutions of Cell Problems: Non-Uniqueness and 1D Uniqueness

This file formalizes explicit periodic and non-periodic viscosity solutions of cell equations
`H(y, p + Dv) = c` from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

* **Example 4.41** (`ex: nonuniqueness cell 1`, `chapter-periodic.tex`, lines 2742–2761):
  for `φ ∈ C¹` periodic and `H(y, p) = p · (p - Dφ(y))`, both constants `C₁` and `φ + C₂` are
  classical and viscosity solutions of `H(y, Dv) = 0`.
* **Example 4.42** (`ex: nonuniqueness cell 2`, `chapter-periodic.tex`, lines 2773–2822):
  in 1D with `V(y) = 1 - cos(4πy)`, the explicit `1`-periodic `C¹` function `v₁` and its
  half-period translate `v₂(y) = v₁(y + 1/2)` solve `|v'| - V = 0`, and `v₁ - v₂` is nonconstant.
* **Example 4.43** (`ex: nonuniqueness cell 3`, `chapter-periodic.tex`, lines 2827–2863):
  for the same `V` and `0 < p < 1`, there is a unique `ybar ∈ (1/2, 1)` balancing the integrals of
  `V`, giving two continuous `1`-periodic viscosity solutions `v₁, v₂` of `|p + v'| - V = 0` whose
  difference is nonconstant.
* **Proposition 4.44, uniqueness part** (`chapter-periodic.tex`, lines 2875–2918):
  for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩` and `|p| ≥ ⟨V⟩`, every Lipschitz `1`-periodic
  viscosity solution of `|p + v'| - V = |p| - ⟨V⟩` is `C¹` with `v' = ±(V - ⟨V⟩)` everywhere
  (with the sign of `p`), hence unique up to additive constants; and the primitive of `±(V - ⟨V⟩)`
  is such a solution.
* **Example 5.9** (`chapter-almostperiodic.tex`, lines 308–319):
  for continuous `H(p)` and every `q`, `v_q(y) = q · y` is a classical and viscosity solution of
  `H(Dv) = H(q)`, and `v_q` is bounded if and only if `q = 0`.

Note: The effective Hamiltonian `H̄` is not defined here (it belongs to `TRAN-CELL-CONSTANT` and
`TRAN-CELL-PROBLEM`); once the ergodic constant is known to be unique, the constants exhibited
here (`0`, `|p| - ⟨V⟩`, `H(q)`) are the values of `H̄`.

This module is an umbrella that imports its pieces, in `PDEBase/HamiltonJacobi/CorrectorExamples/`:

* `OneDimLift`: One-dimensional lift helpers and Example 4.41
* `NonuniquenessExamples`: Examples 4.42 and 4.43
* `OneDimUniqueness`: Proposition 4.44 and Example 5.9
-/
