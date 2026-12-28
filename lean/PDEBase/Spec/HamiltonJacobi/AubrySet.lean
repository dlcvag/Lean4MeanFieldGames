/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Specification: the function `S(x, y)` on the torus and the projected Aubry set

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7, the subsection "The PDE
viewpoint" of the section on the projected Aubry set (`chapter-weakkam.tex`, lines 1463–1516).
As in Chapter 4, functions on the torus `𝕋ⁿ` are `ℤⁿ`-periodic functions on `ℝⁿ`, and a subset
of `𝕋ⁿ` is given by its `ℤⁿ`-invariant lift in `ℝⁿ`. The level `c` is a parameter: the
statements take it to be `H̄(0)` by asking that the cell problem at `0` have a continuous
periodic solution at level `c` (`IsCellConstant H 0 c`).

## Main definitions

* `PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions`: the Lipschitz, `ℤⁿ`-periodic
  subsolutions of `H(x, Dv) = c` on `ℝⁿ`, the book's `v ∈ Lip(𝕋ⁿ)` subsolutions.
* `PDEBase.HamiltonJacobi.periodicMetricSubsolution`: the book's `S(x, y)`.
* `PDEBase.HamiltonJacobi.projectedAubrySet`: Definition 7.32, the projected Aubry set `𝒜`.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-- **Lipschitz periodic subsolutions of `H(x, Dv) = c`** (Tran, `chapter-weakkam.tex`,
lines 1474–1477): the functions `v : ℝⁿ → ℝ` that are Lipschitz, `ℤⁿ`-periodic, and static
viscosity subsolutions of `H(x, Dv) - c = 0` on `ℝⁿ`. They stand for the book's subsolutions
`v ∈ Lip(𝕋ⁿ)` of the cell problem `H(x, Dv) = H̄(0)` on the torus. It is the periodic counterpart
of `globalLipschitzSubsolutions` of Chapter 2. -/
def periodicLipschitzSubsolutions {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {v | (∃ K : NNReal, LipschitzWith K v) ∧ IsPeriodic v ∧
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) v}

/-- **The function `S(x, y)` on the torus** (Tran, `chapter-weakkam.tex`, lines 1474–1477):
`S(x, y) = sup {v(x) - v(y) : v ∈ Lip(𝕋ⁿ) a subsolution of H(x, Dv) = c}`, the supremum over
`periodicLipschitzSubsolutions H c`. The book takes `c = H̄(0)`. Only periodic subsolutions
count, so this differs from Chapter 2's `metricSubsolution`, which takes all Lipschitz
subsolutions on `ℝⁿ`. Lean's value is `0` when the set of differences is empty or not bounded
above; at `c = H̄(0)` it is nonempty and bounded above. -/
def periodicMetricSubsolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v y) '' periodicLipschitzSubsolutions H c)

/-- **Definition 7.32, the projected Aubry set** (Tran, `chapter-weakkam.tex`, lines 1510–1516):
the points `y` for which `x ↦ S(x, y)` is a viscosity solution of the cell problem
`H(x, Du) = c` on the whole torus, here on all of `ℝⁿ`. The book takes `c = H̄(0)`. The set is
given in the lift: it is a subset of `ℝⁿ`, invariant under `ℤⁿ` translations when `H` is
periodic. -/
def projectedAubrySet {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | IsCellSolution H 0 c (fun x => periodicMetricSubsolution H c x y)}

end PDEBase.HamiltonJacobi

end
