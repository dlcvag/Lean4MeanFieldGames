/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: functions bounded and Lipschitz on every time strip

Definitions only. This file is part of the trusted specification layer. It names the class of
space-time functions in which the Cauchy problems of the rates of convergence in Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (Theorems 4.37 and 4.40,
`chapter-periodic.tex`, lines 2386–2629; Section 6.4, `chapter-convextorus.tex`, lines 922–1363)
have their unique solutions: bounded and Lipschitz on `[0, T] × ℝⁿ` for every `T`.

## Main definitions

* `PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips` -/

set_option autoImplicit false

open Set

namespace PDEBase.HamiltonJacobi

/-- A function `w(t, x)` on `ℝ × ℝⁿ` is **bounded and Lipschitz on every strip** if for every `T`
there are `M` and `L` with `|w z| ≤ M` and `|w z - w z'| ≤ L * dist z z'` for all `z, z'` in
`[0, T] × ℝⁿ`. Points are `(t, x)`, with Mathlib's product (maximum) distance. -/
def IsBoundedLipschitzOnStrips {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ T : ℝ, ∃ M L : ℝ, ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
    |w z| ≤ M ∧ ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |w z - w z'| ≤ L * dist z z'

end PDEBase.HamiltonJacobi
