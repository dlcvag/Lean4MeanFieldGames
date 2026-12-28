/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: flat parts at the minimum

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 4.22 (`chapter-periodic.tex`,
lines 1238–1242).

## Main definitions

* `PDEBase.HamiltonJacobi.HasFlatPartAtMin` -/

set_option autoImplicit false

namespace PDEBase.HamiltonJacobi

/-- **Definition 4.22, flat part at the minimum** (Tran, `chapter-periodic.tex`, lines 1238–1242):
a real function `f` on `ℝⁿ` has a flat part at its minimum if the set of its global minimum
points has nonempty interior. When the minimum is attained at `p₀`, this coincides with
`interior {p | f p = f p₀}` being nonempty (`hasFlatPartAtMin_iff_of_isMinOn`); if `f` attains no
minimum, the set is empty and the predicate is false without relying on a junk minimum value. -/
def HasFlatPartAtMin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (interior {p | IsMinOn f Set.univ p}).Nonempty

end PDEBase.HamiltonJacobi
