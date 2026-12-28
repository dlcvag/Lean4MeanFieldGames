/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: Lagrangians of perturbed problems

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Convex.lagrangian`: the Lagrangian of a perturbed problem (Ekeland and Témam
  1999, Chapter III, Definition 3.1).
* `AnalysisBase.Convex.lagrangianPerturbation`: the perturbation function associated with a
  real-valued Lagrangian on `A × B` (Ekeland and Témam 1999, Chapter VI, equations (4.1)–(4.2)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

/-- **Lagrangian of a Perturbed Problem** (`Lagrangian`, Ekeland and Témam 1999, Chapter III,
Section 3, Definition 3.1, pp. 54–55): the Lagrangian `L : V → StrongDual ℝ Y → EReal` of problem
`𝒫` relative to the perturbation function `Φ : V × Y → EReal`, defined by
`-L(u, p*) = sup_{p ∈ Y} (⟨p*, p⟩ - Φ(u, p))`, i.e., `L(u, p*) = -Φ_u*(p*)`. -/
noncomputable def lagrangian {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (u : V) (pstar : StrongDual ℝ Y) : EReal :=
  -(⨆ p : Y, ((pstar p : EReal) - Φ (u, p)))

/-- Perturbation function `Φ : V → Y → EReal` associated with a real-valued Lagrangian `L` defined
on `A × B`, where `A ⊆ V` and `B ⊆ StrongDual ℝ Y` (Ekeland and Témam 1999, Chapter VI,
Section 4.1, equations (4.1)–(4.2), printed p. 182): for `u ∈ A`,
`Φ u p = ⨆ pStar ∈ B, ((pStar p + L u pStar : ℝ) : EReal)`, and for `u ∉ A`, `Φ u p = ⊤`.

In Chapter VI of Ekeland and Témam (Section 1, p. 166), Lagrangians take real values on `A × B`;
modeling `L : V → StrongDual ℝ Y → ℝ` with values ignored outside `A × B` avoids indeterminate
`⊥ + ⊤` sums in `EReal`. -/
noncomputable def lagrangianPerturbation {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Set V) (B : Set (StrongDual ℝ Y)) (L : V → StrongDual ℝ Y → ℝ)
    (u : V) (p : Y) : EReal :=
  open Classical in
  if u ∈ A then ⨆ pStar ∈ B, ((pStar p + L u pStar : ℝ) : EReal) else ⊤

end AnalysisBase.Convex
