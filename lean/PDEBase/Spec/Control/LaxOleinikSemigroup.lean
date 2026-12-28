/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue

/-!
# Specification: the Lax–Oleinik semigroup

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 7.3 (`chapter-weakkam.tex`,
lines 161–168). The definition was moved here unchanged from `PDEBase.Control.LaxOleinikSemigroup`
on 11 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.Control.laxOleinikSemigroup`: `T_t⁻ u₀ x = cauchyValue L u₀ x t`.
-/

noncomputable section

namespace PDEBase.Control

/-- **Definition 7.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 161–168): the Lax–Oleinik semigroup `{T_t⁻}_{t ≥ 0}`, defined via
`cauchyValue` as the infimum of `∫₀ᵗ L(γ(s), γ'(s)) ds + u₀(γ(0))` over absolutely continuous
curves `γ` on `[0, t]` ending at `γ(t) = x`. -/
def laxOleinikSemigroup {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cauchyValue L u₀ x t

end PDEBase.Control
