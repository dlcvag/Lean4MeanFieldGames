/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the numerical range of an operator on a complex Hilbert space

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.FunctionalAnalysis.numericalRange`: `W(T) = {(Tu, u) ; |u| = 1}` for
  `T ∈ L(H)` (Brezis 2011, Section 11.4, p. 367). Mathlib's inner product is conjugate linear in
  the first variable, so Brezis's `(Tu, u)` is `⟪u, T u⟫_ℂ`.
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

section NumericalRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical range `W(T) = {(Tu, u) ; |u| = 1}` of `T ∈ L(H)` (Brezis, p. 367). In Mathlib's
convention `(Tu, u)` of the book is `⟪u, T u⟫_ℂ`. -/
def numericalRange (T : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ u : H, ‖u‖ = 1 ∧ ⟪u, T u⟫_ℂ = z}

end NumericalRange

end AnalysisBase.FunctionalAnalysis
