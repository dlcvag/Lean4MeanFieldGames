/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.NumericalRange

/-!
# Challenge: convexity of the numerical range

Target for `AnalysisBase.FunctionalAnalysis.NumericalRangeConvex`: the Toeplitz–Hausdorff theorem
for the numerical range `numericalRange T` of a bounded operator on a complex inner product space
(Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Proposition 11.33).
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- **Toeplitz–Hausdorff theorem** (Brezis, Proposition 11.33, last clause, p. 368): for any
bounded linear operator `T ∈ L(H)` on a complex inner product space `H`, the numerical range
`W(T) = {(Tu, u) ; ‖u‖ = 1}` (`numericalRange T`) is convex over `ℝ`.

Brezis states this for a complex Hilbert space `H`; completeness of `H` is not needed in the
proof and is omitted, matching the generality of `numericalRange` in `NumericalRange.lean`. -/
theorem convex_numericalRange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Convex ℝ (numericalRange T) := by
  sorry

end AnalysisBase.FunctionalAnalysis
