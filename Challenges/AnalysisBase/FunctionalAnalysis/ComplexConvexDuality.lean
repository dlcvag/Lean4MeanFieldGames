/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.FunctionalAnalysis.ComplexConjugate

/-!
# Challenge: Fenchel–Moreau theorem on complex normed spaces

Target for `AnalysisBase.FunctionalAnalysis.ComplexConvexDuality`: a proper, convex, lower
semicontinuous function on a complex normed space equals its biconjugate along the canonical
inclusion of the space into its complex bidual (Brezis, Theorem 1.11, p. 14, and §11.4, p. 363).
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Fenchel–Moreau on a complex normed space** (Brezis, Proposition 11.25, p. 363): if
`φ : E → (-\infty, +\infty]` on a complex normed space `E` is convex, lower semicontinuous, and
not identically `+\infty`, then `φ** = φ` along the canonical inclusion of `E` into its complex
bidual.

Brezis's range `(-\infty, +\infty]` and condition `φ ≢ +\infty` are written for `φ : E → EReal` as
`AnalysisBase.Convex.IsProper φ` (`∀ x, φ x ≠ ⊥` and `∃ x, φ x ≠ ⊤`), matching
`AnalysisBase.Convex.fenchel_moreau`. Because `EReal` carries no `ℝ`-module instance in Mathlib,
real convexity of `φ` is expressed as `ConvexOn ℝ {x | φ x < ⊤} (fun x => (φ x).toReal)` on its
effective domain, which for functions avoiding `⊥` is equivalent to convexity of the epigraph. As
in Brezis Chapter 1 (Theorem 1.11, p. 14) and Section 11.4 (p. 363), `φ**` on `E` means the
biconjugate on `E**` evaluated along `NormedSpace.inclusionInDoubleDual ℂ E`. Completeness of `E`
is not required. -/
theorem complex_fenchel_moreau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E → EReal) (hφ : AnalysisBase.Convex.IsProper φ)
    (hc : ConvexOn ℝ {x | φ x < ⊤} (fun x => (φ x).toReal))
    (hl : LowerSemicontinuous φ) (x : E) :
    complexConjugate (complexConjugate φ)
      (NormedSpace.inclusionInDoubleDual ℂ E x) = φ x := by
  sorry

end AnalysisBase.FunctionalAnalysis
