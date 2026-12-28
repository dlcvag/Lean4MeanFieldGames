/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Spec.FunctionalAnalysis.ComplexConjugate

/-!
# Complex Convex Duality and the Fenchel–Moreau Theorem

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4, Proposition 11.25 (p. 363), for a normed vector space `E` over `ℂ`:

* `AnalysisBase.FunctionalAnalysis.complexConjugate`: the conjugate function on `StrongDual ℂ E`,
  defined through the real part of the complex pairing:
  `φ*(f) = sup_{x ∈ E} {Re⟨f, x⟩ - φ(x)}`.
* `AnalysisBase.FunctionalAnalysis.complex_fenchel_moreau`: if `φ : E → EReal` is proper, convex,
  and lower semicontinuous, then its biconjugate restricted to `E` along the canonical inclusion
  into the complex bidual equals `φ`.

As in Brezis's proof, the complex conjugate reduces to the real Fenchel conjugate
`AnalysisBase.Convex.conjugate` via the real-part isomorphism between `StrongDual ℂ E` and
`StrongDual ℝ E` (`StrongDual.extendRCLikeₗᵢ`), and Proposition 11.25 follows from
`AnalysisBase.Convex.fenchel_moreau`. Completeness of `E` is not needed.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- Along Mathlib's extension isomorphism `StrongDual.extendRCLike` (`StrongDual ℝ E ≃ₗᵢ[ℝ]
StrongDual ℂ E`, the inverse of Brezis's real-part map `I : f ↦ Re f` of Proposition 11.22),
`complexConjugate` agrees with the real Fenchel conjugate `AnalysisBase.Convex.conjugate`. -/
private theorem complexConjugate_extendRCLike {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E → EReal) (p : StrongDual ℝ E) :
    complexConjugate φ (StrongDual.extendRCLike (𝕜 := ℂ) p) =
      AnalysisBase.Convex.conjugate φ p := by
  unfold complexConjugate AnalysisBase.Convex.conjugate
  congr 1 with x
  have hre : (StrongDual.extendRCLike (𝕜 := ℂ) p x).re = p x :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) p x
  rw [hre]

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
  let e : StrongDual ℝ E ≃ (StrongDual ℂ E) :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := E)).toEquiv
  have he : ∀ p : StrongDual ℝ E, e p = StrongDual.extendRCLike (𝕜 := ℂ) p := fun _ => rfl
  calc
    complexConjugate (complexConjugate φ) (NormedSpace.inclusionInDoubleDual ℂ E x)
        = ⨆ f : StrongDual ℂ E, ((f x).re : EReal) - complexConjugate φ f := rfl
    _ = ⨆ p : StrongDual ℝ E, (((e p) x).re : EReal) - complexConjugate φ (e p) := by
        simpa using (e.iSup_comp
          (g := fun f : StrongDual ℂ E => ((f x).re : EReal) - complexConjugate φ f)).symm
    _ = ⨆ p : StrongDual ℝ E, (p x : EReal) - AnalysisBase.Convex.conjugate φ p := by
        congr 1 with p
        rw [he p, complexConjugate_extendRCLike]
        have hre : (StrongDual.extendRCLike (𝕜 := ℂ) p x).re = p x :=
          StrongDual.re_extendRCLike_apply (𝕜 := ℂ) p x
        rw [hre]
    _ = AnalysisBase.Convex.conjugate (AnalysisBase.Convex.conjugate φ)
          (NormedSpace.inclusionInDoubleDual ℝ E x) := rfl
    _ = φ x := AnalysisBase.Convex.fenchel_moreau φ hφ hc hl x

end AnalysisBase.FunctionalAnalysis
