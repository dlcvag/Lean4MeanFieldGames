/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the conjugate function on a complex normed space

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.FunctionalAnalysis.complexConjugate`: the conjugate function on
  `StrongDual ℂ E`, `φ*(f) = sup_{x ∈ E} {Re⟨f, x⟩ - φ(x)}` (Brezis 2011, Section 11.4, p. 363).
-/

namespace AnalysisBase.FunctionalAnalysis

/-- Fenchel conjugate of an extended-real function `φ : E → EReal` on a complex normed space `E`
(Brezis, Section 11.4, p. 363): `φ*(f) = sup_{x ∈ E} {Re⟨f, x⟩ - φ(x)}` for `f ∈ StrongDual ℂ E`. -/
noncomputable def complexConjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E → EReal) (f : StrongDual ℂ E) : EReal :=
  ⨆ x : E, ((f x).re : EReal) - φ x

end AnalysisBase.FunctionalAnalysis
