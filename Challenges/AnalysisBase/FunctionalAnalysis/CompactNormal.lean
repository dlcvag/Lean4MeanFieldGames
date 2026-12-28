/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Hilbert basis of eigenvectors for a compact normal operator

Every compact normal operator on a separable complex Hilbert space admits a countable Hilbert basis
composed of eigenvectors (Brezis, Proposition 11.36).
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

universe u

namespace AnalysisBase.FunctionalAnalysis

section CompactNormal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral decomposition of a compact normal operator.** On a separable complex Hilbert space
`H`, every compact operator `T` satisfying `adjoint T * T = T * adjoint T` admits a countable
Hilbert basis of eigenvectors (Brezis, Proposition 11.36). -/
theorem exists_countable_hilbertBasis_eigenvectors [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) (hn : adjoint T * T = T * adjoint T) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H),
      ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  sorry

end CompactNormal

end AnalysisBase.FunctionalAnalysis
