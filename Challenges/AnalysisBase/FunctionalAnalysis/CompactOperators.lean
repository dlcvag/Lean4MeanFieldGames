/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Compact Operators, the Fredholm Alternative, and the Spectrum of Compact Operators

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Theorems 6.4, 6.6, and 6.8.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Theorem 6.4 (Schauder).** A continuous linear operator `T : E →L[ℝ] F` between real
Banach spaces is compact if and only if its Banach adjoint `T.precomp ℝ` is compact. -/
theorem schauder_compact_adjoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    IsCompactOperator T ↔
      IsCompactOperator (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  sorry

/-- **Brezis, Theorem 6.6 (Fredholm alternative).** For a compact operator `T : E →L[ℝ] E` on a
real Banach space `E`, `ker(I - T)` is finite-dimensional, `range(I - T)` is closed and equals
`ker(I - T')^⊥`, `I - T` is injective iff surjective, and
`finrank ker(I - T) = finrank ker(I - T')`. -/
theorem fredholm_alternative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (ContinuousLinearMap.id ℝ E - T).ker ∧
    IsClosed ((ContinuousLinearMap.id ℝ E - T).range : Set E) ∧
    (ContinuousLinearMap.id ℝ E - T).range =
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
        (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker).orthogonalBilin
          (topDualPairing ℝ E) ∧
    (Function.Injective (ContinuousLinearMap.id ℝ E - T) ↔
      Function.Surjective (ContinuousLinearMap.id ℝ E - T)) ∧
    Module.finrank ℝ (ContinuousLinearMap.id ℝ E - T).ker =
      Module.finrank ℝ
        (ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
          (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker := by
  sorry

/-- **Brezis, Theorem 6.8.** Spectral structure of a compact operator `T : E →L[ℝ] E` on an
infinite-dimensional real Banach space `E`. -/
theorem compact_operator_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] E)
    (hT : IsCompactOperator T) :
    0 ∈ spectrum ℝ T ∧
    spectrum ℝ T \ {0} = {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℝ E) μ} \ {0} ∧
    ((spectrum ℝ T \ {0}).Finite ∨
      ∃ u : ℕ → ℝ, Function.Injective u ∧ Set.range u = spectrum ℝ T \ {0} ∧
        Filter.Tendsto u Filter.atTop (nhds 0)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
