/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The signed Riesz–Markov–Kakutani theorem on a compact Hausdorff space

Independent contracts for stage 4a of `docs/DUAL_PAIR_PLAN.md`, after Folland,
*Real Analysis*, Theorem 7.17 (`FollandRealAnalysis`), specialized to a compact Hausdorff
space. A finite signed measure is regular when its total variation is.
-/

open MeasureTheory Set

namespace AnalysisBase.FunctionalAnalysis

/-- Every continuous real linear functional on `C(K, ℝ)`, for a compact Hausdorff space `K`, is
integration against a unique finite signed Borel measure with regular total variation. -/
theorem signed_riesz_markov_kakutani {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃! ν : SignedMeasure K, ν.totalVariation.Regular ∧
      ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν := by
  sorry

/-- The norm of such a functional is the total variation mass of its representing measure. -/
theorem signed_riesz_markov_kakutani_norm {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ))
    (ν : SignedMeasure K) (hreg : ν.totalVariation.Regular)
    (hν : ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν) :
    ‖ℓ‖ = ν.totalVariation.real univ := by
  sorry

end AnalysisBase.FunctionalAnalysis
