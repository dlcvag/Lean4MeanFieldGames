/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Duality, Non-Separability, and Non-Reflexivity of Endpoint Sequence Spaces

Independent challenge statements for `AnalysisBase.Lp.SequenceSpaces`.
-/

open Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Brezis, Proposition 11.17.** The Banach space `ℓ^∞` of bounded real sequences is not
separable. -/
theorem not_separableSpace_lp_infty :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞) := by
  sorry

/-- **Brezis, Proposition 11.19.** The strong dual of `c₀` (`ZeroAtInftyContinuousMap ℕ ℝ`) is
linearly isometric to `ℓ¹` (`lp (fun _ : ℕ => ℝ) 1`) via the series pairing
`φ x = ∑' n, T φ n * x n`. -/
theorem c0_dual_is_l1 :
    ∃ T : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1,
      ∀ (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ))
        (x : ZeroAtInftyContinuousMap ℕ ℝ),
        φ x = ∑' n, T φ n * x n := by
  sorry

/-- **Brezis, Proposition 11.21.** None of the endpoint real sequence spaces `ℓ¹`, `ℓ^∞`, or `c₀`
is reflexive. -/
theorem endpoint_sequence_spaces_not_reflexive :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) 1)) ∧
      ¬ Function.Surjective
          (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) ∞)) ∧
      ¬ Function.Surjective
          (NormedSpace.inclusionInDoubleDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) := by
  sorry

end AnalysisBase.Lp
