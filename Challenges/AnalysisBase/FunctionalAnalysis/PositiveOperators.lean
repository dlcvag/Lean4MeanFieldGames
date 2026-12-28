/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Positive Operators on a Hilbert Space

Independent challenge statements for `AnalysisBase.FunctionalAnalysis.PositiveOperators`.
-/

open scoped InnerProductSpace Topology
open Filter Polynomial

namespace AnalysisBase.FunctionalAnalysis

/-- Friedman, Lemma 6.6.1 (pp. 221–222): every bounded positive operator `A` on a Hilbert space
admits a sequence of real polynomials `p n` whose squares evaluated at `A` sum strongly to `A`. -/
theorem exists_real_polynomial_tendsto_sum_sq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : A.IsPositive) :
    ∃ p : ℕ → ℝ[X], ∀ x : H,
      Tendsto (fun N => ∑ n ∈ Finset.range N, (aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2) x)
        atTop (𝓝 (A x)) := by
  sorry

/-- Friedman, Corollary 6.6.2 (p. 222): the product of two commuting bounded positive operators on
a Hilbert space is positive. -/
theorem isPositive_mul_of_commute {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A B : H →L[𝕜] H}
    (hA : A.IsPositive) (hB : B.IsPositive) (hAB : Commute A B) :
    (A * B).IsPositive := by
  sorry

/-- Friedman, Corollary 6.6.3 (p. 223), Vigier's theorem: a monotone-increasing sequence of pairwise
commuting bounded self-adjoint operators bounded above by a commuting self-adjoint operator `B`
converges strongly to a bounded self-adjoint operator `L`. -/
theorem exists_isSelfAdjoint_tendsto_of_monotone_commute {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : ℕ → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hA : ∀ n, IsSelfAdjoint (A n)) (hmono : Monotone A)
    (hAA : ∀ m n, Commute (A m) (A n)) (hB : IsSelfAdjoint B)
    (hBA : ∀ n, Commute B (A n)) (hAB : ∀ n, A n ≤ B) :
    ∃ L : H →L[𝕜] H, IsSelfAdjoint L ∧ ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 (L x)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
