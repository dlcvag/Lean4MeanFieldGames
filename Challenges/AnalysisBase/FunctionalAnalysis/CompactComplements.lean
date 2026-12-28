/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Compact Operators, Schauder's Theorem, and Fredholm Solvability

Target statements for Friedman, *Foundations of Modern Analysis* (1982), Chapter 5, Sections
5.1–5.2: Theorems 5.1.1, 5.1.4, 5.2.4, and 5.2.9.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Theorem 5.1.1** (printed p. 186): a compact continuous linear operator `T` between
normed spaces over `ℝ` or `ℂ` maps every weakly convergent sequence to a norm-convergent
sequence. -/
theorem tendsto_of_isCompactOperator_of_weakly_tendsto {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (hT : IsCompactOperator T) {x : ℕ → X} {x₀ : X}
    (hweak : ∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀))) :
    Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀)) := by
  sorry

/-- **Friedman, Theorem 5.1.4** (printed p. 187, Schauder's theorem): a continuous linear operator
from a normed space `X` to a Banach space `Y` over `ℝ` or `ℂ` is compact if and only if its Banach
adjoint `T.precomp 𝕜` is compact. -/
theorem isCompactOperator_iff_isCompactOperator_precomp {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔
      IsCompactOperator (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) := by
  sorry

/-- **Friedman, Theorem 5.2.4** (printed p. 190): for a compact operator `T` on a Banach space `X`
over `ℝ` or `ℂ` and `μ ≠ 0`, `range(μI - T) = ker(μI - T*)^⊥` and
`range(μI - T*) = ker(μI - T)^⊥`. -/
theorem range_smul_id_sub_eq_orthogonalBilin_ker {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    (μ • ContinuousLinearMap.id 𝕜 X - T).range =
      ((μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker).orthogonalBilin
          (topDualPairing 𝕜 X) ∧
    (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
      (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).range =
      ((μ • ContinuousLinearMap.id 𝕜 X - T).ker).orthogonalBilin
        (topDualPairing 𝕜 X).flip := by
  sorry

/-- **Friedman, Theorem 5.2.9** (printed p. 192): for a compact operator `T` on a Banach space `X`
over `ℝ` or `ℂ` and `μ ≠ 0`, `ker(μI - T)` and `ker(μI - T*)` are both finite-dimensional and have
equal `Module.finrank`. -/
theorem finiteDimensional_and_finrank_ker_smul_id_sub_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (μ • ContinuousLinearMap.id 𝕜 X - T).ker ∧
    FiniteDimensional 𝕜
      (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker ∧
    Module.finrank 𝕜 (μ • ContinuousLinearMap.id 𝕜 X - T).ker =
      Module.finrank 𝕜
        (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker := by
  sorry

end AnalysisBase.FunctionalAnalysis
