/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Second Adjoints and Invertibility of Banach-Space Adjoint Operators

Target statements for Friedman, *Foundations of Modern Analysis* (1982), Section 4.13:
Theorems 4.13.3 and 4.13.4.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Theorem 4.13.3** (printed p. 172): the second Banach adjoint `T**` extends `T`
along the canonical bidual embeddings, and when `X` is reflexive every element of `X**` comes from
a unique `x : X` with `T** Φ = κ_Y (T x)` and `Set.range T** = κ_Y '' Set.range T`. -/
theorem second_adjoint_extends {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
        StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
      (NormedSpace.inclusionInDoubleDual 𝕜 X) =
      (NormedSpace.inclusionInDoubleDual 𝕜 Y).comp T ∧
    (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
      (∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
        ∃! x : X, NormedSpace.inclusionInDoubleDual 𝕜 X x = Φ ∧
          ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
            StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) Φ =
            NormedSpace.inclusionInDoubleDual 𝕜 Y (T x)) ∧
      Set.range
        ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
          StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) =
        NormedSpace.inclusionInDoubleDual 𝕜 Y '' Set.range T) := by
  sorry

/-- **Friedman, Theorem 4.13.4** (printed p. 173): for a Banach space `X` and a normed space `Y`,
`T : X →L[𝕜] Y` has a bounded two-sided inverse if and only if its Banach adjoint `T.precomp 𝕜`
does, and the unique bounded two-sided inverse of `T.precomp 𝕜` is `S.precomp 𝕜`. -/
theorem bounded_inverse_iff_adjoint_bounded_inverse {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    ((∃ S : Y →L[𝕜] X,
        S.comp T = ContinuousLinearMap.id 𝕜 X ∧ T.comp S = ContinuousLinearMap.id 𝕜 Y) ↔
      ∃ R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y,
        R.comp (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
        (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).comp R =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) ∧
    ∀ (S : Y →L[𝕜] X) (R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y),
      S.comp T = ContinuousLinearMap.id 𝕜 X →
      T.comp S = ContinuousLinearMap.id 𝕜 Y →
      (R.comp (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
        (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).comp R =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) ↔
        R = (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
