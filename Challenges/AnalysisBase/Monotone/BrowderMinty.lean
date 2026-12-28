/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: the Browder–Minty theorem, strict monotonicity, and strong monotonicity
-/

open scoped RealInnerProductSpace NNReal

namespace AnalysisBase.Monotone

/-- **Browder–Minty surjectivity theorem.** On a reflexive real normed space `X`, an operator
`A : X → StrongDual ℝ X` that is monotone, hemicontinuous, and coercive on `Set.univ` is
surjective. -/
theorem browder_minty_surjective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator Set.univ A)
    (hhemi : IsHemicontinuousOperator Set.univ A)
    (hcoer : IsCoerciveOperator Set.univ A) :
    Function.Surjective A := by
  sorry

/-- **Strict monotonicity implies injectivity.** If `A : X → StrongDual ℝ X` satisfies
`0 < (A u - A v) (u - v)` for all `u ≠ v`, then `A` is injective. -/
theorem strictly_monotone_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → StrongDual ℝ X}
    (hstrict : ∀ u v : X, u ≠ v → 0 < (A u - A v) (u - v)) :
    Function.Injective A := by
  sorry

/-- **Strong monotonicity on a Hilbert space.** A strongly monotone, Lipschitz operator `A : H → H`
on a complete real inner product space is a bijection whose inverse is Lipschitz with constant
`c⁻¹`. -/
theorem strongly_monotone_inverse_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → H} {c L : ℝ≥0}
    (hc : 0 < c) (hstrong : ∀ u v : H, (c : ℝ) * ‖u - v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫)
    (hlip : LipschitzWith L A) :
    Function.Bijective A ∧
      ∃ B : H → H, Function.LeftInverse B A ∧ Function.RightInverse B A ∧
        LipschitzWith c⁻¹ B := by
  sorry

end AnalysisBase.Monotone
