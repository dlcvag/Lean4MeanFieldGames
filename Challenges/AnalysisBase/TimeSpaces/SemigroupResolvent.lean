/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.TimeSpaces.Semigroup

/-!
# Challenge: Resolvent operators of closed operators and of semigroup generators

Targets for `AnalysisBase.TimeSpaces.SemigroupGenerator` about the bounded resolvent operator
`unboundedResolvent A l = R_l` of a closed unbounded operator `A` (Evans, Section 7.4, Theorem 3,
printed p. 438): the resolvent identity with commutativity, and the Laplace transform
representation for the generator of a contraction semigroup.
-/

namespace AnalysisBase.TimeSpaces

open Filter MeasureTheory Set Topology

/-- **Resolvent identity and commutativity** (Evans, `evansPartialDifferentialEquations2010`,
Section 7.4, Theorem 3(i), equations (12)–(13), printed p. 438). For any closed linear operator
`A : X →ₗ.[ℝ] X` on a real Banach space `X` and `l, m ∈ unboundedResolventSet A`:
1. `R_l - R_m = (m - l) • (R_l ∘ R_m)` (resolvent identity).
2. `R_l ∘ R_m = R_m ∘ R_l`.

Where Lean differs from the source: stated directly for any closed unbounded operator `A` on `X` as
introduced in Evans §7.4.1c (p. 437), which specializes immediately to `semigroupGenerator S`. -/
theorem unboundedResolvent_sub_and_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {l m : ℝ}
    (hl : l ∈ unboundedResolventSet A) (hm : m ∈ unboundedResolventSet A) :
    unboundedResolvent A l - unboundedResolvent A m =
      (m - l) • (unboundedResolvent A l).comp (unboundedResolvent A m) ∧
    (unboundedResolvent A l).comp (unboundedResolvent A m) =
      (unboundedResolvent A m).comp (unboundedResolvent A l) := by
  sorry

/-- **Laplace transform representation and norm bound of the generator's resolvent** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 3(ii), equation (14), printed p. 438).
Let `S` be a contraction semigroup on a real Banach space `X` with generator
`A = semigroupGenerator S`, and let `l > 0`. Then:
1. `l ∈ unboundedResolventSet A`.
2. For every `u : X`, `t ↦ exp (-l * t) • S t u` is Bochner integrable on `(0, ∞)`.
3. For every `u : X`, `R_l u = ∫ t in Ioi 0, exp (-l * t) • S t u`.
4. `‖R_l‖ ≤ l⁻¹`.

Where Lean differs from the source: Bochner integrability `IntegrableOn ... (Ioi 0)` is stated
explicitly alongside equation (14) (matching Step 2 of Evans's proof on p. 438) so that the Bochner
integral never takes its junk value `0`. -/
theorem semigroupGenerator_unboundedResolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
    (hS : IsContractionSemigroup S) {l : ℝ} (hl : 0 < l) :
    l ∈ unboundedResolventSet (semigroupGenerator S) ∧
    (∀ u : X, IntegrableOn (fun t : ℝ => Real.exp (-l * t) • S t u) (Ioi 0)) ∧
    (∀ u : X,
      unboundedResolvent (semigroupGenerator S) l u =
        ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • S t u) ∧
    ‖unboundedResolvent (semigroupGenerator S) l‖ ≤ l⁻¹ := by
  sorry

end AnalysisBase.TimeSpaces
