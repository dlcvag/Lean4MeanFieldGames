/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.TimeSpaces.Semigroup

/-!
# Challenge: Contraction semigroups and their generators

Targets for `AnalysisBase.TimeSpaces.ContractionSemigroup` and
`AnalysisBase.TimeSpaces.SemigroupGenerator`: the differential properties of a contraction
semigroup on the domain of its generator, and density of the domain and closedness of the
generator.
-/

namespace AnalysisBase.TimeSpaces

open Filter Set Topology

/-- **Differential properties of contraction semigroups** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 1, printed p. 435). Let `S` be a
contraction semigroup on `X` with generator `A = semigroupGenerator S`, and let `u ∈ D(A)`. Then:
1. For every `t ≥ 0`, `S t u ∈ D(A)` and `A (S t u) = S t (A u)` (assertions (i) and (ii)).
2. For every `t > 0`, `s ↦ S s u` is two-sided differentiable at `t` with derivative `A (S t u)`
   (assertions (iii) and (iv)).

Where Lean differs from the source: assertions (iii) and (iv) are combined using Mathlib's
`HasDerivAt (fun s => S s u) (A ⟨S t u, ht⟩) t`, which asserts both differentiability at `t > 0`
and the value of the derivative without relying on `deriv`'s junk value `0`. Completeness of `X` is
not used in the proof and is omitted, strictly generalizing the Banach-space statement. -/
theorem contractionSemigroup_differential_properties {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : ℝ → X →L[ℝ] X} (hS : IsContractionSemigroup S)
    (u : (semigroupGenerator S).domain) :
    (∀ t : ℝ, 0 ≤ t →
      ∃ ht : S t (u : X) ∈ (semigroupGenerator S).domain,
        semigroupGenerator S ⟨S t (u : X), ht⟩ = S t (semigroupGenerator S u)) ∧
    (∀ t : ℝ, 0 < t →
      ∃ ht : S t (u : X) ∈ (semigroupGenerator S).domain,
        HasDerivAt (fun s => S s (u : X)) (semigroupGenerator S ⟨S t (u : X), ht⟩) t) := by
  sorry

/-- **Generator of a contraction semigroup is densely defined and closed** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 2, printed p. 436). For any
contraction semigroup `S` on a real Banach space `X` with generator `A = semigroupGenerator S`:
1. The domain `D(A)` is dense in `X` (`Dense ((semigroupGenerator S).domain : Set X)`).
2. `A` is a closed unbounded operator (`(semigroupGenerator S).IsClosed`).

Where Lean differs from the source: Evans's Remark on p. 436 states closedness sequentially
(`u_k → u` and `A u_k → v` imply `u ∈ D(A)` and `v = A u`); in the metric space `X × X`,
sequential closedness of `A.graph` coincides with Mathlib's topological `LinearPMap.IsClosed`. -/
theorem semigroupGenerator_dense_and_isClosed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
    (hS : IsContractionSemigroup S) :
    Dense ((semigroupGenerator S).domain : Set X) ∧ (semigroupGenerator S).IsClosed := by
  sorry

end AnalysisBase.TimeSpaces
