/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.EnergyUniqueness

/-!
# Challenge: Energy and backwards uniqueness for the heat equation on an interval

Targets for `PDEBase.Parabolic.EnergyUniqueness` (Evans, §2.3.4, Theorems 10 and 11,
printed pp. 63-65), in the setting of a bounded one-dimensional interval, for classical
solutions in Evans's class `C²₁` up to the boundary.
-/

open Set

namespace PDEBase.Parabolic.EnergyUniqueness

/-- Evans, §2.3.4, Theorem 10 (printed p. 63), in the narrower setting of a bounded
one-dimensional interval, for solutions in Evans's class `C²₁` up to the boundary. Two
solutions with the same forcing and initial and lateral Dirichlet data agree on the closed
cylinder. This is an at-most-one assertion, as established by the source's energy proof; it
asserts no existence for arbitrary data. Equality of the two traces replaces naming a common
boundary function. -/
theorem uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} (u v : ClassicalSolution a b T f)
    (hinitial : ∀ x ∈ Icc a b, u.value 0 x = v.value 0 x)
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t a = v.value t a ∧ u.value t b = v.value t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = v.value t x := by
  sorry

/-- Evans, §2.3.4, Theorem 11 (printed pp. 64-65), in the narrower setting of a bounded
one-dimensional interval, for solutions in the class `C²₁` up to its boundary, which is
larger than the source's `C²`. Equal terminal and lateral Dirichlet values determine all
earlier values. -/
theorem backwards_uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u v : ClassicalSolution a b T (fun _ _ => 0))
    (hterminal : ∀ x ∈ Icc a b, u.value T x = v.value T x)
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t a = v.value t a ∧ u.value t b = v.value t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = v.value t x := by
  sorry

end PDEBase.Parabolic.EnergyUniqueness
