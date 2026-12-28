/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.EnergyUniqueness

/-!
# Challenge: Energy and backwards uniqueness for the heat equation on the torus

Targets for `PDEBase.Parabolic.EnergyUniquenessTorus`: one-dimensional unit-torus analogues
of Evans, §2.3.4, Theorems 10 and 11 (printed pp. 63-65). The unit torus is represented by
real-valued, one-periodic lifts, and the solution class is checked on the cell `[0, 1]`.
-/

open Set
open PDEBase.Parabolic.EnergyUniqueness

namespace PDEBase.Parabolic.EnergyUniquenessTorus

/-- The one-dimensional unit-torus analogue of Evans, §2.3.4, Theorem 10 (printed p. 63).
Two periodic classical solutions with the same forcing and initial values coincide at every
time and spatial representative. Periodicity of values and first derivatives replaces the
Dirichlet data. This is an at-most-one assertion. -/
theorem uniqueness {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (u v : ClassicalSolution 0 1 T f)
    (hu : ∀ t ∈ Icc 0 T,
      Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
    (hv : ∀ t ∈ Icc 0 T,
      Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
    (hinitial : ∀ x ∈ Icc 0 1, u.value 0 x = v.value 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u.value t x = v.value t x := by
  sorry

/-- The one-dimensional unit-torus analogue of Evans, §2.3.4, Theorem 11 (printed pp. 64-65).
Two homogeneous heat solutions with equal terminal values and periodic values and first
spatial derivatives coincide at all earlier times. -/
theorem backwards_uniqueness {T : ℝ} (hT : 0 < T)
    (u v : ClassicalSolution 0 1 T (fun _ _ => 0))
    (hu : ∀ t ∈ Icc 0 T,
      Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)
    (hv : ∀ t ∈ Icc 0 T,
      Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)
    (hterminal : ∀ x ∈ Icc 0 1, u.value T x = v.value T x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u.value t x = v.value t x := by
  sorry

end PDEBase.Parabolic.EnergyUniquenessTorus
