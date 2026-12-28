/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Theorem 3.14, the Hopf formula

Open target for Theorem 3.14 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter3-HJ.tex`, lines 698–708, proof lines 710–776). The solution module
`PDEBase.HamiltonJacobi.HopfFormula` does not exist yet.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 3.14, the Hopf formula** (Tran, `thm: the Hopf formula`, `chapter3-HJ.tex`,
statement lines 698–708): let `H : ℝⁿ → ℝ` be Lipschitz and let `u₀` be convex and Lipschitz. If `u`
is Lipschitz on `ℝⁿ × [0, T]` for every `T > 0`, is a viscosity solution of
`u_t + H(Du) = 0` on `(0, T) × ℝⁿ` for every `T > 0`, and `u(0, ·) = u₀`, then for every `x` and
`T > 0`
`u(T, x) = sup_z (x · z - u₀*(z) - T H(z)) = sup_z inf_y (u₀(y) + (x - y) · z - T H(z))`.

Points of space-time are `(t, x)`. The Legendre transform `u₀*(z) = sup_y (y · z - u₀(y))` is
`+∞` for `z` outside the set `Z` where it is finite, so both suprema are taken over the `z ∈ Z`
only, as in the book's proof (line 712): `Z` is the set where `y ↦ y · z - u₀(y)` is bounded above.
On `Z` the inner infimum is a genuine infimum, `inf_y (u₀(y) + (x - y) · z) = x · z - u₀*(z)`, and
off `Z` it is `-∞`, so no real junk value occurs. Each supremum is stated as `IsLUB` of the set
of values, so that it exists and equals `u(T, x)`. The spatial gradient of a test function is a
continuous linear functional, as in `IsViscositySolution`, and `H` is applied to the vector it
represents, through `InnerProductSpace.toDual`.

The book also assumes `‖u₀‖_∞ ≤ C` (`con:g-Lip-Hopf formula`), which together with convexity forces
`u₀` to be constant; it is dropped here, which makes the statement stronger (see the misprint list
of Tran's book). -/
theorem hopf_formula {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} {CH : ℝ≥0} (hH : LipschitzWith CH H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hu₀_cvx : ConvexOn ℝ Set.univ u₀)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_lip : ∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T) :
    IsLUB {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = ⟪x, z⟫ - (⨆ y, (⟪y, z⟫ - u₀ y)) - T * H z} (u (T, x)) ∧
    IsLUB {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = (⨅ y, (u₀ y + ⟪x - y, z⟫)) - T * H z} (u (T, x)) := by
  sorry

end PDEBase.HamiltonJacobi

end
