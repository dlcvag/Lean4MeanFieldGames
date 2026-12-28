/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: continuity, large-time average and convexity of the almost periodic `H̄`

Open targets for Theorem 5.15, Theorem 5.17, Theorem 5.18, Corollary 5.19, Theorem 5.20 and
Corollary 5.21 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-almostperiodic.tex`, lines 587–745). The solution module
`PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties` does not exist yet.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped NNReal

namespace PDEBase.HamiltonJacobi

/-- **Theorem 5.15** (Tran, `thm: AP  H bar continuous`, `chapter-almostperiodic.tex`, statement
lines 587–591, proof lines 593–613): under the standing assumptions of Chapter 5, the almost
periodic effective Hamiltonian `H̄` is continuous on `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) :
    Continuous (almostPeriodicEffectiveHamiltonian hH) := by
  sorry

/-- **Theorem 5.17, large-time average** (Tran, `thm:AP H bar large time average`,
`chapter-almostperiodic.tex`, lines 632–647; the proof is left to the reader, lines 649–650).
Under the standing assumptions of Chapter 5, fix `p ∈ ℝⁿ` and let `w` be a viscosity solution of
`w_t + H(y, p + Dw) = 0` on `(0, ∞) × ℝⁿ` with `w(0, ·) = 0`, continuous and bounded on
`[0, T] × ℝⁿ` for every `T`. Then `w(t, y) / t → -H̄(p)` as `t → ∞`, uniformly in `y ∈ ℝⁿ`.

Points of space-time are `(t, y)`. The spatial gradient of a test function is a continuous linear
functional, as in `IsViscositySolution`, and `H` is applied to the vector it represents, through
`InnerProductSpace.toDual`. The book says "the unique viscosity solution"; the statement holds for
every solution in the class above, which contains it. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0) :
    TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
      (fun _ => -almostPeriodicEffectiveHamiltonian hH p) atTop := by
  sorry

/-- **Theorem 5.18, the inf-sup formula** (Tran, `thm: AP inf-sup formula`,
`chapter-almostperiodic.tex`, statement lines 658–665, proof lines 669–717): under the standing
assumptions of Chapter 5, if `p ↦ H(y, p)` is convex for every `y`, then `H̄(p)` is the infimum,
over `φ ∈ C¹(ℝⁿ) ∩ BUC(ℝⁿ)`, of `sup_y H(y, p + Dφ(y))`.

The formula is stated with `IsGLB` on the set of levels `c` with `H(y, p + Dφ(y)) ≤ c` for every
`y`, so that neither the supremum nor the infimum can be a junk value. The infimum need not be
attained. `Dφ` is `gradient φ`, which is the true gradient since `φ` is `C¹`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧
      Bornology.IsBounded (Set.range φ) ∧ UniformContinuous φ ∧
      ∀ y, H y (p + gradient φ y) ≤ c} (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Corollary 5.19** (Tran, `coro: formula AP H bar a.e.`, `chapter-almostperiodic.tex`,
lines 720–728): under the standing assumptions of Chapter 5, if `p ↦ H(y, p)` is convex for every
`y`, then `H̄(p)` is the infimum of the levels `c` for which some bounded Lipschitz `v` satisfies
`H(y, p + Dv(y)) ≤ c` for almost every `y ∈ ℝⁿ`.

Stated with `IsGLB`. A Lipschitz function is uniformly continuous, so "`Lip ∩ BUC`" is "bounded
and Lipschitz". `Dv` is `gradient v`, which is the true gradient almost everywhere by Rademacher's
theorem; where `v` is not differentiable Mathlib's `gradient` is `0`, a null set that the
"almost every" ignores. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, (∃ K : ℝ≥0, LipschitzWith K v) ∧
      Bornology.IsBounded (Set.range v) ∧
      ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 5.20, convexity of `H̄`** (Tran, `thm: AP H bar convex`,
`chapter-almostperiodic.tex`, lines 733–737): under the standing assumptions of Chapter 5, if
`p ↦ H(y, p)` is convex for every `y`, then the almost periodic effective Hamiltonian is convex
on `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ConvexOn ℝ Set.univ (almostPeriodicEffectiveHamiltonian hH) := by
  sorry

/-- **Corollary 5.21, evenness of `H̄`** (Tran, `coro: AP H bar even`,
`chapter-almostperiodic.tex`, lines 741–745): under the standing assumptions of Chapter 5, if
`p ↦ H(y, p)` is convex and even for every `y`, then `H̄(-p) = H̄(p)` for every `p`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (heven : ∀ y p, H y (-p) = H y p) (p : EuclideanSpace ℝ (Fin n)) :
    almostPeriodicEffectiveHamiltonian hH (-p) = almostPeriodicEffectiveHamiltonian hH p := by
  sorry

end PDEBase.HamiltonJacobi
