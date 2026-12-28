/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Strict
import PDEBase.HamiltonJacobi.AubrySet.Example
import PDEBase.HamiltonJacobi.AubrySet.Compact
import PDEBase.HamiltonJacobi.AubrySet.StrictOff
import PDEBase.HamiltonJacobi.AubrySet.Comparison
import PDEBase.HamiltonJacobi.AubrySet.Representation

/-!
# The projected Aubry set from the PDE side

Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, the
subsection "The PDE viewpoint" and the representation formula after it (`chapter-weakkam.tex`,
lines 1463–1780): Theorem 7.31, Proposition 7.33, Theorem 7.35, Example 7.36, Propositions 7.37
and 7.38, and Theorems 7.39 and 7.40. Solution of the targets of
`Challenges.PDEBase.HamiltonJacobi.AubrySet`.

As Remark 7.34 allows, `H` is any continuous Hamiltonian, `ℤⁿ`-periodic in `x`, coercive
uniformly in `x` (`IsPeriodicCoerciveHamiltonian`) and convex in `p`, in place of the book's
standing assumption `eq: H weak KAM`. The book's level `H̄(0)` is a number `c` at which the cell
problem at `0` has a continuous periodic solution (`IsCellConstant H 0 c`), which forces
`c = H̄(0)`. Functions on `𝕋ⁿ` are `ℤⁿ`-periodic functions on `ℝⁿ`, and subsets of `𝕋ⁿ` are
given by their lifts.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains


/-- **Theorem 7.31** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: properties of metric problem in T^n`, `chapter-weakkam.tex`, lines 1487–1505): for `H`
periodic, coercive and convex in `p`, and `c = H̄(0)`,
(i) for each `y`, `x ↦ S(x, y)` is Lipschitz and periodic, vanishes at `y`, is a viscosity
solution of `H(x, Du) = c` off the lattice `y + ℤⁿ` (the lift of `𝕋ⁿ \ {y}`), and is the
largest Lipschitz periodic subsolution there that vanishes at `y`; and
(ii) `S(x, z) ≤ S(x, y) + S(y, z)`. -/
theorem periodicMetricSubsolution_properties {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) :
    (∀ y : EuclideanSpace ℝ (Fin n),
      ((∃ K : NNReal, LipschitzWith K (fun x => periodicMetricSubsolution H c x y)) ∧
        IsPeriodic (fun x => periodicMetricSubsolution H c x y)) ∧
      periodicMetricSubsolution H c y y = 0 ∧
      IsStaticViscositySolution
        {x | ∀ k : Fin n → ℤ, x ≠ y + WithLp.toLp 2 (fun i => (k i : ℝ))}
        (fun x _ p => H x p - c) (fun x => periodicMetricSubsolution H c x y) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, (∃ K : NNReal, LipschitzWith K w) → IsPeriodic w →
        IsStaticViscositySubsolution
          {x | ∀ k : Fin n → ℤ, x ≠ y + WithLp.toLp 2 (fun i => (k i : ℝ))}
          (fun x _ p => H x p - c) w →
        w y = 0 → ∀ x, w x ≤ periodicMetricSubsolution H c x y) ∧
    ∀ x y z : EuclideanSpace ℝ (Fin n),
      periodicMetricSubsolution H c x z ≤
        periodicMetricSubsolution H c x y + periodicMetricSubsolution H c y z := by
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  refine ⟨fun y => ⟨⟨⟨L, periodicMetricSubsolution_lipschitzWith hH hne hL y⟩,
    periodicMetricSubsolution_isPeriodic c y⟩, periodicMetricSubsolution_self hne y,
    ⟨?_, periodicMetricSubsolution_isStaticViscositySupersolution hH hne y⟩, ?_⟩,
    periodicMetricSubsolution_triangle hH hne⟩
  · have hglobal := periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL y
    exact (isStaticViscositySubsolution_iff_of_isOpen (isOpen_offLattice y)).2
      fun x _ p hp => hglobal.le_zero (mem_univ x) hp
  · intro w hw_lip hw_per hw_sub hwy x
    exact le_periodicMetricSubsolution_of_offLattice hH hconv hne hw_lip hw_per hw_sub hwy x

/-- **Proposition 7.33** (Tran, label `prop: Aubry set not empty`, `chapter-weakkam.tex`,
lines 1522–1525), in the generality of Remark 7.34 (lines 1576–1584): for `H` periodic,
coercive and convex in `p`, and `c = H̄(0)`, the projected Aubry set is nonempty. -/
theorem projectedAubrySet_nonempty {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) :
    (projectedAubrySet H c).Nonempty := by
  exact projectedAubrySet_nonempty_aux hH hconv hc

/-- **Theorem 7.35** (Tran, label `thm: Aubry set compact`, `chapter-weakkam.tex`,
lines 1587–1590): for `H` periodic, coercive and convex in `p`, and `c = H̄(0)`, the projected
Aubry set is a nonempty compact subset of `𝕋ⁿ`. In the lift: the set is nonempty, it is the full
preimage of its image in `𝕋ⁿ` under the quotient map, and that image is compact. -/
theorem projectedAubrySet_nonempty_compact {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) :
    (projectedAubrySet H c).Nonempty ∧
      torusQuotient n ⁻¹' (torusQuotient n '' projectedAubrySet H c) = projectedAubrySet H c ∧
      IsCompact (torusQuotient n '' projectedAubrySet H c) := by
  exact projectedAubrySet_nonempty_compact_aux hH hconv hc

/-- **Example 7.36** (Tran, `chapter-weakkam.tex`, lines 1619–1635): for `V` continuous,
`ℤⁿ`-periodic, nonnegative and vanishing somewhere (`min V = 0`), and `H(x, p) = |p| - V(x)`,
the constant of the cell problem at `0` is `H̄(0) = 0`, and the projected Aubry set is the zero
set of `V`. -/
theorem projectedAubrySet_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : Continuous V) (hV_per : IsPeriodic V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_zero : ∃ x, V x = 0) :
    IsCellConstant (fun x p => ‖p‖ - V x) 0 0 ∧
      projectedAubrySet (fun x p => ‖p‖ - V x) 0 = {y | V y = 0} := by
  exact ⟨isCellConstant_norm_sub hV_cont hV_per hV_nonneg hV_zero,
    projectedAubrySet_norm_sub_eq hV_cont hV_per hV_nonneg hV_zero⟩

/-- **Proposition 7.37** (Tran, label `prop: another characterization of Aubry`,
`chapter-weakkam.tex`, lines 1640–1643): for `H` periodic, coercive and convex in `p`, and
`c = H̄(0)`, a point `y` is outside the projected Aubry set if and only if some Lipschitz
periodic subsolution `w` of `H(x, Dw) = c` is strict at `y`: there is `q ∈ D⁻w(y)` with
`H(y, q) < c`. -/
theorem not_mem_projectedAubrySet_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) (y : EuclideanSpace ℝ (Fin n)) :
    y ∉ projectedAubrySet H c ↔ ∃ w ∈ periodicLipschitzSubsolutions H c,
      ∃ q ∈ frechetSubdiffWithin Set.univ w y, H y q < c := by
  have _ := hconv
  exact not_mem_projectedAubrySet_iff_aux hH hc y

/-- **Proposition 7.38** (Tran, label `prop: strict subsolution outside Aubry`,
`chapter-weakkam.tex`, lines 1662–1669): for `H` periodic, coercive and convex in `p`, and
`c = H̄(0)`, there is one Lipschitz periodic subsolution `w` of `H(x, Dw) = c` that is strict
off the projected Aubry set: for every open `U ⊂⊂ 𝕋ⁿ \ 𝒜` there is `ε_U > 0` with
`H(x, Dw) ≤ c - ε_U` in `U`. In the lift, `U` is an open bounded subset of `ℝⁿ` whose closure
does not meet the projected Aubry set. -/
theorem exists_strict_subsolution_off_aubry {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) :
    ∃ w ∈ periodicLipschitzSubsolutions H c, ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
      Bornology.IsBounded U → Disjoint (closure U) (projectedAubrySet H c) →
        ∃ εU : ℝ, 0 < εU ∧ IsStaticViscositySubsolution U (fun x _ p => H x p - (c - εU)) w := by
  exact exists_strict_subsolution_off_aubry_aux hH hconv hc

/-- **Theorem 7.39** (Tran, label `thm: CP with Aubry set`, `chapter-weakkam.tex`,
lines 1697–1702): for `H` periodic, coercive and convex in `p`, and `c = H̄(0)`, let `u₁` be a
Lipschitz periodic subsolution and `u₂` a Lipschitz periodic supersolution of `H(x, Du) = c`.
If `u₁ ≤ u₂` on the projected Aubry set, then `u₁ ≤ u₂` everywhere. -/
theorem le_of_le_on_projectedAubrySet {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} (hc : IsCellConstant H 0 c) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : u₁ ∈ periodicLipschitzSubsolutions H c)
    (h₂ : (∃ K : NNReal, LipschitzWith K u₂) ∧ IsPeriodic u₂ ∧
      IsStaticViscositySupersolution Set.univ (fun x _ p => H x p - c) u₂)
    (hle : ∀ y ∈ projectedAubrySet H c, u₁ y ≤ u₂ y) :
    ∀ x, u₁ x ≤ u₂ x :=
  le_of_le_on_projectedAubrySet_aux hH hconv hc h₁ h₂ hle

/-- **Theorem 7.40** (Tran, label `thm: rep formula based on Aubry set`, `chapter-weakkam.tex`,
lines 1737–1743): for `H` periodic, coercive and convex in `p`, and `u` a continuous periodic
solution of the cell problem `H(x, Du) = c` (so `c = H̄(0)`), for every `x`,
`u(x) = min_{y ∈ 𝒜} (u(y) + S(x, y))`: the value `u(x)` is attained at a point of the projected
Aubry set and is a lower bound for `u(y) + S(x, y)` over it. -/
theorem isLeast_aubry_representation {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u ∧ IsPeriodic u ∧ IsCellSolution H 0 c u) (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast ((fun y => u y + periodicMetricSubsolution H c x y) '' projectedAubrySet H c)
      (u x) :=
  isLeast_aubry_representation_aux hH hconv hu x

end PDEBase.HamiltonJacobi

end
