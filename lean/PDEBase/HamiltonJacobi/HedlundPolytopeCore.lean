/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex

/-!
# The analytic core of the Hedlund polytope construction

This file formalizes Step 2 of the proof of Theorem 8.7 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter-furtherconvex.tex`, lines 517–639), in an abstract
form: the geometry that builds `a` is in `HedlundPolytopeBuild.lean`.

Let `q i` (`i` in a finite nonempty index type) be nonzero vectors, each with an integer multiple in
`ℤⁿ`, and let `a > 0` be a smooth periodic function with

* (line) `a ≤ 1 / ‖q i‖` along a line `y₀ i + ℝ q i` for every `i`,
* (up) for every `p` a `C¹` periodic `φ` with `‖p + Dφ(y)‖ ≤ M(p) a(y)` for all `y`, where
  `M(p) = max_i |p · q i|`.

Then `H(y, p) = ‖p‖ / a(y)` satisfies the standing assumptions of Chapter 4 and `H̄ = M`. The
upper bound is the inf-max formula (Theorem 4.13); the lower bound is the book's argument along the
line, with a smooth almost-optimal `φ` in place of the `C¹` corrector, so no mollification is
needed.

## Main declarations

* `PDEBase.HamiltonJacobi.HedlundPolytope.effectiveHamiltonian_eq_of_hedlund`
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi.HedlundPolytope

open AnalysisBase.Domains

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The integer vector `k` as a point of `ℝⁿ`. -/
abbrev latticePoint {n : ℕ} (k : Fin n → ℤ) : E n := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- `M(p) = max_i |p · q i|`, the support function of the symmetrized family `{±q i}`. -/
def supportFn {n : ℕ} {ι : Type*} [Fintype ι] (q : ι → E n) (p : E n) : ℝ :=
  ⨆ i, |⟪p, q i⟫|

lemma abs_inner_le_supportFn {n : ℕ} {ι : Type*} [Fintype ι] (q : ι → E n) (p : E n) (i : ι) :
    |⟪p, q i⟫| ≤ supportFn q p :=
  le_ciSup (f := fun i => |⟪p, q i⟫|) (Set.finite_range _).bddAbove i

lemma supportFn_nonneg {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → E n) (p : E n) :
    0 ≤ supportFn q p :=
  (abs_nonneg _).trans (abs_inner_le_supportFn q p (Classical.arbitrary ι))

/-- The Hamiltonian `‖p‖ / a(y)` is periodic and coercive when `a` is positive, continuous,
periodic and bounded above. -/
lemma isPeriodicCoercive_norm_div {n : ℕ} {a : E n → ℝ} (ha : Continuous a)
    (hper : IsPeriodic a) (hpos : ∀ y, 0 < a y) {A : ℝ} (hA : ∀ y, a y ≤ A) :
    IsPeriodicCoerciveHamiltonian (fun (y p : E n) => ‖p‖ / a y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (continuous_snd.norm).div (ha.comp continuous_fst) fun x => (hpos _).ne'
  · intro k y p
    simp only [hper k y]
  · intro M
    refine ⟨A * max M 0, fun y p hp => ?_⟩
    have hApos : 0 < A := (hpos 0).trans_le (hA 0)
    rw [le_div_iff₀ (hpos y)]
    have h1 : max M 0 ≤ ‖p‖ / A := by rw [le_div_iff₀ hApos]; linarith
    calc M * a y ≤ max M 0 * A := by
          have := hpos y
          have := hA y
          nlinarith [le_max_left M 0, le_max_right M 0]
      _ ≤ ‖p‖ := by rw [le_div_iff₀ hApos] at h1; exact h1
      _ ≤ ‖p‖ := le_rfl

/-- The lower bound along one line (the end of Step 2 of the book's proof): if a `C¹` periodic `φ`
satisfies `‖p + Dφ(y)‖ ≤ c a(y)` for all `y`, `a ≤ 1/‖q‖` along the line `y₀ + ℝ q`, and `N q`
is a lattice point, then `|p · q| ≤ c`. The function `u(y) = p · y + φ(y)` changes by
`N p · q` along the segment from `y₀` to `y₀ + N q`, and its derivative there is at most `c`
in absolute value. -/
lemma abs_inner_le_of_line {n : ℕ} {a : E n → ℝ} (hpos : ∀ y, 0 < a y) {p q y₀ : E n}
    (hq : q ≠ 0) (hline : ∀ t : ℝ, a (y₀ + t • q) ≤ 1 / ‖q‖) {N : ℕ} (hN : 0 < N)
    {k : Fin n → ℤ} (hk : (N : ℝ) • q = latticePoint k) {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφp : IsPeriodic φ) {c : ℝ} (hc : ∀ y, ‖p + gradient φ y‖ ≤ c * a y) : |⟪p, q⟫| ≤ c := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hc0 : 0 ≤ c := by
    have h := (norm_nonneg _).trans (hc 0)
    exact nonneg_of_mul_nonneg_left h (hpos 0)
  set g : ℝ → ℝ := fun t => ⟪p, y₀ + t • q⟫ + φ (y₀ + t • q) with hg
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y₀ + t • q) q t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const q).const_add y₀
  have hder : ∀ t : ℝ, HasDerivAt g ⟪p + gradient φ (y₀ + t • q), q⟫ t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ⟪p, y₀ + t • q⟫) ⟪p, q⟫ t :=
      ((innerSL ℝ p).hasFDerivAt.comp_hasDerivAt t (hlin t))
    have h2 : HasDerivAt (fun t : ℝ => φ (y₀ + t • q)) (fderiv ℝ φ (y₀ + t • q) q) t :=
      ((hφ.differentiable one_ne_zero (y₀ + t • q)).hasFDerivAt.comp_hasDerivAt t (hlin t))
    have e : fderiv ℝ φ (y₀ + t • q) q = ⟪gradient φ (y₀ + t • q), q⟫ := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [e] at h2
    have := h1.add h2
    rwa [← inner_add_left] at this
  have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖⟪p + gradient φ (y₀ + t • q), q⟫‖ ≤ c := by
    intro t _
    calc ‖⟪p + gradient φ (y₀ + t • q), q⟫‖ ≤ ‖p + gradient φ (y₀ + t • q)‖ * ‖q‖ :=
          norm_inner_le_norm _ _
      _ ≤ c * a (y₀ + t • q) * ‖q‖ := by gcongr; exact hc _
      _ ≤ c * (1 / ‖q‖) * ‖q‖ := by gcongr; exact hline t
      _ = c := by field_simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Set.univ)
    (f' := fun t => ⟪p + gradient φ (y₀ + t • q), q⟫) (C := c)
    (fun t _ => (hder t).hasDerivWithinAt) hbd convex_univ (mem_univ 0) (mem_univ (N : ℝ))
  have hgN : g N - g 0 = (N : ℝ) * ⟪p, q⟫ := by
    have h1 : φ (y₀ + (N : ℝ) • q) = φ y₀ := by
      rw [hk]; exact hφp k y₀ |>.trans rfl
    simp only [hg, zero_smul, add_zero, inner_add_right, inner_smul_right, h1]
    ring
  rw [hgN, Real.norm_eq_abs, abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℝ) < N)] at hmv
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hN : (0 : ℝ) < N)] at hmv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith [abs_nonneg ⟪p, q⟫]

/-- **Step 2 of the book's proof**, abstractly: with the family `q`, the function `a` and the
test functions `φ_p` as in the module docstring, `H(y, p) = ‖p‖ / a(y)` satisfies the standing
assumptions of Chapter 4 and `H̄(p) = max_i |p · q i|`. -/
theorem effectiveHamiltonian_eq_of_hedlund {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → E n) (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ∃ N : ℕ, 0 < N ∧ ∃ k : Fin n → ℤ, (N : ℝ) • q i = latticePoint k)
    {a : E n → ℝ} (ha : Continuous a) (hper : IsPeriodic a) (hpos : ∀ y, 0 < a y) {A : ℝ}
    (hA : ∀ y, a y ≤ A) (y₀ : ι → E n) (hline : ∀ i (t : ℝ), a (y₀ i + t • q i) ≤ 1 / ‖q i‖)
    (hup : ∀ p : E n, ∃ φ : E n → ℝ, ContDiff ℝ 1 φ ∧ IsPeriodic φ ∧
      ∀ y, ‖p + gradient φ y‖ ≤ supportFn q p * a y) :
    ∃ hH : IsPeriodicCoerciveHamiltonian (fun (y p : E n) => ‖p‖ / a y),
      ∀ p, effectiveHamiltonian hH p = supportFn q p := by
  have hH := isPeriodicCoercive_norm_div ha hper hpos hA
  refine ⟨hH, fun p => le_antisymm ?_ ?_⟩
  · obtain ⟨φ, hφ, hφp, hφb⟩ := hup p
    refine hH.effectiveHamiltonian_le_of_contDiff p hφ hφp fun y => ?_
    rw [div_le_iff₀ (hpos y)]
    exact hφb y
  · have hconv : ∀ y, ConvexOn ℝ Set.univ ((fun (y p : E n) => ‖p‖ / a y) y) := fun y => by
      have : ConvexOn ℝ Set.univ (fun p : E n => (a y)⁻¹ • ‖p‖) :=
        (convexOn_univ_norm).smul (inv_pos.2 (hpos y)).le
      simpa [div_eq_inv_mul] using this
    refine ciSup_le fun i => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hφp, hφc⟩ := hH.exists_smooth_periodic_effective hconv p hε
    obtain ⟨N, hN, k, hk⟩ := hq i
    refine (abs_inner_le_of_line hpos (hq0 i) (hline i) hN hk (hφ.of_le (by simp)) hφp
      (c := effectiveHamiltonian hH p + ε) fun y => ?_)
    have := hφc y
    rwa [div_le_iff₀ (hpos y)] at this

end PDEBase.HamiltonJacobi.HedlundPolytope

end
