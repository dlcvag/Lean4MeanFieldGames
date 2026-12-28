/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CauchyLipschitz
import PDEBase.HamiltonJacobi.PerronCauchyExistence

/-!
# Existence, uniqueness and Lipschitz regularity for the Cauchy problem

This file assembles Theorem 1.36 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter1-HJ.tex`, lines 1814–1869) as one statement, from the existence theorem
`exists_bounded_uc_viscositySolution_cauchy` (Perron's method, Theorem 1.34 with Remark 1.35, see
`PDEBase.HamiltonJacobi.PerronCauchyExistence`) and the a priori estimates and uniqueness of
`PDEBase.HamiltonJacobi.CauchyLipschitz`.

The hypotheses are those of the book, for a time-independent Hamiltonian `H(x, p)`:

* `con:H-coercive` (line 1506): `H` is continuous and bounded on `ℝ^d × B̄(0, R)` for every `R`
  (the book assumes `BUC(ℝ^d × B(0, R))`; the uniform continuity part is not an extra hypothesis
  here because it follows from the structure condition below), and
  `lim_{‖p‖ → ∞} inf_x H(x, p) = +∞`;
* `con:u-0-Perron` (line 1689): `u₀ ∈ C¹`, bounded, with bounded derivative;
* `con:H-Lip` (line 817): `|H(x, p) - H(y, p)| ≤ C (1 + ‖p‖) ‖x - y‖` and
  `|H(x, p) - H(x, q)| ≤ C ‖p - q‖`.

## Main declarations

* `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz`: Theorem 1.36.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.36** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1821, proof 1830–1869): existence, uniqueness and Lipschitz
regularity for the Cauchy problem `u_t + H(x, Du) = 0` in `ℝ^d × (0, ∞)`, `u(·, 0) = u₀`.

Assume `H` is continuous, bounded on `ℝ^d × B̄(0, R)` for every `R`, coercive
(`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`) and satisfies the Lipschitz structure condition
`con:H-Lip` (with constant `C`), and `u₀` is `C¹`, bounded, with bounded derivative. Then there is
a function `U` on `ℝ × ℝ^d` with `U(0, ·) = u₀` such that

* `U` is bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, and a viscosity
  solution of the equation on `(0, T) × ℝ^d` for every `T > 0`;
* for every `C₀` with `|H(x, Du₀(x))| ≤ C₀` for all `x` (the book's constant), `U` is Lipschitz in
  time with constant `C₀`: `|U(t + s, x) - U(t, x)| ≤ C₀ s` for `t, s ≥ 0`;
* `U` is Lipschitz in space, uniformly in time (the Lipschitz constant depends only on `C₀` and
  `H`); together, `U` is Lipschitz in space and time on `[0, ∞) × ℝ^d`;
* every other bounded, uniformly continuous (on each `[0, T] × ℝ^d`) viscosity solution of the
  same Cauchy problem coincides with `U` on `[0, ∞) × ℝ^d`.

The book also records the a.e. form `|u_t| + |Du| ≤ C`, which is the consequence of the Lipschitz
property of `U`. -/
theorem cauchy_existence_uniqueness_lipschitz {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    (hHp : ∀ (x : EuclideanSpace ℝ (Fin d)) (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      |H x p - H x q| ≤ C * ‖p - q‖)
    (hHx : ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H x p - H y p| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hDu₀ : ∃ L₀ : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, U (0, x) = u₀ x) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) U) ∧
      (∀ C₀ : ℝ, (∀ x, |H x (fderiv ℝ u₀ x)| ≤ C₀) →
        ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x, |U (t + s, x) - U (t, x)| ≤ C₀ * s) ∧
      (∃ L : ℝ≥0, ∀ t : ℝ, 0 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (t, y)| ≤ (L : ℝ) * ‖x - y‖) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ T : ℝ, 0 < T →
          Bornology.IsBounded
            (V '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) →
        (∀ T : ℝ, 0 < T →
          UniformContinuousOn V (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) →
        (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) V) →
        (∀ x, V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x, V (t, x) = U (t, x)) := by
  obtain ⟨L₀, hL₀⟩ := hDu₀
  obtain ⟨C₀', U, -, hinit, -, hbdd, huc, hsol, -⟩ :=
    exists_bounded_uc_viscositySolution_cauchy hH_cont hcoer hH_bdd hu₀ hu₀_bdd hL₀
  -- the Hamiltonian in the argument order `H₀ p x` of the comparison results
  let H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun p x => H x p
  have hHp₀ : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖ := fun p q x => hHp x p q
  have hHx₀ : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖) := fun p x y => hHx p x y
  have hcoer₀ : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x := fun M => by
    obtain ⟨R, hR⟩ := hcoer M
    exact ⟨R, fun p x hp => hR x p hp⟩
  have hu₀_bdd' : Bornology.IsBounded (Set.range u₀) := by
    obtain ⟨M, hM⟩ := hu₀_bdd
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M)).subset ?_
    rintro _ ⟨x, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hM x
  have hbdd' : ∀ T > 0, Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ Set.univ)) := hbdd
  have huc' : ∀ T > 0, UniformContinuousOn U (Set.Icc 0 T ×ˢ Set.univ) := huc
  have hsol' : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) U := hsol
  refine ⟨U, hinit, hbdd, huc, hsol, fun C₀ hC₀ => ?_, ?_, ?_⟩
  · have hbar := cauchy_barriers_of_comparison hC hHp₀ hHx₀ hu₀ hu₀_bdd' ⟨L₀, hL₀⟩
      (fun x => hC₀ x) hbdd' huc' hsol' hinit
    exact (cauchy_lipschitz_of_barriers_coercive hC hHp₀ hHx₀ hcoer₀ hbdd' huc' hsol' hinit
      hbar.1 hbar.2).1
  · have hC₀ : ∀ x, |H x (fderiv ℝ u₀ x)| ≤ max (Classical.choose (hH_bdd L₀)) 0 := fun x =>
      (Classical.choose_spec (hH_bdd L₀) x _ (hL₀ x)).trans (le_max_left _ _)
    have hbar := cauchy_barriers_of_comparison hC hHp₀ hHx₀ hu₀ hu₀_bdd' ⟨L₀, hL₀⟩
      (fun x => hC₀ x) hbdd' huc' hsol' hinit
    exact (cauchy_lipschitz_of_barriers_coercive hC hHp₀ hHx₀ hcoer₀ hbdd' huc' hsol' hinit
      hbar.1 hbar.2).2
  · intro V hVb hVu hVs hVi t ht x
    exact cauchy_unique_of_bounded_uc hC hHp₀ hHx₀ hVb hVu hVs hVi hbdd' huc' hsol' hinit t ht x

end PDEBase.HamiltonJacobi

end
