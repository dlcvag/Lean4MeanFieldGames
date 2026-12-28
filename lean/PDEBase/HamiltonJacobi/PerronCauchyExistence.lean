/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PerronCauchyExistenceBump

/-!
# Existence for the Cauchy problem by Perron's method

This file assembles the existence half of Theorem 1.36 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 1814–1869; Theorem 1.34 at lines
1701–1714, Remark 1.35 at lines 1774–1784): for a continuous coercive Hamiltonian `H(x, p)`,
bounded on `ℝ^d × B(0, R)` for every `R`, and a bounded `C¹` initial datum `u₀` with bounded
derivative, the Cauchy problem `u_t + H(x, Du) = 0` in `ℝ^d × (0, ∞)`, `u(·, 0) = u₀` has a bounded,
uniformly continuous (on `[0, T] × ℝ^d` for every `T`) viscosity solution.

The solution is the supremum `perronLipSupremum` of the Lipschitz Perron family
(`PDEBase.HamiltonJacobi.PerronCauchyExistenceFamily`), glued to `u₀` at `t = 0`. See the module
docstring of that file for the plan and for the departures from the book: the book proves Theorem
1.34 under the assumption that the Perron supremum is continuous, and gets continuity from a
comparison principle for semicontinuous functions (Remark 1.35); here continuity comes from the
translation invariance of the Perron family in time together with a Lipschitz bound in space built
into the family, and no comparison principle and no Lipschitz structure condition on `H` is used
(only continuity and coercivity). The book's Step 2 of the proof of Theorem 1.36, the time-Lipschitz
estimate, is likewise obtained from Perron-maximality instead of comparison.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy`: existence of a bounded
  uniformly continuous viscosity solution of the Cauchy problem with initial datum `u₀`, lying
  between the barriers `u₀ ∓ C₀ t`.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Existence for the Cauchy problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.36, existence part, `chapter1-HJ.tex`, lines 1814–1821, proof 1830–1869,
with Theorem 1.34 and Remark 1.35, lines 1701–1714 and 1774–1784).

Let `H(x, p)` be continuous, coercive (`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`) and bounded on
`ℝ^d × B̄(0, R)` for every `R` (the book's `con:H-coercive` assumes `H ∈ BUC(ℝ^d × B(0, R))`;
only the boundedness is used), and let `u₀ ∈ C¹(ℝ^d)` be bounded with bounded derivative
(`con:u-0-Perron`). Then there are `C₀ ≥ 0` and `U : ℝ × ℝ^d → ℝ` with `U(0, x) = u₀(x)`,
`u₀(x) - C₀ t ≤ U(t, x) ≤ u₀(x) + C₀ t` for `t ≥ 0`, `U` bounded and uniformly continuous on
`[0, T] × ℝ^d` for every `T > 0`, `U` a viscosity solution of `∂_t U + H(x, D_x U) = 0` on
`(0, T) × ℝ^d` for every `T > 0`, and `U` jointly Lipschitz on `[0, ∞) × ℝ^d`:
`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + C₀ |t - s|` for some `L ≥ 0` (Steps 2 and 3 of Theorem 1.36,
here obtained from Perron-maximality of the construction). -/
theorem exists_bounded_uc_viscositySolution_cauchy {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    (hH_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ C)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    {L₀ : ℝ} (hDu₀ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀) :
    ∃ (C₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ C₀ ∧
      (∀ x, U (0, x) = u₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, u₀ x - C₀ * t ≤ U (t, x) ∧ U (t, x) ≤ u₀ x + C₀ * t) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) U) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) := by
  obtain ⟨M, hM⟩ := hu₀_bdd
  obtain ⟨C, hC⟩ := hH_bdd L₀
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀ := fun x =>
    (hC x _ (hDu₀ x)).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := hcoer C₀
  let L : ℝ := max (max L₀ R₀) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p := fun x p hp =>
    hR₀ x p (((le_max_right L₀ R₀).trans (le_max_left _ _)).trans hp)
  have hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖ := by
    intro x y
    have hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := convex_univ
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := u₀) (fun x _ => hu₀.differentiable one_ne_zero x)
      (fun x _ => hDu₀ x) (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs] at hmv
    have h1 : L₀ ≤ L := (le_max_left L₀ R₀).trans (le_max_left _ _)
    have h2 : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  -- the Perron supremum
  let u := perronLipSupremum H u₀ C₀ L
  have hu_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    perronLipSupremum_isViscositySubsolution hH_cont hu₀ hC₀ hL hH_u₀ hLip
  have hu_sup : IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    perronLipSupremum_isViscositySupersolution hH_cont hu₀ hC₀ hL hH_u₀ hLip hLcoer
  have hu_bnd : ∀ t : ℝ, 0 < t → ∀ x, u₀ x - C₀ * t ≤ u (t, x) ∧ u (t, x) ≤ u₀ x + C₀ * t :=
    fun t ht x => perronLipSupremum_bounds hu₀ hC₀ hH_u₀ hLip (z := (t, x)) ⟨ht, trivial⟩
  -- the extension to `t = 0`
  let U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => if 0 < z.1 then u z else u₀ z.2
  have hU_init : ∀ x, U (0, x) = u₀ x := fun x => by
    show (if 0 < (0 : ℝ) then u (0, x) else u₀ x) = u₀ x
    rw [if_neg (lt_irrefl 0)]
  have hU_pos : ∀ t : ℝ, 0 < t → ∀ x, U (t, x) = u (t, x) := fun t ht x => by
    show (if 0 < t then u (t, x) else u₀ x) = u (t, x)
    rw [if_pos ht]
  have hU_bnd : ∀ t : ℝ, 0 ≤ t → ∀ x,
      u₀ x - C₀ * t ≤ U (t, x) ∧ U (t, x) ≤ u₀ x + C₀ * t := by
    intro t ht x
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      rw [hU_init]
      constructor <;> linarith
    · rw [hU_pos t hpos]
      exact hu_bnd t hpos x
  -- joint Lipschitz bound on `t ≥ 0`
  have hU_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
      |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s| := by
    have half : ∀ t : ℝ, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (0, y)| ≤ L * ‖x - y‖ + C₀ * |t - 0| := by
      intro t ht x y
      rw [hU_pos t ht, hU_init, sub_zero, abs_of_pos ht]
      have h1 := hu_bnd t ht x
      have h2 := hLip x y
      have h3 := (abs_le.mp h2)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    intro t ht s hs x y
    rcases ht.eq_or_lt with ht0 | htpos <;> rcases hs.eq_or_lt with hs0 | hspos
    · subst ht0; subst hs0
      rw [hU_init, hU_init, sub_self, abs_zero, mul_zero, add_zero]
      exact hLip x y
    · subst ht0
      have := half s hspos y x
      rw [abs_sub_comm, norm_sub_rev, sub_zero] at this
      rw [zero_sub, abs_neg]
      exact this
    · subst hs0
      exact half t htpos x y
    · rw [hU_pos t htpos, hU_pos s hspos]
      exact perronLipSupremum_lipschitz_joint hu₀ hC₀ hH_u₀ hLip hspos htpos x y
  refine ⟨C₀, U, hC₀, hU_init, hU_bnd, fun T hT => ?_, fun T hT => ?_, fun T hT => ?_,
    L, hL, hU_lip⟩
  · -- bounded
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M + C₀ * T)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, x⟩ := p
    have ht0 : 0 ≤ t := hp.1.1
    have htT : t ≤ T := hp.1.2
    have hb := hU_bnd t ht0 x
    have hMx := abs_le.mp (hM x)
    have hCt : C₀ * t ≤ C₀ * T := mul_le_mul_of_nonneg_left htT hC₀
    have hCt0 : 0 ≤ C₀ * t := mul_nonneg hC₀ ht0
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · -- uniformly continuous: Lipschitz on the strip
    have hlip : LipschitzOnWith (Real.toNNReal (L + C₀)) U
        (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      obtain ⟨t, x⟩ := p
      obtain ⟨s, y⟩ := q
      have h := hU_lip t hp.1.1 s hq.1.1 x y
      rw [Real.coe_toNNReal (L + C₀) (by linarith), Real.dist_eq, Prod.dist_eq]
      have h1 : ‖x - y‖ ≤ max (dist t s) (dist x y) := by
        rw [← dist_eq_norm]; exact le_max_right _ _
      have h2 : |t - s| ≤ max (dist t s) (dist x y) := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_left h1 hL
      have h4 := mul_le_mul_of_nonneg_left h2 hC₀
      have key : |U (t, x) - U (s, y)| ≤ (L + C₀) * max (dist t s) (dist x y) := by
        linarith
      exact key
    exact hlip.uniformContinuousOn
  · -- viscosity solution on `(0, T)`
    have hsol_u : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) u :=
      isViscositySolution_mono isOpen_Ioo (fun t ht => ht.1) ⟨hu_sub, hu_sup⟩
    have heq : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Set.EqOn (fun p => U p - φ p) (fun p => u p - φ p)
          (Set.Ioo 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro φ p hp
      obtain ⟨t, x⟩ := p
      have ht : 0 < t := hp.1.1
      show U (t, x) - φ (t, x) = u (t, x) - φ (t, x)
      rw [hU_pos t ht]
    constructor
    · intro φ hφ t₀ ht₀ x₀ hmax
      exact hsol_u.1 φ hφ t₀ ht₀ x₀
        (hmax.congr (eventuallyEq_nhdsWithin_of_eqOn (heq φ)) ⟨ht₀, trivial⟩)
    · intro φ hφ t₀ ht₀ x₀ hmin
      exact hsol_u.2 φ hφ t₀ ht₀ x₀
        (hmin.congr (eventuallyEq_nhdsWithin_of_eqOn (heq φ)) ⟨ht₀, trivial⟩)

end PDEBase.HamiltonJacobi

end
