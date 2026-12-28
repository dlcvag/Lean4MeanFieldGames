/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PerronStatic
import PDEBase.HamiltonJacobi.StaticComparisonLipschitz
import PDEBase.HamiltonJacobi.StaticLipschitz

/-!
# Uniqueness of the Perron solution of the coercive static equation

Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.31
(`chapter1-HJ.tex`, lines 1591–1595, with the paragraph at lines 1582–1586): under coercivity the
function of Theorem 1.30 is the only Lipschitz viscosity solution of `u + H(x, Du) = 0` in `ℝⁿ`.
With Lemma 1.32 it is also the only bounded uniformly continuous one.

## Main results

* `PDEBase.HamiltonJacobi.perronStatic_unique_lipschitz`
* `PDEBase.HamiltonJacobi.perronStatic_unique_bounded_continuous`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- A Lipschitz static viscosity solution of `u + H(x, Du) = 0` is bounded under
`IsCoerciveStaticHamiltonian H`: at each point of differentiability (almost every point, by
Rademacher) the equation gives `u x = -H x (Du x)` with `‖Du x‖ ≤ L`, so `|u x| ≤ M`, where `M`
bounds `|H|` on `ℝⁿ × B(0, L + 1)`, and the bound passes to every point by continuity. -/
private lemma isBounded_range_of_lipschitz_static_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) {L : ℝ≥0} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : LipschitzWith L w)
    (hsol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w) :
    Bornology.IsBounded (Set.range w) := by
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le.mp (hH.bdd_ball ((L : ℝ) + 1) (by positivity)))
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), |w x| ≤ M := by
    filter_upwards [hw.ae_differentiableAt] with x hx
    have heq : w x + H x (gradient w x) = 0 :=
      staticViscositySolution_eq_zero_of_differentiableAt hsol trivial hx
    have hng : ‖gradient w x‖ < (L : ℝ) + 1 := by
      have h1 : ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      have := norm_fderiv_le_of_lipschitz ℝ hw (x₀ := x)
      linarith
    have hmem : ‖H x (gradient w x)‖ ≤ M :=
      hM _ ⟨(x, gradient w x), ⟨trivial, by simpa using hng⟩, rfl⟩
    have h1 : w x = -H x (gradient w x) := by linarith
    rw [h1, abs_neg]
    simpa using hmem
  have hdense : Dense {x | |w x| ≤ M} := Measure.dense_of_ae hae
  have hclosed : IsClosed {x | |w x| ≤ M} := isClosed_le hw.continuous.abs continuous_const
  have huniv : ∀ x, |w x| ≤ M := by
    intro x
    have := hdense.closure_eq
    rw [hclosed.closure_eq] at this
    have hx : x ∈ ({x | |w x| ≤ M} : Set _) := by rw [this]; trivial
    exact hx
  refine (Metric.isBounded_Icc (-M) M).subset ?_
  rintro _ ⟨x, rfl⟩
  exact abs_le.mp (huniv x)

/-- **Theorem 1.31 (uniqueness of the Perron solution among Lipschitz solutions)**
(Tran, label `thm: Perron's method for static equation new`, `chapter1-HJ.tex`, lines 1591–1595).

Under `IsCoerciveStaticHamiltonian H`, with `C₀ = ⨆ y, |H y 0|`, there is `C₁ : ℝ≥0` bounding
`‖p‖` on `{H ≤ C₀ + 1}` such that `u = perronStaticSupremum H C₀ C₁` is a `C₁`-Lipschitz static
viscosity solution, and every Lipschitz static viscosity solution equals `u`.

The uniqueness class is the book's: every Lipschitz solution, with no boundedness assumed. The
comparison principle used (Remark 1.21 of the book) needs bounded functions, which the book does
not discuss for an unbounded Lipschitz solution. Here boundedness of a Lipschitz solution is
derived (`isBounded_range_of_lipschitz_static_solution`) from the equation at the points of
differentiability, which are dense by Rademacher's theorem. -/
theorem perronStatic_unique_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) + 1 → ‖p‖ ≤ (C₁ : ℝ)) ∧
      LipschitzWith C₁
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      ∀ (L : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ),
        LipschitzWith L w →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w →
        w = perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ := by
  obtain ⟨C₁, hC₁, hb, hl, hs⟩ := exists_lipschitz_staticViscositySolution_perron hH
  refine ⟨C₁, hC₁, hl, hs, fun L w hw_lip hw_sol => ?_⟩
  have hw_bdd := isBounded_range_of_lipschitz_static_solution hH hw_lip hw_sol
  have hu_bdd : Bornology.IsBounded
      (Set.range (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁)) := by
    refine (Metric.isBounded_Icc (-(⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|))
      (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact hb x
  exact (staticViscosity_unique_of_lipschitz hH.uc_ball hu_bdd hl hw_bdd hw_lip.continuous
    hs hw_sol).symm

/-- **Theorem 1.31 with Lemma 1.32 (uniqueness among bounded continuous solutions)**
(Tran, `chapter1-HJ.tex`, lines 1591–1595 and Lemma 1.32).

Under `IsCoerciveStaticHamiltonian H`, every bounded continuous static viscosity solution of
`u + H(x, Du) = 0` in `ℝⁿ` (in particular every bounded uniformly continuous one) equals the
Perron function of Theorem 1.30. Lemma 1.32 makes such a solution Lipschitz, which reduces the
claim to `perronStatic_unique_lipschitz`. Uniform continuity is not needed. -/
theorem perronStatic_unique_bounded_continuous {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      LipschitzWith C₁
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range w) → Continuous w →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w →
        w = perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ := by
  obtain ⟨C₁, -, hl, hs, huniq⟩ := perronStatic_unique_lipschitz hH
  refine ⟨C₁, hl, hs, fun w hw_bdd hw_cont hw_sol => ?_⟩
  obtain ⟨L, -, hL⟩ := staticViscosity_lipschitz_of_coercive hH hw_bdd hw_cont hw_sol
  exact huniq L w hL hw_sol

end PDEBase.HamiltonJacobi

end
