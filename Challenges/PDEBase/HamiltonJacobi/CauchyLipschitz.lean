/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Lipschitz estimates for the Cauchy problem

Targets from `PDEBase.HamiltonJacobi.CauchyLipschitz`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Time-translation invariance** for autonomous Hamilton–Jacobi equations: if `u` is a viscosity
solution on `(0, T + s) × ℝ^d` (`s ≥ 0`), then `(t, x) ↦ u (t + s, x)` is a viscosity solution on
`(0, T) × ℝ^d`. Used in Step 2 of Tran, Theorem 1.36 (`chapter1-HJ.tex`, lines 1845–1846). -/
theorem isViscositySolution_timeShift
    {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsViscositySolution (Set.Ioo 0 (T + s)) (fun _ x p => H₀ p x) u) :
    IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) (fun p => u (p.1 + s, p.2)) := by
  sorry

/-- **Constant-shift invariance** of viscosity solutions: adding a real constant `c` to a viscosity
solution preserves the viscosity solution property. Used in Step 2 of Tran, Theorem 1.36
(`chapter1-HJ.tex`, lines 1848–1854). -/
theorem isViscositySolution_add_const
    {d : ℕ} {I : Set ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hu : IsViscositySolution I H u) :
    IsViscositySolution I H (fun p => u p + c) := by
  sorry

/-- **Steps 1 and 2 of Theorem 1.36** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1864):

Let `H₀` satisfy the two Lipschitz conditions of the comparison principle (`viscosity_comparison`),
and let `u` be a bounded uniformly continuous viscosity solution on `[0, T] × ℝ^d` for every
`T > 0`, with `u(0, x) = u₀(x)` and linear barrier bounds
`u₀(x) - C₀ t ≤ u(t, x) ≤ u₀(x) + C₀ t` for all `t ≥ 0` and `x` (using the corrected upper barrier
`u₀(x) + C₀ t`, where `chapter1-HJ.tex` line 1836 prints `u₀(x) - C₀ t`).
Then `|u(t + s, x) - u(t, x)| ≤ C₀ s` for all `t, s ≥ 0` and `x`. -/
theorem cauchy_time_lipschitz_of_barriers
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x)
    (hu_lower : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x))
    (hu_upper : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t) :
    ∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s := by
  sorry

/-- **Step 3 of Theorem 1.36 / Exercise `exe:step3`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter1-HJ.tex`, lines 1803–1810, 1866–1868, 1922–1924):

If `H₀` is continuous and coercive (`∀ M, ∃ R, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x`), and `u` is
continuous on `[0, T] × ℝ^d` and a viscosity subsolution of `∂_t u + H₀(D_x u, x) = 0` on
`(0, T) × ℝ^d` for every `T > 0` with time-Lipschitz constant `C₀ ≥ 0`, then `u` is globally
Lipschitz in space with a constant `L` depending only on `C₀` and `H₀`.

Proved using `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` (Lemma 1.33). -/
theorem cauchy_space_lipschitz_of_time_lipschitz
    {d : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_cont : Continuous (Function.uncurry H₀))
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ∀ T > 0, ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : ∀ T > 0, IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |u (t + s, x) - u (t, x)| ≤ C₀ * s) :
    ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  sorry

/-- **Steps 1–3 of Theorem 1.36 combined** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 1814–1869):

Under the comparison-principle Lipschitz conditions and coercivity of `H₀`, any bounded uniformly
continuous viscosity solution on `[0, T] × ℝ^d` (for every `T > 0`) lying between the linear
barriers `u₀(x) - C₀ t` and `u₀(x) + C₀ t` with `u(0, ·) = u₀` is Lipschitz in both time (with
constant `C₀`) and space (with constant `L` depending only on `C₀` and `H₀`). -/
theorem cauchy_lipschitz_of_barriers_coercive
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x)
    (hu_lower : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x))
    (hu_upper : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t) :
    (∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s) ∧
      ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  sorry

end PDEBase.HamiltonJacobi

end
