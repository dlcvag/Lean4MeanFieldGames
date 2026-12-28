/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Theorem 1.38, the Cauchy problem without the Lipschitz structure condition

Targets from `PDEBase.HamiltonJacobi.CauchyExistenceNoStructure` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (Remark 1.37 and Theorem 1.38). Each statement
is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Comparison without the structure condition, for Lipschitz solutions** (Remark 1.37 and
Remark 1.21, item 3, of Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 999–1017 and 1874–1909, transplanted to the Cauchy problem).

Let `H` be bounded and uniformly continuous on `ℝ^d × B̄(0, Λ)`, and let `u` and `v` be bounded
and uniformly continuous on `[0, T] × ℝ^d` and `Λ`-Lipschitz in `x` at every time `t ≥ 0`, `u` a
viscosity subsolution and `v` a viscosity supersolution of `∂_t w + H(x, D_x w) = 0` on
`(0, T) × ℝ^d`, with `u(0, ·) ≤ v(0, ·)`. Then `u ≤ v` on `[0, T] × ℝ^d`. No Lipschitz structure
of `H` is assumed. -/
theorem cauchy_comparison_of_lipschitz_solutions {d : ℕ} {T Λ M : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ)
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ x p, ‖p‖ ≤ Λ → |H x p| ≤ M)
    (hH_uc : UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Λ))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y, |u (t, x) - u (t, y)| ≤ Λ * ‖x - y‖)
    (hv_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y, |v (t, x) - v (t, y)| ≤ Λ * ‖x - y‖)
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H x p) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H x p) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x)) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p ≤ v p := by
  sorry

/-- **Uniqueness among Lipschitz solutions, without the structure condition** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Remark 1.37 and Theorem 1.38,
`chapter1-HJ.tex`, lines 1874–1918).

Let `H` be bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for every `R`
(the book's `BUC(ℝ^d × B(0, R))` of `con:H-coercive`). Two viscosity solutions of
`u_t + H(x, Du) = 0` on `(0, T) × ℝ^d` for every `T > 0`, which are Lipschitz in space and time on
`[0, ∞) × ℝ^d` and take the same bounded initial values, coincide for `t ≥ 0`. -/
theorem cauchy_unique_of_lipschitz {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin d), |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + K * |t - s|)
    (hv_lip : ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin d), |v (t, x) - v (s, y)| ≤ L * ‖x - y‖ + K * |t - s|)
    (hu_sol : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) u)
    (hv_sol : ∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) v)
    (hu_init : ∀ x, u (0, x) = g x) (hv_init : ∀ x, v (0, x) = g x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, u (t, x) = v (t, x) := by
  sorry

/-- **Theorem 1.38** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1911–1918, with Remark 1.37, lines 1874–1909): the Cauchy problem
`u_t + H(x, Du) = 0` in `ℝ^d × (0, ∞)`, `u(·, 0) = u₀` under `con:H-coercive` and
`con:u-0-Perron` only, without the Lipschitz structure condition `con:H-Lip`.

Assume `H` is bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for every
`R` (the book's `BUC(ℝ^d × B(0, R))`), coercive (`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`), and
`u₀` is `C¹`, bounded, with bounded derivative. Then there is a function `U` on `ℝ × ℝ^d` with
`U(0, ·) = u₀`, bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, a viscosity
solution on `(0, T) × ℝ^d` for every `T > 0`, Lipschitz in space and time
(`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + K |t - s|` for `t, s ≥ 0`; this is the book's
`|u_t| + |Du| ≤ C` a.e.), and `U` is the only such solution among viscosity solutions that are
Lipschitz in space and time with the datum `u₀`.

The uniqueness class (Lipschitz solutions) is the one of Remark 1.37; Theorem 1.38 as printed
says only "unique viscosity solution". -/
theorem cauchy_existence_uniqueness_no_structure {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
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
      (∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin d), |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + K * |t - s|) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
          ∀ x y : EuclideanSpace ℝ (Fin d), |V (t, x) - V (s, y)| ≤ L * ‖x - y‖ + K * |t - s|) →
        (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) V) →
        (∀ x, V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x, V (t, x) = U (t, x)) := by
  sorry

end PDEBase.HamiltonJacobi

end
