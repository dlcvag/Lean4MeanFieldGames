/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Theorem 1.38 for bounded Lipschitz initial data

Targets from `PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: Perron existence for the Cauchy problem
with the constants `C₀` and `L` given, and the sentence after Theorem 1.38 (`chapter1-HJ.tex`,
line 1919), that bounded Lipschitz initial data suffice. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Perron existence for the Cauchy problem with given constants**, a project lemma
with no printed source. It is related to the existence part of Theorem 1.36 of Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 1814–1869), but the
book never takes `C₀` and `L` as given, and its proof uses the comparison principle; the proof
here is the project's Lipschitz-in-`x` Perron construction, with the barriers `u₀ ∓ C₀ t` of
Theorem 1.34.

For continuous `H`, a `C¹` datum `u₀` that is `L`-Lipschitz, and constants `C₀, L ≥ 0` with
`|H(x, Du₀(x))| ≤ C₀` everywhere and `C₀ ≤ H(x, p)` whenever `L ≤ ‖p‖`, the Cauchy problem
`∂_t U + H(x, D_x U) = 0` on `(0, ∞) × ℝ^d`, `U(0, ·) = u₀`, has a viscosity solution with
`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + C₀ |t - s|` for `t, s ≥ 0`. -/
theorem exists_viscositySolution_cauchy_of_constants {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    (hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      IsViscositySolution (Ioi 0) (fun _ x p => H x p) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) :=
  sorry

/-- **Existence for bounded Lipschitz initial data, with given constants** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, the sentence after Theorem 1.38,
`chapter1-HJ.tex`, line 1919).

Let `H` be bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for every
`R > 0`, let `u₀` be bounded and `K`-Lipschitz, and let `C₀ ≥ 0` and `L ≥ K` satisfy
`|H(x, p)| ≤ C₀` for `‖p‖ ≤ K` and `C₀ ≤ H(x, p)` for `L ≤ ‖p‖`. Then the Cauchy problem has a
viscosity solution on `(0, ∞) × ℝ^d` with `U(0, ·) = u₀` and
`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + C₀ |t - s|` for `t, s ≥ 0`. -/
theorem exists_viscositySolution_cauchy_of_lipschitz_data {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hKL : (K : ℝ) ≤ L)
    (hH_K : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      ‖p‖ ≤ (K : ℝ) → |H x p| ≤ C₀)
    (hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      IsViscositySolution (Ioi 0) (fun _ x p => H x p) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) :=
  sorry

/-- **Theorem 1.38 for bounded Lipschitz initial data** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 1911–1919, with Remark 1.37, lines 1874–1909).

For `H` bounded on `ℝ^d × B̄(0, R)`, uniformly continuous on `ℝ^d × B(0, R)` for every `R > 0`,
and coercive, and `u₀` bounded and `K`-Lipschitz, the Cauchy problem has a solution `U` with
`U(0, ·) = u₀` that is bounded and uniformly continuous on every slab `[0, T] × ℝ^d`, a viscosity
solution on `(0, ∞) × ℝ^d`, and Lipschitz in space and time, and every viscosity solution with the
same datum that is Lipschitz in space and time equals `U` for `t ≥ 0`. -/
theorem cauchy_existence_uniqueness_lipschitz_data {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) U ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin d), |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
          ∀ x y : EuclideanSpace ℝ (Fin d), |V (t, x) - V (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) V →
        (∀ x : EuclideanSpace ℝ (Fin d), V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), V (t, x) = U (t, x)) :=
  sorry

end PDEBase.HamiltonJacobi

end
