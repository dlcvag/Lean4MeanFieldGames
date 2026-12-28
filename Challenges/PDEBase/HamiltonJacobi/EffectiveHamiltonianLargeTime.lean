/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the effective Hamiltonian as a large-time average

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Comparison for the Cauchy problem with a separated Lipschitz supersolution** (the
comparison principle that the first proof of Tran's Theorem 4.12, `chapter-periodic.tex`,
lines 821–845, uses; modelled on `staticViscosity_comparison_of_lipschitz_right`, Remark 1.21,
item 3, `chapter1-HJ.tex`, lines 999–1017).

Let `G` be uniformly continuous on `ℝⁿ × B(0, R)` for every `R`, let `u` be a bounded viscosity
subsolution of `u_t + G(y, D_y u) = 0` on `(0, T) × ℝⁿ`, continuous on `[0, T] × ℝⁿ`, and let `ψ`
be a bounded Lipschitz static viscosity supersolution of `G(y, Dψ) = c`. If
`u(0, ·) ≤ ψ + C`, then `u(t, y) ≤ ψ(y) - c t + C` for `0 ≤ t < T`.

The gradient of a test function is a continuous linear functional, as in
`IsViscositySubsolution`, and is turned into a vector by the Riesz isomorphism
`InnerProductSpace.toDual`. The book compares two functions that are both time dependent; here
the second one is `ψ(y) - c t + C`, so only the space variable is doubled, and the time
derivative of the comparison function is the constant `-c`. -/
theorem viscosity_comparison_of_static_lipschitz_supersolution {n : ℕ} {L : ℝ≥0} {T c C : ℝ}
    (hT : 0 < T) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry G) (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))
    (hψ_bdd : Bornology.IsBounded (range ψ)) (hψ_lip : LipschitzWith L ψ)
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hψ_sup : IsStaticViscositySupersolution univ (fun y _ q => G y q - c) ψ)
    (hinit : ∀ x, u (0, x) ≤ ψ x + C) :
    ∀ t ∈ Ico 0 T, ∀ x, u (t, x) ≤ ψ x - c * t + C := by
  sorry

/-- **Comparison for the Cauchy problem with a separated Lipschitz subsolution** (the mirror
image of `viscosity_comparison_of_static_lipschitz_supersolution`, for the lower bound in the
first proof of Tran's Theorem 4.12, `chapter-periodic.tex`, lines 821–845).

If `u` is a bounded viscosity supersolution of `u_t + G(y, D_y u) = 0` on `(0, T) × ℝⁿ`,
continuous on `[0, T] × ℝⁿ`, `ψ` is a bounded Lipschitz static viscosity subsolution of
`G(y, Dψ) = c`, and `ψ - C ≤ u(0, ·)`, then `ψ(y) - c t - C ≤ u(t, y)` for `0 ≤ t < T`. It is
the previous theorem applied to `-u`, `-ψ` and `G̃(y, q) = -G(y, -q)`. -/
theorem viscosity_comparison_of_static_lipschitz_subsolution {n : ℕ} {L : ℝ≥0} {T c C : ℝ}
    (hT : 0 < T) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry G) (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))
    (hψ_bdd : Bornology.IsBounded (range ψ)) (hψ_lip : LipschitzWith L ψ)
    (hu_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ y q => G y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hψ_sub : IsStaticViscositySubsolution univ (fun y _ q => G y q - c) ψ)
    (hinit : ∀ x, ψ x - C ≤ u (0, x)) :
    ∀ t ∈ Ico 0 T, ∀ x, ψ x - c * t - C ≤ u (t, x) := by
  sorry

/-- **Theorem 4.12, the bound** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845).

Let `H` be continuous, periodic and coercive, `p ∈ ℝⁿ`, and let `w` be a viscosity solution of
`w_t + H(y, p + Dw) = 0` on `(0, ∞) × ℝⁿ` with `w(0, ·) = 0`, bounded and continuous on
`[0, T] × ℝⁿ` for every `T`. Then `|w(t, y) + H̄(p) t| ≤ 2 ‖v‖∞` for every `t ≥ 0`, `y`, and every
periodic solution `v` of the cell problem at `p`, where `M` bounds `|v|`.

The book also asks `w` to be uniformly continuous on `[0, T] × ℝⁿ`; the comparison proved here
does not use it, so the statement is stronger. The spatial gradient of a test function is a
continuous linear functional, as in `IsViscositySolution`, and `H` is applied to the
corresponding vector, through `InnerProductSpace.toDual`. -/
theorem IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution H p (effectiveHamiltonian hH p) v) {M : ℝ} (hM : ∀ y, |v y| ≤ M) :
    ∀ t, 0 ≤ t → ∀ y, |w (t, y) + effectiveHamiltonian hH p * t| ≤ 2 * M := by
  sorry

/-- **Theorem 4.12, the limit** (Tran, `chapter-periodic.tex`, statement lines 804–819):
under the hypotheses of `abs_add_effectiveHamiltonian_mul_le`, `w(t, y) / t → -H̄(p)` as
`t → ∞`, uniformly in `y`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0) :
    TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
      (fun _ => -effectiveHamiltonian hH p) atTop := by
  sorry

end PDEBase.HamiltonJacobi

end
