/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: Lipschitz subsolutions and the action inequality along Lipschitz curves

Targets from `PDEBase.HamiltonJacobi.ActionInequality`, for Lemma 6.14 with Remark 6.15 and
Theorem 6.27 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 741–790 and 1395–1440). Each statement is the proved one, with
`sorry` for its proof.
-/

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Integrability of `L(γ(t), γ'(t)) + c` along a Lipschitz curve** (implicit in Tran,
Chapter 6, Lemma 6.14, `chapter-convextorus.tex`, lines 744–748):
under `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`, for any `T > 0` and any `M`-Lipschitz curve `γ` on
`[-T, 0]`, the integrand `t ↦ lagrangianOfHamiltonian H (γ t) (deriv γ t) + c` is
`IntervalIntegrable` on `(-T)..0`. -/
theorem intervalIntegrable_lagrangian_comp_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {T : ℝ} (hT : 0 < T) (c : ℝ)
    {M : NNReal} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
    IntervalIntegrable
      (fun t => lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)
      MeasureTheory.volume (-T) 0 := by
  sorry

/-- **Lemma 6.14 with Remark 6.15** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
labels `lem: any Lip curve` and `rem: any Lip curve`, `chapter-convextorus.tex`, lines 741–790):
for a Hamiltonian `H` that is bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`,
convex in `p`, and uniformly superlinear, with Legendre transform `L = lagrangianOfHamiltonian H`,
fix `p ∈ ℝⁿ` and `c ∈ ℝ` (replacing `H̄(p)` in the book). If `v : ℝⁿ → ℝ` is `K`-Lipschitz and is
a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`, then for every `T > 0` and
every Lipschitz curve `γ` on `[-T, 0]`,
`⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (L(γ(t), γ'(t)) + c)`. -/
theorem action_inequality_of_isStaticViscositySubsolution {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v)
    {T : ℝ} (hT : 0 < T) {M : NNReal} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
    inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
      ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) := by
  sorry

/-- **Theorem 6.27** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: characterization of Lip subsolutions`, `chapter-convextorus.tex`, lines 1395–1440):
for `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`, convex in `p`, and
uniformly superlinear, with `L = lagrangianOfHamiltonian H`, fixed `p ∈ ℝⁿ` and `c ∈ ℝ`
(replacing `H̄(p)` in the book), and `K`-Lipschitz `v : ℝⁿ → ℝ`, the following are equivalent:
(i) `v` is a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`;
(ii) `H(y, p + ∇v(y)) ≤ c` for Lebesgue-almost every `y ∈ ℝⁿ`;
(iii) for every `T > 0` and every Lipschitz curve `γ` on `[-T, 0]`,
`⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (L(γ(t), γ'(t)) + c)`. -/
theorem isStaticViscositySubsolution_tfae_action_inequality {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v) :
    List.TFAE
      [ IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v,
        ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c,
        ∀ (T : ℝ), 0 < T → ∀ (M : NNReal) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
          LipschitzOnWith M γ (Set.Icc (-T) 0) →
            inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
              ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) ] := by
  sorry

end PDEBase.HamiltonJacobi
