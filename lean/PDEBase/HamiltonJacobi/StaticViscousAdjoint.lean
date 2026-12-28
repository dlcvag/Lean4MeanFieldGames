/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscousAdjointRate
import PDEBase.HamiltonJacobi.StaticViscousSmooth
import PDEBase.HamiltonJacobi.StaticViscousAdjointDecay
import PDEBase.HamiltonJacobi.StaticViscousAdjointHessian

/-!
# The static viscous adjoint Hessian estimate

The proof of Tran's Lemma 1.48 (`lem: new estimate in convex setting`,
`chapter1-HJ.tex`, lines 2449–2464) is assembled from the regularity bootstrap, twice
differentiated equation, convexity estimate, and whole-space adjoint pairing.
Theorem 1.47 still requires the construction of a classical adjoint density and the
parameter derivative of the viscous solution.
-/

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
open PDEBase.Parabolic PDEBase.Elliptic

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Tran's Lemma 1.48 (`lem: new estimate in convex setting`, `chapter1-HJ.tex`,
lines 2441–2464): the adjoint-weighted Hessian is integrable with a bound independent of
viscosity, the test kernel, its translation, and the choice of classical adjoint density. -/
theorem tran_lemma_1_48 {n : ℕ} {H : Eucl n → Eucl n → ℝ} (hn : 0 < n)
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (hamF H)) (hH : IsBoundedHamiltonian 3 H)
    (hH_dx : ∃ C₁ : ℝ, ∀ x p : Eucl n, ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p : Eucl n, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {θ : ℝ} (hθ : 0 < θ)
    (hH_conv : ∀ x p ξ : Eucl n, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : Eucl n → ℝ, ContDiff ℝ (⊤ : ℕ∞) r → HasCompactSupport r → (∀ x, 0 ≤ r x) →
        ∫ x, r x = 1 →
      ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∀ w : Eucl n → ℝ, ContDiff ℝ 2 w → (∃ C, ∀ x, |w x| ≤ C) →
        (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
        (∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) →
      ∀ (y : Eucl n) (σ : Eucl n → ℝ), ContDiff ℝ 2 σ → (∀ x, 0 ≤ σ x) → Integrable σ →
        (∀ x : Eucl n, σ x -
          ∑ i : Fin n, fderiv ℝ (fun z => σ z * (gradient (H z) (gradient w z)) i) x
            (EuclideanSpace.single i 1) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ σ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = r (x + y)) →
      Integrable (fun x => (∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
          σ x) ∧
        ∫ x, (∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
          σ x ≤ C * (1 + ∫ x, ‖fderiv ℝ r x‖) := by
  have hΦ := isCoercivePhi_of_uniform_superlinear
    (hH.contDiff.differentiable (by norm_num)) hH_dx hH_sup
  obtain ⟨R, hR, hbound⟩ := static_viscous_solution_bounds hn hH hΦ
  obtain ⟨C, hC, hpointwise⟩ := staticAdjoint_hessian_pointwise hH hθ hH_conv hR
  refine ⟨n * ((C + R) / (θ / 2)), by positivity, ?_⟩
  intro r hr hrc hr0 hrm ε hε hεn w hw hwb hwg hweq y σ hσ hσ0 hσi hσeq
  obtain ⟨hG, K, hK⟩ := hbound ε hε hεn w hw hwb hwg hweq
  obtain ⟨hw4, hthird, hfourth⟩ :=
    static_viscous_contDiff_four hn hε hH hw hwb hwg ⟨K, hK⟩ hweq
  obtain ⟨hb, hbB⟩ := staticAdjoint_drift_bounds hH hw hG
  have hrτ : Integrable (fun x : Eucl n => r (x + y)) :=
    (hr.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (hrc.comp_homeomorph (Homeomorph.addRight y))
  have hmτ : (∫ x : Eucl n, r (x + y)) = 1 := by
    rw [integral_add_right_eq_self, hrm]
  have hm := static_adjoint_mass hb hbB hσ hσi hrτ hσeq hmτ
  refine ⟨staticAdjoint_hessian_integrable hw hK hσi, ?_⟩
  apply staticAdjoint_hessian_estimate (y := y) hθ hR hC hw hG hK
    (hr.of_le (by norm_num)) hrc hσ0 hσi hm (hpointwise hw4 hG hweq)
  intro i
  obtain ⟨hφ, hφB, hD⟩ := staticAdjoint_diagonal_bounds hw4 hK i (hthird i)
  exact static_adjoint_pairing hb hbB hσ hσi hrτ hσeq hφ hφB hD (hfourth i i)

end PDEBase.HamiltonJacobi

end
