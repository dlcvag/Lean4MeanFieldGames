/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateBridge
import PDEBase.HamiltonJacobi.OptimalRateAssemble
import PDEBase.HamiltonJacobi.OptimalRateUniformLip

/-!
# The one-dimensional upper bound with a constant independent of the datum

Two ingredients of Theorem 6.22 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 1206–1222), for `n = 1`:

* `PDEBase.HamiltonJacobi.contDiff_effectiveHamiltonian_one_dim`: `H̄` is `C¹` (it is convex and,
  by Lemma 6.23, differentiable everywhere, and a convex function of one variable that is
  differentiable everywhere has a continuous derivative, by monotonicity and Darboux's theorem);
* `PDEBase.HamiltonJacobi.upper_bound_one_dim`: `u^ε ≤ u + C ε` with `C` depending on `H` and
  `K` only, by Corollary 6.21 in its quantitative form and Lemma 6.23.
-/

set_option autoImplicit false

open Set Filter Topology AnalysisBase.Domains
open scoped NNReal

namespace PDEBase.HamiltonJacobi

/-- A convex function `ℝ → ℝ` that is differentiable everywhere is `C¹`. -/
lemma contDiff_one_of_convexOn_differentiable {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) : ContDiff ℝ 1 f := by
  have hmono : Monotone (deriv f) :=
    fun a b hab => hc.monotoneOn_deriv (fun x _ => hd x) (mem_univ a) (mem_univ b) hab
  have hoc : (range (deriv f)).OrdConnected := by
    have := (ordConnected_univ (α := ℝ)).image_deriv (f := f) (fun x _ => hd x)
    simpa using this
  have : (range (deriv f)).OrdConnected := hoc
  let g : ℝ → range (deriv f) := fun x => ⟨deriv f x, mem_range_self x⟩
  have hgm : Monotone g := fun a b hab => hmono hab
  have hgs : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hgc : Continuous g := hgm.continuous_of_surjective hgs
  have hcont : Continuous (deriv f) := continuous_subtype_val.comp hgc
  exact contDiff_one_iff_deriv.mpr ⟨hd, hcont⟩

/-- **`H̄` is `C¹` in dimension one** (Tran, line 1225, Exercise `exercise H bar C^1`): it is
convex and, by `backwardCharacteristic_rate_one_dim`, differentiable at every point. -/
theorem contDiff_effectiveHamiltonian_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (h623 : ∀ p : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (effectiveHamiltonian hH) p ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
        (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
        Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
        ∀ t : ℝ, t < 0 →
          ‖t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ 1 / (-t)) :
    ContDiff ℝ 1 (effectiveHamiltonian hH) := by
  have hconv : ConvexOn ℝ Set.univ (effectiveHamiltonian hH) :=
    hH.convexOn_effectiveHamiltonian fun y => IsTonelliHamiltonian.convexOn hH hT y
  have hdiff : Differentiable ℝ (effectiveHamiltonian hH) :=
    fun p => (h623 p).1
  let F : ℝ → ℝ := fun r => effectiveHamiltonian hH (e r)
  have hel : IsLinearMap ℝ e := ⟨fun a b => by simp [e, add_smul], fun c a => by
    simp [e, smul_smul]⟩
  have hFc : ConvexOn ℝ Set.univ F :=
    hconv.comp_linearMap ⟨⟨e, hel.map_add⟩, hel.map_smul⟩
  have hFd : Differentiable ℝ F := fun r =>
    (hdiff (e r)).comp r (hasDerivAt_e r).differentiableAt
  have hF1 := contDiff_one_of_convexOn_differentiable hFc hFd
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have : effectiveHamiltonian hH = fun x => F (x 0) := by
    funext x
    simp only [F]
    rw [← eq_e x]
  rw [this]
  exact hF1.comp hproj

/-- **The one-dimensional upper bound** (Corollary 6.21 with Lemma 6.23): in dimension one there
is a constant `C ≥ 0`, depending only on `H` and `K`, with `u^ε ≤ u + C ε` for every bounded
`K`-Lipschitz initial datum. -/
theorem upper_bound_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (h623 : ∀ p : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (effectiveHamiltonian hH) p ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
        (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
        Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
        ∀ t : ℝ, t < 0 →
          ‖t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ 1 / (-t))
    (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ), Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ →
      ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
        (fun _ x ℓ => H (ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) (uE ε)) →
      (∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x) →
      (∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε)) →
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) u →
      (∀ x, u (0, x) = u₀ x) → IsBoundedLipschitzOnStrips u →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, uE ε (t, x) ≤ u (t, x) + C * ε := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_uniform_spatial_lipschitz hH K
  obtain ⟨M, hM0, hM⟩ := cell_solution_oscillation_bound hH (K : ℝ)
  refine ⟨upperConst 1 K 1 M Λ, upperConst_nonneg K.coe_nonneg zero_le_one hM0 hΛ0, ?_⟩
  intro u₀ hb hL uE u hsol hinit hstrip hu hu_init hu_strip
  exact upper_bound_quantitative hH hT (contDiff_effectiveHamiltonian_one_dim hH hT h623) hb hL
    1 M Λ zero_le_one hM0 hΛ0 hsol hinit hstrip hu hu_init hu_strip
    (hΛ u₀ hb hL uE hsol hinit hstrip) hM (fun p _ => by
      obtain ⟨v, hv, hvp, hcell⟩ := isCellConstant_effectiveHamiltonian hH p
      obtain ⟨ξ, hξ⟩ := exists_isBackwardCharacteristic hH hT hv hvp hcell 0
      exact ⟨v, 0, ξ, hv, hvp, hcell, hξ, fun s hs => by
        have := (h623 p).2 v 0 ξ hv hvp hcell hξ s hs
        simpa [one_div] using this⟩)

end PDEBase.HamiltonJacobi
