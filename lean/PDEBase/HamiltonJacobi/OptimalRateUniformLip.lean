/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.Lipschitz

/-!
# A spatial Lipschitz bound for the oscillating solutions, uniform in the datum

For the solutions `uE ε` of the oscillating Cauchy problem that are bounded and Lipschitz on
every strip, the spatial Lipschitz constant can be chosen depending on `H` and on the Lipschitz
constant `K` of the initial datum only, not on the datum itself nor on `ε`. This is the proof of
`exists_uniform_lipschitz_solution_oscillating`, whose constants are produced from `(H, K)`, and
the identification of `uE ε` with that solution by `uniqueness_on_strips`.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_uniform_spatial_lipschitz`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma uslip_bdd {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ),
      ‖ℓ‖ ≤ R → |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)| ≤ M := by
  intro R
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
  refine ⟨B, fun x ℓ hℓ => hB _ _ ?_⟩
  rwa [LinearIsometryEquiv.norm_map]

private lemma uslip_buc {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) :
    ∀ R : ℝ, 0 < R →
      UniformContinuousOn
        (Function.uncurry fun (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ) =>
          H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ))
        (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) := by
  intro R _
  let Lsmul : Eu n →L[ℝ] Eu n := ε⁻¹ • ContinuousLinearMap.id ℝ (Eu n)
  let ψ : Eu n × (Eu n →L[ℝ] ℝ) → Eu n × Eu n :=
    fun z => (Lsmul z.1, (InnerProductSpace.toDual ℝ (Eu n)).symm z.2)
  have hψ_eq : (fun z : Eu n × (Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • z.1) ((InnerProductSpace.toDual ℝ (Eu n)).symm z.2)) =
      Function.uncurry H ∘ ψ := by
    ext ⟨x, ℓ⟩
    simp [ψ, Lsmul]
  let dualInv := (InnerProductSpace.toDual ℝ (Eu n)).symm
  have hdualInv : UniformContinuous dualInv :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
        LinearIsometryEquiv.norm_map]).uniformContinuous
  have hψ : UniformContinuous ψ :=
    (Lsmul.uniformContinuous.comp uniformContinuous_fst).prodMk
      (hdualInv.comp uniformContinuous_snd)
  have hmaps : MapsTo ψ (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) (univ ×ˢ ball (0 : Eu n) R) := by
    rintro ⟨x, ℓ⟩ ⟨-, hℓ⟩
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff] at hℓ ⊢
    rwa [LinearIsometryEquiv.norm_map]
  rw [show Function.uncurry (fun (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) = Function.uncurry H ∘ ψ from hψ_eq]
  exact (hH.uniformContinuousOn_ball R).comp hψ.uniformContinuousOn hmaps


private lemma oscillating_hb' {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (ε : ℝ) (R : ℝ) :
    ∃ M : ℝ, ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ), ‖p‖ ≤ R →
      |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ M := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
  exact ⟨B, fun x p hp => hB _ _ (by simpa using hp)⟩

private lemma oscillating_huc' {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (ε : ℝ) (R : ℝ) :
    UniformContinuousOn (Function.uncurry fun (x : Eu n) (p : Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p))
      (univ ×ˢ closedBall (0 : Eu n →L[ℝ] ℝ) R) := by
  have h1 := uniformContinuousOn_of_periodic_fst hH.continuous hH.periodic R
  have hg : UniformContinuous (fun z : Eu n × (Eu n →L[ℝ] ℝ) =>
      (ε⁻¹ • z.1, (InnerProductSpace.toDual ℝ (Eu n)).symm z.2)) :=
    ((uniformContinuous_fst).const_smul ε⁻¹).prodMk
      ((InnerProductSpace.toDual ℝ (Eu n)).symm.isometry.uniformContinuous.comp
          uniformContinuous_snd)
  refine h1.comp hg.uniformContinuousOn ?_
  rintro ⟨x, p⟩ ⟨-, hp⟩
  refine ⟨trivial, ?_⟩
  simpa using hp

/-- **Uniform spatial Lipschitz bound**: there is `Λ`, depending only on `H` and `K`, such that
every solution `uE ε` of the oscillating Cauchy problem with a bounded `K`-Lipschitz initial
datum, bounded and Lipschitz on every strip, is `Λ`-Lipschitz in space at every time. -/
theorem exists_uniform_spatial_lipschitz {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (K : ℝ≥0) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ u₀ : Eu n → ℝ, Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ → ∀ uE : ℝ → ℝ × Eu n → ℝ,
      (∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
        (fun _ x ℓ => H (ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (uE ε)) →
      (∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x) →
      (∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε)) →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x y : Eu n,
        |uE ε (t, x) - uE ε (t, y)| ≤ Λ * ‖x - y‖ := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (K : ℝ)
  let C₀ : ℝ := max B 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := hH.coercive C₀
  let L : ℝ := max (K : ℝ) R₀
  have hKL : (K : ℝ) ≤ L := le_max_left _ _
  have hL : 0 ≤ L := K.coe_nonneg.trans hKL
  refine ⟨L, hL, fun u₀ hbd hu₀_lip uE hsol hinit hstrip ε hε t ht x y => ?_⟩
  have hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M := by
    obtain ⟨M, hM⟩ := hbd.exists_norm_le
    exact ⟨M, fun x => hM _ ⟨x, rfl⟩⟩
  have hH_K : ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ),
      ‖p‖ ≤ (K : ℝ) → |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ C₀ := by
    intro x p hp
    have hp' : ‖(InnerProductSpace.toDual ℝ (Eu n)).symm p‖ ≤ (K : ℝ) := by
      rwa [LinearIsometryEquiv.norm_map]
    exact (hB _ _ hp').trans (le_max_left _ _)
  have hLcoer : ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p) := by
    intro x p hp
    have hp' : R₀ ≤ ‖(InnerProductSpace.toDual ℝ (Eu n)).symm p‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact (le_max_right _ _).trans hp
    exact hR₀ _ _ hp'
  obtain ⟨w, hwinit, hwsol, hwlip⟩ := exists_viscositySolution_cauchy_of_lipschitz_data
    (uslip_bdd hH ε) (uslip_buc hH ε) hu₀_bdd hu₀_lip hC₀ hKL hH_K hLcoer
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  have hw_strip := isBoundedLipschitzOnStrips_of_lipschitz hM₀ hL hC₀ hwlip hwinit
  have heq := uniqueness_on_strips (oscillating_hb' hH ε) (oscillating_huc' hH ε)
    (hstrip ε hε) hw_strip (hsol ε hε) hwsol (fun x => by rw [hinit ε hε, hwinit])
  rw [heq t ht x, heq t ht y]
  have := hwlip t ht t ht x y
  simpa using this

end PDEBase.HamiltonJacobi

end
