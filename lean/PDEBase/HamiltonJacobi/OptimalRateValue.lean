/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateValueAux
import PDEBase.HamiltonJacobi.OptimalRateLegendre
import PDEBase.HamiltonJacobi.CauchyValueViscosity
import PDEBase.HamiltonJacobi.TonelliHamiltonianBasics
import PDEBase.HamiltonJacobi.HomogenizationRate.Lipschitz

/-!
# The solution of the oscillating Cauchy problem is the optimal-control value

For `H` periodic, coercive and Tonelli, `ε > 0` and a bounded `K`-Lipschitz `u₀`, every viscosity
solution `w` of `w_t + H(x/ε, Dw) = 0` in `t > 0` with `w(0, ·) = u₀` that is bounded and
Lipschitz on strips equals the Cauchy value function (Tran, Definition 2.22)
`(t, x) ↦ cauchyValue (L(·/ε, ·)) u₀ x t`, `L = lagrangianOfHamiltonian H`.

The value function is a viscosity solution (`cauchyValue_isViscositySolution`), and it is bounded
and Lipschitz in space and time by `PDEBase.HamiltonJacobi.cauchyValue_lip_bounds`, so uniqueness
on strips applies.

## Main results

* `PDEBase.HamiltonJacobi.solution_eq_cauchyValue`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open PDEBase.Control

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {n : ℕ} {θ : ℝ} {H : Eu n → Eu n → ℝ}

private lemma scaled_hyps (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (ε : ℝ) :
    (∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H (ε⁻¹ • x) p| ≤ M) ∧
    (∀ R > 0, UniformContinuousOn (Function.uncurry fun (x : Eu n) (p : Eu n) => H (ε⁻¹ • x) p)
      (univ ×ˢ Metric.ball (0 : Eu n) R)) ∧
    (∀ x, ConvexOn ℝ univ (H (ε⁻¹ • x))) ∧
    (∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H (ε⁻¹ • x) p) := by
  refine ⟨fun R hR => ?_, fun R hR => ?_, fun x => ?_, fun K => ?_⟩
  · obtain ⟨M, hM⟩ := IsTonelliHamiltonian.bdd_ball hH R hR
    exact ⟨M, fun x p hp => hM _ _ hp⟩
  · have h1 := hH.uniformContinuousOn_ball R
    have hg : UniformContinuous (fun z : Eu n × Eu n => (ε⁻¹ • z.1, z.2)) :=
      ((uniformContinuous_fst).const_smul ε⁻¹).prodMk uniformContinuous_snd
    refine h1.comp hg.uniformContinuousOn ?_
    rintro ⟨x, p⟩ ⟨-, hp⟩
    exact ⟨trivial, hp⟩
  · exact IsTonelliHamiltonian.convexOn hH hT _
  · obtain ⟨R, hR⟩ := IsTonelliHamiltonian.superlinear hH hT K
    exact ⟨R, fun x p hp => hR _ _ hp⟩

/-- The scaled Lagrangian has the growth, upper and continuity properties used for the
regularity of the value function. -/
private lemma scaled_lagrangian_props (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) (ε : ℝ) (K : ℝ) (hK : 0 ≤ K) :
    Continuous (Function.uncurry fun (y v : Eu n) => lagrangianOfHamiltonian H (ε⁻¹ • y) v) ∧
    ∃ C M : ℝ, 0 ≤ C ∧
      (∀ z v, K * ‖v‖ - C ≤ lagrangianOfHamiltonian H (ε⁻¹ • z) v) ∧
      (∀ z v, ‖v‖ ≤ 1 → lagrangianOfHamiltonian H (ε⁻¹ • z) v ≤ M) := by
  obtain ⟨hb, -, hc, hs⟩ := scaled_hyps hH hT ε
  have hP := hT.isPeriodicTonelli hH
  refine ⟨?_, ?_⟩
  · have hLcont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)) := by
      rw [lagrangianOfHamiltonian_eq_hamOfTonelli hP]
      exact (isPeriodicTonelli_hamOfTonelli hP).contDiff.continuous
    exact hLcont.comp ((continuous_fst.const_smul ε⁻¹).prodMk continuous_snd)
  · obtain ⟨R, hR⟩ := lagrangianOfHamiltonian_uniform_superlinear hb hc hs K
    obtain ⟨M₁, hM₁⟩ := lagrangianOfHamiltonian_bounded_on_ball hb hc hs
      (R := max R 1 + 1) (by positivity)
    obtain ⟨M₂, hM₂⟩ := lagrangianOfHamiltonian_bounded_on_ball hb hc hs
      (R := 2) (by norm_num)
    have e : ∀ z v : Eu n, lagrangianOfHamiltonian (fun x => H (ε⁻¹ • x)) z v =
        lagrangianOfHamiltonian H (ε⁻¹ • z) v := fun _ _ => rfl
    simp only [e] at hR hM₁ hM₂
    refine ⟨|K| * (max R 1 + 1) + |M₁|, |M₂|, by positivity, fun z v => ?_, fun z v hv => ?_⟩
    · rcases le_or_gt R ‖v‖ with hRv | hRv
      · have := hR z v hRv
        have : 0 ≤ |K| * (max R 1 + 1) + |M₁| := by positivity
        linarith
      · have h1 := (abs_le.mp (hM₁ z v (by linarith [le_max_left R 1]))).1
        have h2 : K * ‖v‖ ≤ |K| * (max R 1 + 1) := by
          have : ‖v‖ ≤ max R 1 + 1 := by linarith [le_max_left R 1]
          calc K * ‖v‖ ≤ |K| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
            _ ≤ |K| * (max R 1 + 1) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        have h3 := le_abs_self M₁
        linarith
    · exact (le_abs_self _).trans ((hM₂ z v (by linarith)).trans (le_abs_self M₂))

private lemma osc_hb (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) (R : ℝ) :
    ∃ M : ℝ, ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ), ‖p‖ ≤ R →
      |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ M := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
  exact ⟨B, fun x p hp => hB _ _ (by simpa using hp)⟩

private lemma osc_huc (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) (R : ℝ) :
    UniformContinuousOn (Function.uncurry fun (x : Eu n) (p : Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p))
      (univ ×ˢ Metric.closedBall (0 : Eu n →L[ℝ] ℝ) R) := by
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

/-- **The solution of the oscillating Cauchy problem is the optimal-control value.** Let `H` be
periodic, coercive and Tonelli, `ε > 0`, `u₀` bounded and `K`-Lipschitz, and `w` a viscosity
solution of `w_t + H(x/ε, Dw) = 0` in `t > 0`, bounded and Lipschitz on strips, with
`w(0, ·) = u₀`. Then `w(t, x)` is the Cauchy value `cauchyValue L^ε u₀ x t`, `L^ε(y, v) =
L(y/ε, v)`, the infimum of `u₀(γ(0)) + ∫₀ᵗ L(γ/ε, γ')` over the curves `γ` with `γ(t) = x`. -/
theorem solution_eq_cauchyValue (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {ε : ℝ} (hε : 0 < ε)
    {u₀ : Eu n → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀) {w : ℝ × Eu n → ℝ}
    (hsol : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) w)
    (hinit : ∀ x, w (0, x) = u₀ x) (hstrip : IsBoundedLipschitzOnStrips w) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, w (t, x) =
      cauchyValue (fun y v => lagrangianOfHamiltonian H (ε⁻¹ • y) v) u₀ x t := by
  obtain ⟨hb, huc, hc, hs⟩ := scaled_hyps hH hT ε
  obtain ⟨M₀', hM₀'⟩ := hu₀b.exists_norm_le
  have hu₀bdd : ∃ M₀ : ℝ, ∀ z, |u₀ z| ≤ M₀ :=
    ⟨M₀', fun z => by simpa using hM₀' (u₀ z) ⟨z, rfl⟩⟩
  have hu_lb : ∀ z, -M₀' ≤ u₀ z := fun z => by
    have := hM₀' (u₀ z) ⟨z, rfl⟩
    rw [Real.norm_eq_abs] at this
    linarith [(abs_le.mp this).1]
  have hu_lip : ∀ x y, |u₀ x - u₀ y| ≤ K * ‖x - y‖ := fun x y => by
    have := hu₀L.dist_le_mul x y
    simpa [Real.dist_eq, dist_eq_norm] using this
  obtain ⟨hLc, C, M, hC, hgr, hub⟩ := scaled_lagrangian_props hH hT ε K K.coe_nonneg
  obtain ⟨hsp, htm⟩ :=
      cauchyValue_lip_bounds (L := fun y v => lagrangianOfHamiltonian H (ε⁻¹ • y) v)
    (u₀ := u₀) hLc K.coe_nonneg hgr hub hu_lb hu_lip hC
  set V : ℝ × Eu n → ℝ := fun p =>
    cauchyValue (fun y v => lagrangianOfHamiltonian H (ε⁻¹ • y) v) u₀ p.2 p.1 with hVdef
  have hVsol : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) V :=
    (cauchyValue_isViscositySolution (H := fun x q => H (ε⁻¹ • x) q) hb huc hc hs hu₀bdd).1
  have hVinit : ∀ x, V (0, x) = u₀ x := fun x => cauchyValue_zero _ u₀ x
  have hMp : 0 ≤ max M 0 := le_max_right _ _
  have hVstrip : IsBoundedLipschitzOnStrips V := by
    refine isBoundedLipschitzOnStrips_of_lipschitz (g := u₀) (M₀ := M₀')
      (L := K + max M 0 + C) (C := max M 0 + C) (fun x => ?_) (by positivity) (by positivity)
      (fun t ht s hs' x y => ?_) hVinit
    · simpa using hM₀' (u₀ x) ⟨x, rfl⟩
    · have h1 := hsp x y t ht
      have h2 := htm y s t hs' ht
      have e : V (t, x) - V (s, y) = (V (t, x) - V (t, y)) + (V (t, y) - V (s, y)) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have heq := uniqueness_on_strips (osc_hb hH ε) (osc_huc hH ε) hstrip hVstrip hsol hVsol
    (fun x => by rw [hinit, hVinit])
  intro t ht x
  exact heq t ht x

end

end PDEBase.HamiltonJacobi

end
