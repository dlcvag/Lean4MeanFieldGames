/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVLocal
import AnalysisBase.BoundedVariation.CylinderBVLocalSpace
import AnalysisBase.BoundedVariation.CylinderBVMax

/-!
# Locality for ordered pairs, and the a.c. part of the maximum

* `AnalysisBase.BoundedVariation.HasAnisotropicBV.locality_of_le`: if `u ≤ v` and `u = v` almost
  everywhere on a set `A`, then the densities of the absolutely continuous time derivatives and the
  spatial gradients of `u` and `v` agree almost everywhere on `A` (the locality used in
  `hjb-sub-under-value` of Gomes and Üçer, for the order `ũ ≥ u`).
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.max_rnDeriv_mem`: for the maximum `ũ` of
  `u₁, u₂`, almost everywhere `(ũ_t^ac, Dũ) = ((u₁)_t^ac, Du₁)` or `((u₂)_t^ac, Du₂)`
  (formula `maxuDt-conv.comb` in the proof of `max-of-subsolutions`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Order

variable {d : ℕ} {T : ℝ} {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g g' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ τ' : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- **Locality of the absolutely continuous time derivative and of the gradient, ordered case.** -/
theorem HasAnisotropicBV.locality_of_le (hu : HasAnisotropicBV T u g τ)
    (hv : HasAnisotropicBV T v g' τ') (huv : ∀ᵐ z ∂cylinderMeasure d T, u z ≤ v z)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : NullMeasurableSet A (cylinderMeasure d T))
    (hAe : ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → u z = v z) :
    ∀ᵐ z ∂cylinderMeasure d T, z ∈ A →
      τ'.rnDeriv (cylinderMeasure d T) z = τ.rnDeriv (cylinderMeasure d T) z ∧ g' z = g z := by
  set μ := cylinderMeasure d T with hμ
  obtain ⟨A', hAA', hA'm, hA'ae⟩ := hA.exists_measurable_superset_ae_eq
  have hd := HasAnisotropicBV.lincomb 1 (-1) hv hu
  have hf0 : ∀ᵐ z ∂μ, 0 ≤ 1 * v z + -1 * u z := huv.mono fun z hz => by linarith
  have hfA' : ∀ᵐ z ∂μ, z ∈ A' → 1 * v z + -1 * u z = 0 := by
    filter_upwards [hAe, hA'ae.mem_iff] with z h1 h2 hz
    have := h1 (h2.mp hz)
    linarith
  have hrn := rnDeriv_eq_zero_of_nonneg hd.1 hd.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hf0 hA'm hfA'
  have hgr := gradient_eq_zero_of_nonneg hd.2.2.2.2.2 hf0 hfA'
  have hlin : (((1 : ℝ) • τ' + (-1 : ℝ) • τ).rnDeriv μ) =ᵐ[μ]
      (1 : ℝ) • τ'.rnDeriv μ + (-1 : ℝ) • τ.rnDeriv μ := by
    have h1 := SignedMeasure.rnDeriv_add ((1 : ℝ) • τ') ((-1 : ℝ) • τ) μ
    have h2 := SignedMeasure.rnDeriv_smul τ' μ (1 : ℝ)
    have h3 := SignedMeasure.rnDeriv_smul τ μ (-1 : ℝ)
    filter_upwards [h1, h2, h3] with z a b c
    rw [a, Pi.add_apply, b, c]
    rfl
  filter_upwards [hrn, hgr, hlin] with z h1 h2 h3 hzA
  have hzA' : z ∈ A' := hAA' hzA
  have e1 := h1 hzA'
  have e2 := h2 hzA'
  rw [h3] at e1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1
  refine ⟨by linarith, ?_⟩
  simp only [one_smul, neg_smul] at e2
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e2)

/-- **The absolutely continuous part and the gradient of a maximum** (the formula
`maxuDt-conv.comb` of the paper): almost everywhere they are those of `u₁` or those of `u₂`. -/
theorem HasAnisotropicBV.max_rnDeriv_mem {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ₁ τ₂ τm : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (h₁ : HasAnisotropicBV T u₁ g₁ τ₁) (h₂ : HasAnisotropicBV T u₂ g₂ τ₂)
    (hm : HasAnisotropicBV T (fun z => max (u₁ z) (u₂ z)) (maxGrad u₁ u₂ g₁ g₂) τm) :
    ∀ᵐ z ∂cylinderMeasure d T,
      (τm.rnDeriv (cylinderMeasure d T) z = τ₁.rnDeriv (cylinderMeasure d T) z ∧
        maxGrad u₁ u₂ g₁ g₂ z = g₁ z) ∨
      (τm.rnDeriv (cylinderMeasure d T) z = τ₂.rnDeriv (cylinderMeasure d T) z ∧
        maxGrad u₁ u₂ g₁ g₂ z = g₂ z) := by
  set μ := cylinderMeasure d T with hμ
  have hu₁ : Integrable u₁ μ := h₁.2.1
  have hu₂ : Integrable u₂ μ := h₂.2.1
  have hA1 : NullMeasurableSet {z | u₂ z < u₁ z} μ :=
    nullMeasurableSet_lt hu₂.aemeasurable hu₁.aemeasurable
  have hA2 : NullMeasurableSet {z | ¬ u₂ z < u₁ z} μ := hA1.compl
  have l1 := HasAnisotropicBV.locality_of_le h₁ hm
    (Eventually.of_forall fun z => le_max_left _ _) hA1
    (Eventually.of_forall fun z hz => by
      have : u₂ z < u₁ z := hz
      simp [max_eq_left this.le])
  have l2 := HasAnisotropicBV.locality_of_le h₂ hm
    (Eventually.of_forall fun z => le_max_right _ _) hA2
    (Eventually.of_forall fun z hz => by
      have : ¬ u₂ z < u₁ z := hz
      simp [max_eq_right (not_lt.mp this)])
  filter_upwards [l1, l2] with z a b
  by_cases hc : u₂ z < u₁ z
  · exact Or.inl (a hc)
  · exact Or.inr (b hc)

end Order

end

end AnalysisBase.BoundedVariation
