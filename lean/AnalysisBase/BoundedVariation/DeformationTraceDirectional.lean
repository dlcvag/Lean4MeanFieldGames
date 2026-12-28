/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.SignedIntegral
import AnalysisBase.BoundedVariation.DeformationShift

/-!
# The directional derivative of a component of bounded deformation

For a field `u` with `HasBDDerivative Ω u ε` and a direction `α`, the component `f = ⟨α, u⟩` has
the finite signed measure `αᵀ ε α = ∑ᵢⱼ αᵢ αⱼ εᵢⱼ` as derivative along `α` on `Ω`
(Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, step (2)):
`∫_Ω ⟨α, u⟩ ∂_αφ = - ∫ φ d(αᵀεα)` for every smooth `φ` with compact support in `Ω`
(`HasBDDerivative.directional`). The measure is carried by `Ω`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The directional measure `αᵀ ε α = ∑ᵢⱼ αᵢ αⱼ εᵢⱼ`. -/
def directionalMeasure (ε : Fin d → Fin d → SignedMeasure (E d)) (α : E d) : SignedMeasure (E d) :=
  ∑ i, ∑ j, (α i * α j) • ε i j

/-- The directional measure vanishes on measurable sets disjoint from `Ω`. -/
theorem directionalMeasure_carried {Ω : Set (E d)} {ε : Fin d → Fin d → SignedMeasure (E d)}
    (hε : ∀ i j, (ε i j).variation Ωᶜ = 0) (α : E d) :
    ∀ A, MeasurableSet A → Disjoint A Ω → directionalMeasure ε α A = 0 := by
  intro A hA hdisj
  have h : ∀ i j, ε i j A = 0 := fun i j => by
    have h1 := (ε i j).enorm_measure_le_variation A
    have h2 : (ε i j).variation A ≤ (ε i j).variation Ωᶜ :=
      measure_mono (subset_compl_iff_disjoint_right.2 hdisj)
    rw [hε i j] at h2
    exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1 (h1.trans h2))
  simp [directionalMeasure, h]

/-- A symmetric double sum identity: `(∑ aᵢ Uᵢ)(∑ aⱼ Dⱼ) = ∑ᵢⱼ aᵢ aⱼ (Uᵢ Dⱼ + Uⱼ Dᵢ) / 2`. -/
theorem sum_mul_sum_symm (a U D : Fin d → ℝ) :
    (∑ i, a i * U i) * (∑ j, a j * D j) =
      ∑ i, ∑ j, a i * a j * ((U i * D j + U j * D i) / 2) := by
  have h1 : ∑ i, ∑ j, a i * a j * ((U i * D j + U j * D i) / 2) =
      (∑ i, ∑ j, a i * a j * (U i * D j)) / 2 + (∑ i, ∑ j, a i * a j * (U j * D i)) / 2 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, a i * a j * (U j * D i) = ∑ i, ∑ j, a i * a j * (U i * D j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, Finset.sum_mul_sum]
  simp_rw [mul_mul_mul_comm]
  ring

/-- **The directional derivative of `⟨α, u⟩`.** If `u` has symmetric gradient `ε` on `Ω`, then for
`φ` smooth with compact support in `Ω`,
`∫_Ω ⟨α, u⟩ ∂_αφ = - ∫ φ d(αᵀεα)`. -/
theorem HasBDDerivative.directional {Ω : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (hε : HasBDDerivative Ω u ε) (α : E d)
    {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hin : tsupport φ ⊆ Ω) :
    ∫ x in Ω, ⟪α, u x⟫ * fderiv ℝ φ x α = - jordanIntegral (directionalMeasure ε α) φ := by
  obtain ⟨hu, -, -, -, hmeas⟩ := hε
  have hT := hmeas ⟨φ, hφ, hc, hin⟩
  have hint : ∀ i j, (ε i j).Integrable φ := fun i j => (hT i j).1
  have hint' : (directionalMeasure ε α).Integrable φ :=
    VectorMeasure.Integrable.finsetSum_vectorMeasure fun i _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure fun j _ =>
        (hint i j).smul_vectorMeasure _
  rw [← integral_eq_jordanIntegral _ hint']
  unfold directionalMeasure
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ =>
    VectorMeasure.Integrable.finsetSum_vectorMeasure fun j _ =>
      (hint i j).smul_vectorMeasure _)]
  simp_rw [VectorMeasure.integral_finsetSum_vectorMeasure
    (fun j _ => (hint _ j).smul_vectorMeasure _), VectorMeasure.integral_smul_vectorMeasure,
    smul_eq_mul]
  have hrhs : ∀ i j, ∫ᵛ x, φ x ∂•ε i j = -∫ x in Ω, ((u x).ofLp i * coordDeriv φ j x +
      (u x).ofLp j * coordDeriv φ i x) / 2 := fun i j => by
    have h2 : ∫ x in Ω, ((u x).ofLp i * coordDeriv φ j x + (u x).ofLp j * coordDeriv φ i x) / 2 =
        -∫ᵛ x, φ x ∂•ε i j := (hT i j).2
    linarith
  simp_rw [hrhs, mul_neg, Finset.sum_neg_distrib, neg_neg]
  -- integrability
  have hDc : ∀ j, Continuous fun x => coordDeriv φ j x := fun j =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDb : ∀ j, ∃ B, ∀ x, ‖coordDeriv φ j x‖ ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (hDc j).norm.bounded_above_of_compact_support
      (hc.fderiv_apply ℝ (EuclideanSpace.single j (1 : ℝ))).norm
    exact ⟨B, fun x => by simpa using hB x⟩
  have hui : ∀ i, Integrable (fun x => (u x).ofLp i) (volume.restrict Ω) := fun i =>
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).integrable_comp hu
  have hI : ∀ i j, Integrable (fun x => ((u x).ofLp i * coordDeriv φ j x +
      (u x).ofLp j * coordDeriv φ i x) / 2) (volume.restrict Ω) := fun i j => by
    obtain ⟨Bi, hBi⟩ := hDb i
    obtain ⟨Bj, hBj⟩ := hDb j
    exact (((hui i).mul_bdd (hDc j).aestronglyMeasurable (c := Bj)
      (ae_of_all _ hBj)).add ((hui j).mul_bdd (hDc i).aestronglyMeasurable (c := Bi)
      (ae_of_all _ hBi))).div_const 2
  simp_rw [← integral_const_mul]
  have e : ∀ i : Fin d, ∑ j : Fin d, ∫ x in Ω, α.ofLp i * α.ofLp j * (((u x).ofLp i *
      coordDeriv φ j x + (u x).ofLp j * coordDeriv φ i x) / 2) =
      ∫ x in Ω, ∑ j : Fin d, α.ofLp i * α.ofLp j * (((u x).ofLp i * coordDeriv φ j x +
        (u x).ofLp j * coordDeriv φ i x) / 2) := fun i =>
    (integral_finset_sum _ fun j _ => (hI i j).const_mul _).symm
  simp_rw [e]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    (hI i j).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have h1 : ⟪α, u x⟫ = ∑ i, α.ofLp i * (u x).ofLp i := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : fderiv ℝ φ x α = ∑ j, α.ofLp j * coordDeriv φ j x :=
    clm_apply_eq_sum_coord (fderiv ℝ φ x) α
  rw [h1, h2, sum_mul_sum_symm]

end

end AnalysisBase.BoundedVariation
