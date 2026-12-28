/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.PlaneBridge
import AnalysisBase.BoundedVariation.DeformationLipschitz

/-!
# The compact embedding of `BD(Ω)` into `L¹` on a Lipschitz domain of the plane

The library proves `BD(Ω) ↪ L¹(Ω)` compact for bounded Lipschitz domains of `ℝ^{n+1}`
(`AnalysisBase.BoundedVariation.bd_compact_embedding`). Here the fields are pairs of functions on
`ℝ × ℝ` with the challenge's `bdNorm`, and the domain has the challenge's `HasLipschitzBoundary`;
`PlaneBridge` transports both.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- **Compactness of `BD(Ω) ↪ L¹(Ω)`** (used at lines 1005 and 1268 of
`main_lipschitz_final.tex`), for fields `(w₁ₖ, w₂ₖ)` of the plane bounded in `bdNorm`. -/
theorem bd_compact_plane {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {w₁ w₂ : ℕ → ℝ × ℝ → ℝ} (h₁ : ∀ k, IntegrableOn (w₁ k) Ω)
    (h₂ : ∀ k, IntegrableOn (w₂ k) Ω) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbd : ∀ k, bdNorm Ω (w₁ k) (w₂ k) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v₁ v₂ : ℝ × ℝ → ℝ, IntegrableOn v₁ Ω ∧ IntegrableOn v₂ Ω ∧
      Tendsto (fun k => ∫ p in Ω, √((w₁ (φ k) p - v₁ p) ^ 2 + (w₂ (φ k) p - v₂ p) ^ 2))
        atTop (𝓝 0) := by
  have hΩ' : IsOpen (toPlane '' Ω) := toPlaneCE.toHomeomorph.isOpenMap Ω hΩ
  have hb' : Bornology.IsBounded (toPlane '' Ω) :=
    (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane).lipschitzWith.isBounded_image hb
  have hL' := hasLipschitzBoundary_toPlane hL
  have hdef : ∀ k, AnalysisBase.BoundedVariation.deformationVariation (toPlane '' Ω)
      (fieldOf (w₁ k) (w₂ k)) ≤ C := fun k =>
    (deformationVariation_le Ω (w₁ k) (w₂ k)).trans
      ((le_add_self : symGradVariation Ω (w₁ k) (w₂ k) ≤ bdNorm Ω (w₁ k) (w₂ k)).trans (hbd k))
  have hu : ∀ k, AnalysisBase.BoundedVariation.MemBD (toPlane '' Ω) (fieldOf (w₁ k) (w₂ k)) :=
    fun k => ⟨integrable_fieldOf (h₁ k) (h₂ k), (hdef k).trans_lt hC⟩
  have hbd' : ∀ k, AnalysisBase.BoundedVariation.bdNorm (toPlane '' Ω) (fieldOf (w₁ k) (w₂ k)) ≤
      C := fun k => by
    unfold AnalysisBase.BoundedVariation.bdNorm
    rw [eLpNorm_fieldOf (h₁ k) (h₂ k)]
    exact (add_le_add le_rfl (deformationVariation_le Ω (w₁ k) (w₂ k))).trans (hbd k)
  obtain ⟨φ, hφ, v, hv, hlim⟩ := AnalysisBase.BoundedVariation.bd_compact_embedding hΩ' hb' hL' hu
    hC hbd'
  have hvi : Integrable (fun p => v (toPlane p)) (volume.restrict Ω) :=
    (integrable_image_iff Ω v).1 hv.1
  have hv1 : IntegrableOn (fun p => v (toPlane p) 0) Ω :=
    ContinuousLinearMap.integrable_comp (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) hvi
  have hv2 : IntegrableOn (fun p => v (toPlane p) 1) Ω :=
    ContinuousLinearMap.integrable_comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) hvi
  refine ⟨φ, hφ, fun p => v (toPlane p) 0, fun p => v (toPlane p) 1, hv1, hv2, ?_⟩
  have key : ∀ k, eLpNorm (fieldOf (w₁ (φ k)) (w₂ (φ k)) - v) 1 (volume.restrict (toPlane '' Ω)) =
      ENNReal.ofReal (∫ p in Ω, √((w₁ (φ k) p - v (toPlane p) 0) ^ 2 +
        (w₂ (φ k) p - v (toPlane p) 1) ^ 2)) := by
    intro k
    have hint : IntegrableOn (fun p => √((w₁ (φ k) p - v (toPlane p) 0) ^ 2 +
        (w₂ (φ k) p - v (toPlane p) 1) ^ 2)) Ω :=
      integrableOn_sqrt ((h₁ (φ k)).sub hv1) ((h₂ (φ k)).sub hv2)
    rw [eLpNorm_one_eq_lintegral_enorm
      ((integrable_fieldOf (h₁ (φ k)) (h₂ (φ k))).sub hv.1).aestronglyMeasurable,
      lintegral_image, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun p => Real.sqrt_nonneg _)]
    refine lintegral_congr fun p => ?_
    rw [← ofReal_norm]
    congr 1
    rw [Pi.sub_apply, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, fieldOf_toPlane]
  have h0 : Tendsto (fun k => ENNReal.ofReal (∫ p in Ω, √((w₁ (φ k) p - v (toPlane p) 0) ^ 2 +
        (w₂ (φ k) p - v (toPlane p) 1) ^ 2))) atTop (𝓝 0) := by
    simpa only [key] using hlim
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  simpa [Function.comp_def, ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.sqrt_nonneg _)]
    using h1

end Coerc

end CrowdCollision
