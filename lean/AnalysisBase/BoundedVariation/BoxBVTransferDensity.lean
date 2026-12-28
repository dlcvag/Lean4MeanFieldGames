/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVTransferMaxLower
import AnalysisBase.BoundedVariation.CylinderBVLocalMax

/-!
# Transfer to the box: densities, locality, the formula for the maximum

The Lebesgue decomposition of a time measure commutes with the pull back to the central cell and
with the extension: the density of the absolutely continuous part of `boxPullSigned σ` is the
density of `σ` composed with the central cell map, and the density of `boxExtSigned τ` composed
with the central cell map is the density of `τ`. With this the locality theorem of the periodic
library (`HasAnisotropicBV.locality_of_le`, `main.tex` 1321-1330, `eq:local`) is a theorem about
`HasBoxBV`.

* `rnDeriv_boxPullSigned`, `boxPullSigned_boxExtSigned`, `rnDeriv_boxExtSigned`: the dictionary.
* `HasBoxBV.locality_of_le`: **locality of the absolutely continuous part**, ordered case.
* `HasBoxBV.max_rnDeriv`: **the formula for the density of the maximum** (`maxuDt-conv.comb`):
  almost everywhere the density of the time measure of `max u₁ u₂` is that of `u₁` on
  `{u₂ < u₁}` and that of `u₂` elsewhere.
* `HasBoxBV.exists_max_full`: existence, lower bound, nonnegative singular part and the formula,
  for one time measure.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Dictionary

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

local instance (ν : Measure (ℝ × UnitAddTorus (Fin N))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxPullPos a b ν) := isFiniteMeasure_boxPullPos ν

/-- The pull back is additive. -/
theorem boxPullSigned_add (hlt : ∀ i, a i < b i)
    (σ₁ σ₂ : SignedMeasure (ℝ × UnitAddTorus (Fin N))) :
    boxPullSigned a b (σ₁ + σ₂) = boxPullSigned a b σ₁ + boxPullSigned a b σ₂ := by
  ext A hA
  rw [boxPullSigned_apply hlt _ hA, VectorMeasure.add_apply, VectorMeasure.add_apply,
    boxPullSigned_apply hlt _ hA, boxPullSigned_apply hlt _ hA, mul_add]

/-- The pull back of a measure with density. -/
theorem boxPullSigned_withDensity (hlt : ∀ i, a i < b i) {f : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hf : Integrable f (cylinderMeasure N T)) :
    boxPullSigned a b ((cylinderMeasure N T).withDensityᵥ f) =
      (boxCylinderMeasure a b T).withDensityᵥ (fun w => f (boxCylCellQuot a b 0 w)) := by
  ext A hA
  have hf0 := integrable_cell_of_integrable (a := a) (b := b) hlt hf zero_mem_rightSigns
  have hB : MeasurableSet (centralStrip a b ∩ boxPullMap a b ⁻¹' A) :=
    measurableSet_centralStrip.inter (measurable_boxPullMap hA)
  rw [boxPullSigned_apply hlt _ hA, withDensityᵥ_apply hf hB, withDensityᵥ_apply hf0 hA,
    integral_pull_withDensity hlt hf hA]

/-- The pull back keeps a signed measure singular. -/
theorem mutuallySingular_boxPullSigned (hlt : ∀ i, a i < b i)
    {s : SignedMeasure (ℝ × UnitAddTorus (Fin N))}
    (h : s ⟂ᵥ (cylinderMeasure N T).toENNRealVectorMeasure) :
    boxPullSigned a b s ⟂ᵥ (boxCylinderMeasure a b T).toENNRealVectorMeasure := by
  obtain ⟨S₀, hS₀, h1, h2⟩ := h
  refine ⟨boxCylCellQuot a b 0 ⁻¹' S₀, measurable_boxCylCellQuot 0 hS₀, fun t ht => ?_,
    fun t ht => ?_⟩
  · by_cases hmt : MeasurableSet t
    · rw [boxPullSigned_apply hlt s hmt]
      have : s (centralStrip a b ∩ boxPullMap a b ⁻¹' t) = 0 := by
        refine h1 _ fun z hz => ?_
        have := ht hz.2
        simpa [boxCylCellQuot_zero_boxPullMap hlt] using this
      rw [this, mul_zero]
    · exact VectorMeasure.not_measurable _ hmt
  · by_cases hmt : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hmt]
      have hS : (cylinderMeasure N T) S₀ᶜ = 0 := by
        have := h2 S₀ᶜ subset_rfl
        rwa [Measure.toENNRealVectorMeasure_apply_measurable hS₀.compl] at this
      have h3 := map_boxCylCellQuot_le (T := T) hlt (zero_mem_rightSigns (N := N))
      have h4 : (boxCylinderMeasure a b T) (boxCylCellQuot a b 0 ⁻¹' S₀ᶜ) = 0 := by
        have := h3 S₀ᶜ
        rw [Measure.map_apply (measurable_boxCylCellQuot 0) hS₀.compl, Measure.smul_apply, hS,
          smul_zero] at this
        exact le_antisymm this bot_le
      refine measure_mono_null (fun w hw => ?_) h4
      have := ht hw
      simpa using this
    · exact VectorMeasure.not_measurable _ hmt

/-- **The density of the pull back is the pulled back density.** -/
theorem rnDeriv_boxPullSigned (hlt : ∀ i, a i < b i)
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin N))) :
    (fun w => σ.rnDeriv (cylinderMeasure N T) (boxCylCellQuot a b 0 w)) =ᵐ[boxCylinderMeasure a b T]
      (boxPullSigned a b σ).rnDeriv (boxCylinderMeasure a b T) := by
  have hint := SignedMeasure.integrable_rnDeriv σ (cylinderMeasure N T)
  have hdec := (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := σ)
    (μ := cylinderMeasure N T)).symm
  have hadd : boxPullSigned a b σ = boxPullSigned a b (σ.singularPart (cylinderMeasure N T)) +
      (boxCylinderMeasure a b T).withDensityᵥ
        (fun w => σ.rnDeriv (cylinderMeasure N T) (boxCylCellQuot a b 0 w)) := by
    conv_lhs => rw [hdec]
    rw [boxPullSigned_add hlt, boxPullSigned_withDensity hlt hint]
  exact SignedMeasure.eq_rnDeriv _ _ (integrable_cell_of_integrable hlt hint zero_mem_rightSigns)
    (mutuallySingular_boxPullSigned hlt (SignedMeasure.mutuallySingular_singularPart σ _)) hadd

/-- A signed measure carried by a measurable set does not see sets outside it. -/
theorem signed_eq_of_agree {X : Type*} [MeasurableSpace X] {τ : SignedMeasure X} {Q C D : Set X}
    (hQ : MeasurableSet Q) (hτ : τ.variation Qᶜ = 0) (hC : MeasurableSet C)
    (hD : MeasurableSet D) (h : ∀ w ∈ Q, w ∈ C ↔ w ∈ D) : τ C = τ D := by
  have key : ∀ E : Set X, E ⊆ Qᶜ → τ E = 0 := fun E hE => by
    have h0 : τ.variation E = 0 := measure_mono_null hE hτ
    have h1 := τ.enorm_measure_le_variation E
    rw [h0, nonpos_iff_eq_zero, enorm_eq_zero] at h1
    exact h1
  have hsplit : ∀ E : Set X, MeasurableSet E → τ E = τ (E ∩ Q) := fun E hE => by
    have hu : E = (E ∩ Q) ∪ (E \ Q) := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx]
    have hd : Disjoint (E ∩ Q) (E \ Q) :=
      Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
    conv_lhs => rw [hu]
    rw [VectorMeasure.of_union hd (hE.inter hQ) (hE.diff hQ),
      key (E \ Q) (fun x hx => hx.2), add_zero]
  rw [hsplit C hC, hsplit D hD]
  congr 1
  ext w
  exact ⟨fun hw => ⟨(h w hw.2).1 hw.1, hw.2⟩, fun hw => ⟨(h w hw.2).2 hw.1, hw.2⟩⟩

/-- **Pulling back the extension of a time measure carried by the open cylinder gives it back.** -/
theorem boxPullSigned_boxExtSigned (hlt : ∀ i, a i < b i) {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hτ : τ.variation (boxCylinder a b T)ᶜ = 0) :
    boxPullSigned a b (boxExtSigned a b τ) = τ := by
  have hab : a ≤ b := fun i => (hlt i).le
  have hpv : 0 < periodVol a b := periodVol_pos hlt
  ext A hA
  have hB : MeasurableSet (centralStrip a b ∩ boxPullMap a b ⁻¹' A) :=
    measurableSet_centralStrip.inter (measurable_boxPullMap hA)
  rw [boxPullSigned_apply hlt _ hA, boxExtSigned_apply hlt τ hB]
  have hz : ∀ s ∈ rightSigns N, s ≠ 0 →
      τ (boxCylCellQuot a b s ⁻¹' (centralStrip a b ∩ boxPullMap a b ⁻¹' A)) = 0 := by
    intro s hs hne
    have hsub : boxCylCellQuot a b s ⁻¹' (centralStrip a b ∩ boxPullMap a b ⁻¹' A) ⊆
        (boxCylinder a b T)ᶜ := by
      intro w hw hwQ
      -- a point of the cylinder is not sent into the central strip by another cell
      have hcs := hw.1
      have hcoord : cellCoord a b (boxCellQuot a b s w.2) = boxCellMap a b s w.2 :=
        cubeAffine_cubeSecIco_cell hlt hs hwQ.2
      have h1 : boxCellMap a b s w.2 ∈ boxOpen a b := by
        have : boxCellQuot a b s w.2 ∈ centralTorus a b := hcs.2
        rw [centralTorus, mem_preimage, hcoord] at this
        exact this
      have h2 : boxCellMap a b s w.2 ∈ boxCell a b s := boxCellMap_mem_boxCell hwQ.2
      have h3 : boxOpen a b = boxCell a b (0 : Fin N → SignType) := by
        ext x; simp [boxOpen, boxCell, cellInterval]
      rw [h3] at h1
      exact (Set.disjoint_left.1 (boxCell_disjoint hab hne.symm) h1) h2
    have h0 : τ.variation (boxCylCellQuot a b s ⁻¹' (centralStrip a b ∩ boxPullMap a b ⁻¹' A)) =
        0 := measure_mono_null hsub hτ
    have h1 := τ.enorm_measure_le_variation
      (boxCylCellQuot a b s ⁻¹' (centralStrip a b ∩ boxPullMap a b ⁻¹' A))
    rw [h0, nonpos_iff_eq_zero, enorm_eq_zero] at h1
    exact h1
  rw [Finset.sum_eq_single (0 : Fin N → SignType) hz (fun h => absurd zero_mem_rightSigns h),
    ← mul_assoc, mul_inv_cancel₀ hpv.ne', one_mul]
  refine signed_eq_of_agree (measurableSet_boxCylinder a b T) hτ
    (measurable_boxCylCellQuot 0 hB) hA fun w hw => ?_
  have hcs := boxCylCellQuot_zero_mem_centralStrip hlt hw.2
  simp only [mem_preimage, mem_inter_iff, hcs, true_and, boxPullMap_boxCylCellQuot_zero hlt hw.2]

/-- **The density of the extension, composed with the central cell map, is the density.** -/
theorem rnDeriv_boxExtSigned (hlt : ∀ i, a i < b i) {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hτ : τ.variation (boxCylinder a b T)ᶜ = 0) :
    (fun w => (boxExtSigned a b τ).rnDeriv (cylinderMeasure N T) (boxCylCellQuot a b 0 w))
      =ᵐ[boxCylinderMeasure a b T] τ.rnDeriv (boxCylinderMeasure a b T) := by
  have := rnDeriv_boxPullSigned (T := T) hlt (boxExtSigned a b τ)
  rwa [boxPullSigned_boxExtSigned hlt hτ] at this

end Dictionary

section Locality

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}
  {u v u₁ u₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
  {g g' g₁ g₂ G : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {τ τ' τ₁ τ₂ τm : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {u0 uEnd v0 vEnd u0₁ u0₂ uEnd₁ uEnd₂ m0 mE : (Fin (n + 1) → ℝ) → ℝ}
  {uLat vLat uLat₁ uLat₂ mL : ℝ × (Fin (n + 1) → ℝ) → ℝ}

theorem quasiMeasurePreserving_boxExtMap (hlt : ∀ i, a i < b i) :
    QuasiMeasurePreserving (boxExtMap a b) (cylinderMeasure (n + 1) T)
      (boxCylinderMeasure a b T) :=
  ⟨measurable_boxExtMap fun i => (hlt i).le, by
    rw [map_boxExtMap hlt]; exact Measure.smul_absolutelyContinuous⟩

/-- **Locality of the absolutely continuous part of the time derivative and of the gradient,
ordered case** (`main.tex` 1321-1330, `eq:local`; `gap:localization`). If `u ≤ v` almost
everywhere and `u = v` almost everywhere on a set `A`, the densities of the absolutely continuous
parts of the time measures, and the gradients, agree almost everywhere on `A`. -/
theorem HasBoxBV.locality_of_le (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (hu : HasBoxBV a b T u g τ u0 uEnd uLat) (hv : HasBoxBV a b T v g' τ' v0 vEnd vLat)
    (huv : ∀ᵐ z ∂boxCylinderMeasure a b T, u z ≤ v z)
    {A : Set (ℝ × (Fin (n + 1) → ℝ))} (hA : NullMeasurableSet A (boxCylinderMeasure a b T))
    (hAe : ∀ᵐ z ∂boxCylinderMeasure a b T, z ∈ A → u z = v z) :
    ∀ᵐ z ∂boxCylinderMeasure a b T, z ∈ A →
      τ'.rnDeriv (boxCylinderMeasure a b T) z = τ.rnDeriv (boxCylinderMeasure a b T) z ∧
        ∀ i, g' z i = g z i := by
  have hqmp := quasiMeasurePreserving_boxExtMap (T := T) hlt
  have loc := HasAnisotropicBV.locality_of_le (hu.hasAnisotropicBV_ext hlt hT)
    (hv.hasAnisotropicBV_ext hlt hT) (hqmp.ae huv) (hA.preimage hqmp) (hqmp.ae hAe)
  filter_upwards [ae_boxCylCellQuot hlt loc zero_mem_rightSigns,
    rnDeriv_boxExtSigned hlt hu.variation_compl_eq_zero,
    rnDeriv_boxExtSigned hlt hv.variation_compl_eq_zero,
    ae_mem_cell (a := a) (b := b) (T := T) (fun z => z.2 ∈ boxOpen a b) (fun z hz => hz.2)]
    with w hl h1 h2 hw' hwA
  have hl' := hl (show boxExtMap a b (boxCylCellQuot a b 0 w) ∈ A by
    rw [boxExtMap_cell hlt zero_mem_rightSigns hw']; exact hwA)
  refine ⟨by rw [← h1, ← h2]; exact hl'.1, fun i => ?_⟩
  have := congrArg (fun x => x i) hl'.2
  simp only [boxExtGrad_cell hlt _ zero_mem_rightSigns hw', boxCellSign_zero] at this
  have hP : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
  have := mul_left_cancel₀ hP this
  linarith

/-- **The formula for the density of the maximum** (`maxuDt-conv.comb`, `gap:maximum`). If `m` is
the maximum of two `HasBoxBV` functions and `τm` its time measure, then almost everywhere the
density of the absolutely continuous part of `τm` is that of `τ₁` on `{u₂ < u₁}` and that of `τ₂`
elsewhere, and the gradient of `m` is `boxMaxGrad`. -/
theorem HasBoxBV.max_rnDeriv (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h₁ : HasBoxBV a b T u₁ g₁ τ₁ u0₁ uEnd₁ uLat₁) (h₂ : HasBoxBV a b T u₂ g₂ τ₂ u0₂ uEnd₂ uLat₂)
    (hm : HasBoxBV a b T (fun z => max (u₁ z) (u₂ z)) G τm m0 mE mL) :
    ∀ᵐ z ∂boxCylinderMeasure a b T,
      τm.rnDeriv (boxCylinderMeasure a b T) z = boxMaxDensity u₁ u₂
        (τ₁.rnDeriv (boxCylinderMeasure a b T)) (τ₂.rnDeriv (boxCylinderMeasure a b T)) z ∧
      ∀ i, G z i = boxMaxGrad u₁ u₂ g₁ g₂ z i := by
  have hA1 : NullMeasurableSet {z | u₂ z < u₁ z} (boxCylinderMeasure a b T) :=
    nullMeasurableSet_lt h₂.integrable_u.aemeasurable h₁.integrable_u.aemeasurable
  have l1 := HasBoxBV.locality_of_le hlt hT h₁ hm
    (Eventually.of_forall fun z => le_max_left _ _) hA1
    (Eventually.of_forall fun z hz => by
      have : u₂ z < u₁ z := hz
      simp [max_eq_left this.le])
  have l2 := HasBoxBV.locality_of_le hlt hT h₂ hm
    (Eventually.of_forall fun z => le_max_right _ _) hA1.compl
    (Eventually.of_forall fun z hz => by
      have : ¬ u₂ z < u₁ z := hz
      simp [max_eq_right (not_lt.mp this)])
  filter_upwards [l1, l2] with z a b
  by_cases hc : u₂ z < u₁ z
  · obtain ⟨c1, c2⟩ := a hc
    refine ⟨by simp [boxMaxDensity, hc, c1], fun i => ?_⟩
    simp [boxMaxGrad, hc, c2 i]
  · obtain ⟨c1, c2⟩ := b hc
    refine ⟨by simp [boxMaxDensity, hc, c1], fun i => ?_⟩
    simp [boxMaxGrad, hc, c2 i]

/-- **The maximum of two `HasBoxBV` functions: existence, lower bound, nonnegative singular part,
density bound** (`gap:maximum`). If the singular parts of `τ₁` and `τ₂` are nonnegative, the
maximum is `HasBoxBV` with a time measure `τm` that is bounded below by the pointwise maximum of
the densities, has a nonnegative singular part, and whose density dominates the pointwise maximum
of the densities (with equality, by `max_rnDeriv`). -/
theorem HasBoxBV.exists_max_full (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h₁ : HasBoxBV a b T u₁ g₁ τ₁ u0₁ uEnd₁ uLat₁) (h₂ : HasBoxBV a b T u₂ g₂ τ₂ u0₂ uEnd₂ uLat₂)
    (hs₁ : ∀ A, MeasurableSet A → 0 ≤ τ₁.singularPart (boxCylinderMeasure a b T) A)
    (hs₂ : ∀ A, MeasurableSet A → 0 ≤ τ₂.singularPart (boxCylinderMeasure a b T) A) :
    ∃ (τm : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))) (uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ),
      HasBoxBV a b T (fun z => max (u₁ z) (u₂ z)) (boxMaxGrad u₁ u₂ g₁ g₂) τm
        (fun x => max (u0₁ x) (u0₂ x)) (fun x => max (uEnd₁ x) (uEnd₂ x)) uLat ∧
      (boxCylinderMeasure a b T).withDensityᵥ (boxMaxDensity u₁ u₂
        (τ₁.rnDeriv (boxCylinderMeasure a b T)) (τ₂.rnDeriv (boxCylinderMeasure a b T))) ≤ τm ∧
      (∀ A, MeasurableSet A → 0 ≤ τm.singularPart (boxCylinderMeasure a b T) A) ∧
      boxMaxDensity u₁ u₂ (τ₁.rnDeriv (boxCylinderMeasure a b T))
        (τ₂.rnDeriv (boxCylinderMeasure a b T)) ≤ᵐ[boxCylinderMeasure a b T]
        τm.rnDeriv (boxCylinderMeasure a b T) := by
  obtain ⟨τm, lat, hB, hle⟩ := HasBoxBV.exists_max_ge hlt hT h₁ h₂ hs₁ hs₂
  have hb := integrable_boxMaxDensity h₁.integrable_u h₂.integrable_u
    (SignedMeasure.integrable_rnDeriv τ₁ _) (SignedMeasure.integrable_rnDeriv τ₂ _)
  obtain ⟨h1, h2⟩ := singularPart_nonneg_and_le_rnDeriv τm hb hle
  exact ⟨τm, lat, hB, hle, h1, h2⟩

end Locality

end

end AnalysisBase.BoundedVariation
