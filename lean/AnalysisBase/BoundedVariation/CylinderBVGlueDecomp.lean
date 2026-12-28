/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVGlue
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# The Lebesgue decomposition of the glued time measure

`glueMeasure T s K τ b` (the time measure of the translated function glued to a constant, see
`CylinderBVGlue.lean`) has, with respect to the cylinder measure `μ = cylinderMeasure d T`,

* the absolutely continuous density `shiftExtend T s (τ.rnDeriv μ)`:
  `τ^{ac}(t + s, x)` for `t < T - s`, and `0` after;
* the singular part `glueLeft s τ^s + glueAtom T s K b`: the singular part of `τ` restricted to
  `t > s` and translated by `-s`, plus the atom `(K - b) dx ⊗ δ_{T-s}` on the seam, which is
  singular because the seam is a `μ`-null set.

If `τ^s ≥ 0` and `b ≤ K` almost everywhere, the singular part of the glued measure is `≥ 0`.
The same is done for a measure preserving measurable equivalence (the spatial translation).

* `AnalysisBase.BoundedVariation.singularPart_map_equiv`, `rnDeriv_map_equiv`
* `AnalysisBase.BoundedVariation.glueMeasure_singularPart`, `glueMeasure_rnDeriv`
* `AnalysisBase.BoundedVariation.glueMeasure_singularPart_nonneg`
* `AnalysisBase.BoundedVariation.glue_translate_rnDeriv`,
  `glue_translate_singularPart_nonneg`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGluing AnalysisBase.Sobolev.CylinderTranslation
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Equiv

variable {X : Type*} [MeasurableSpace X]

/-- A measure preserving measurable equivalence keeps a signed measure singular. -/
theorem mutuallySingular_map_equiv (e : X ≃ᵐ X) {μ : Measure X}
    (hmp : MeasurePreserving e μ μ) {σ : SignedMeasure X}
    (h : σ ⟂ᵥ μ.toENNRealVectorMeasure) :
    σ.map e ⟂ᵥ μ.toENNRealVectorMeasure := by
  obtain ⟨S, hS, h1, h2⟩ := h
  refine ⟨e.symm ⁻¹' S, e.symm.measurable hS, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hmt : MeasurableSet t
    · rw [VectorMeasure.map_apply _ e.measurable hmt]
      refine h1 _ fun x hx => ?_
      have := ht hx
      simpa using this
    · exact VectorMeasure.not_measurable _ hmt
  · by_cases hmt : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hmt]
      have hSc : μ Sᶜ = 0 := by
        have := h2 Sᶜ subset_rfl
        rwa [Measure.toENNRealVectorMeasure_apply_measurable hS.compl] at this
      have h0 : μ (e.symm ⁻¹' Sᶜ) = 0 := by
        rw [(hmp.symm e).measure_preimage hS.compl.nullMeasurableSet]; exact hSc
      rw [← preimage_compl] at ht
      exact measure_mono_null ht h0
    · exact VectorMeasure.not_measurable _ hmt

/-- The image of a density measure under a measure preserving equivalence. -/
theorem withDensityᵥ_map_equiv (e : X ≃ᵐ X) {μ : Measure X} (hmp : MeasurePreserving e μ μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    (μ.withDensityᵥ f).map e = μ.withDensityᵥ (fun x => f (e.symm x)) := by
  have hf' : Integrable (fun x => f (e.symm x)) μ :=
    (hmp.symm e).integrable_comp_of_integrable hf
  ext A hA
  rw [VectorMeasure.map_apply _ e.measurable hA, withDensityᵥ_apply hf (e.measurable hA),
    withDensityᵥ_apply hf' hA]
  have := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x => f (e.symm x)) A
  simpa using this

variable {μ : Measure X} [SigmaFinite μ]

/-- **Lebesgue decomposition under a measure preserving equivalence** (both parts). -/
theorem map_equiv_decomposition (e : X ≃ᵐ X) (hmp : MeasurePreserving e μ μ)
    (τ : SignedMeasure X) :
    τ.map e = (τ.singularPart μ).map e +
      μ.withDensityᵥ (fun x => τ.rnDeriv μ (e.symm x)) := by
  conv_lhs => rw [← SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)]
  rw [VectorMeasure.map_add,
    withDensityᵥ_map_equiv e hmp (SignedMeasure.integrable_rnDeriv τ μ)]

/-- The singular part of the image is the image of the singular part. -/
theorem singularPart_map_equiv (e : X ≃ᵐ X) (hmp : MeasurePreserving e μ μ)
    (τ : SignedMeasure X) :
    SignedMeasure.singularPart (τ.map e) μ = (τ.singularPart μ).map e :=
  (SignedMeasure.eq_singularPart _ _
    (mutuallySingular_map_equiv e hmp (SignedMeasure.mutuallySingular_singularPart τ μ))
    (map_equiv_decomposition e hmp τ)).symm

/-- The density of the image is the composed density. -/
theorem rnDeriv_map_equiv (e : X ≃ᵐ X) (hmp : MeasurePreserving e μ μ)
    (τ : SignedMeasure X) :
    SignedMeasure.rnDeriv (τ.map e) μ =ᵐ[μ] fun x => τ.rnDeriv μ (e.symm x) :=
  (SignedMeasure.eq_rnDeriv _ _
    ((hmp.symm e).integrable_comp_of_integrable (SignedMeasure.integrable_rnDeriv τ μ))
    (mutuallySingular_map_equiv e hmp (SignedMeasure.mutuallySingular_singularPart τ μ))
    (map_equiv_decomposition e hmp τ)).symm

end Equiv

section Glue

variable {d : ℕ} {T s K : ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem cylinderMeasure_setOf_fst_le_zero (d : ℕ) (T : ℝ) :
    cylinderMeasure d T {z | z.1 ≤ 0} = 0 :=
  measure_mono_null (fun z hz => by
    simp only [openCylinder, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true, not_and,
      not_lt]
    intro h; exact absurd h (not_lt.mpr hz)) (cylinderMeasure_compl_openCylinder d T)

theorem cylinderMeasure_setOf_fst_eq (d : ℕ) (T c : ℝ) :
    cylinderMeasure d T {z | z.1 = c} = 0 := by
  have : {z : ℝ × UnitAddTorus (Fin d) | z.1 = c} =
      {c} ×ˢ (univ : Set (UnitAddTorus (Fin d))) := by
    ext z; simp
  have h0 : (volume.restrict (Ioo 0 T)) {c} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null inter_subset_left (by simp)
  rw [this, cylinderMeasure, Measure.prod_prod, h0, zero_mul]

theorem measurableSet_tail (s : ℝ) : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} :=
  measurableSet_lt measurable_const measurable_fst

/-- Signed measure of a set outside the open cylinder, for a carried measure. -/
theorem apply_eq_zero_of_carried {σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hσ : σ.variation (openCylinder d T)ᶜ = 0) {A : Set (ℝ × UnitAddTorus (Fin d))}
    (hA : MeasurableSet A) (hsub : A ⊆ (openCylinder d T)ᶜ) : σ A = 0 :=
  (VectorMeasure.variation_apply_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ).compl).mp hσ A hsub hA

/-- The translated, restricted singular part is singular. -/
theorem glueLeft_mutuallySingular (hs : 0 ≤ s) {σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hσ : σ.variation (openCylinder d T)ᶜ = 0)
    (h : σ ⟂ᵥ (cylinderMeasure d T).toENNRealVectorMeasure) :
    glueLeft s σ ⟂ᵥ (cylinderMeasure d T).toENNRealVectorMeasure := by
  obtain ⟨S0, hS0, h1, h2⟩ := h
  have hemb := measurableEmbedding_timeSub (d := d) s
  have hSm : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} := measurableSet_tail s
  have hmp := measurePreserving_timeShift (d := d) (T := T) hs
  refine ⟨(fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2)) '' (S0 ∩ {z | s < z.1}) ∪
    {z | T - s ≤ z.1}, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hemb.measurableSet_image.2 (hS0.inter hSm)).union
      (measurableSet_le measurable_const measurable_fst)
  · by_cases hmt : MeasurableSet t
    · unfold glueLeft
      rw [VectorMeasure.map_apply _ hemb.measurable hmt,
        VectorMeasure.restrict_apply _ hSm (hemb.measurable hmt)]
      set B := (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2)) ⁻¹' t ∩ {z | s < z.1}
        with hB
      have hBm : MeasurableSet B := (hemb.measurable hmt).inter hSm
      have hBsub : B \ (B ∩ S0) ⊆ (openCylinder d T)ᶜ := by
        intro z hz
        obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
        have := ht hz1
        simp only [openCylinder, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true, not_and,
          not_lt]
        rcases this with ⟨w, ⟨hw1, hw2⟩⟩ | hw
        · exfalso
          apply hz3
          refine ⟨⟨hz1, hz2⟩, ?_⟩
          have hwz : w = z := by
            have := hw2
            simp only [Prod.mk.injEq] at this
            exact Prod.ext (by linarith [this.1]) this.2
          rw [← hwz]; exact hw1.1
        · intro _; simp only [mem_setOf_eq] at hw; linarith
      have e1 : σ (B ∩ S0) = 0 := h1 _ inter_subset_right
      have e2 : σ (B \ (B ∩ S0)) = 0 := apply_eq_zero_of_carried hσ (hBm.diff (hBm.inter hS0))
        hBsub
      have := VectorMeasure.of_add_of_sdiff (v := σ) (hBm.inter hS0) hBm inter_subset_left
      rw [e1, e2, zero_add] at this
      exact this.symm
    · exact VectorMeasure.not_measurable _ hmt
  · by_cases hmt : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hmt]
      have hSc : cylinderMeasure d T S0ᶜ = 0 := by
        have := h2 S0ᶜ subset_rfl
        rwa [Measure.toENNRealVectorMeasure_apply_measurable hS0.compl] at this
      set N2 : Set (ℝ × UnitAddTorus (Fin d)) := {z | z.1 < T - s} ∩
        (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2)) ⁻¹' S0ᶜ with hN2
      have hN2null : cylinderMeasure d T N2 = 0 := by
        have h3 : cylinderMeasure d T N2 =
            (cylinderMeasure d T).restrict {z | z.1 < T - s}
              ((fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2)) ⁻¹' S0ᶜ) := by
          rw [Measure.restrict_apply (hmp.measurable hS0.compl), hN2, inter_comm]
        rw [h3, cylinderMeasure_sub_eq hs, hmp.measure_preimage hS0.compl.nullMeasurableSet,
          Measure.restrict_apply hS0.compl]
        exact measure_mono_null inter_subset_left hSc
      have hsub : t ⊆ {z | z.1 ≤ 0} ∪ N2 := by
        intro z hz
        have hzS1 := ht hz
        simp only [mem_compl_iff, mem_union, mem_image, not_or, not_exists, not_and,
          mem_setOf_eq, not_le] at hzS1
        by_cases hz0 : z.1 ≤ 0
        · exact Or.inl hz0
        · right
          refine ⟨hzS1.2, ?_⟩
          simp only [mem_preimage, mem_compl_iff]
          intro hmem
          refine hzS1.1 (z.1 + s, z.2) ⟨hmem, by simp only [mem_setOf_eq]; linarith⟩ ?_
          simp
      exact measure_mono_null hsub (measure_union_null (cylinderMeasure_setOf_fst_le_zero d T)
        hN2null)
    · exact VectorMeasure.not_measurable _ hmt

/-- The atom on the seam is singular. -/
theorem glueAtom_mutuallySingular (b : UnitAddTorus (Fin d) → ℝ) :
    glueAtom T s K b ⟂ᵥ (cylinderMeasure d T).toENNRealVectorMeasure := by
  have hemb : MeasurableEmbedding (fun x : UnitAddTorus (Fin d) => (T - s, x)) :=
    measurableEmbedding_prodMk_left (T - s)
  refine ⟨{z | z.1 ≠ T - s}, (measurableSet_singleton (T - s)).preimage measurable_fst |>.compl,
    fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hmt : MeasurableSet t
    · unfold glueAtom
      rw [VectorMeasure.map_apply _ hemb.measurable hmt]
      have : (fun x : UnitAddTorus (Fin d) => (T - s, x)) ⁻¹' t = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hx
        exact (ht hx) rfl
      rw [this]; exact VectorMeasure.empty _
    · exact VectorMeasure.not_measurable _ hmt
  · by_cases hmt : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hmt]
      refine measure_mono_null (fun z hz => ?_) (cylinderMeasure_setOf_fst_eq d T (T - s))
      have := ht hz
      simpa using this
    · exact VectorMeasure.not_measurable _ hmt

/-- The translated, restricted density measure has the shifted density. -/
theorem glueLeft_withDensityᵥ (hs : 0 ≤ s) {n : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hn : Integrable n (cylinderMeasure d T)) :
    glueLeft s ((cylinderMeasure d T).withDensityᵥ n) =
      (cylinderMeasure d T).withDensityᵥ (shiftExtend T s n) := by
  have hemb := measurableEmbedding_timeSub (d := d) s
  have hSm : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} := measurableSet_tail s
  have hmp := measurePreserving_timeShift (d := d) (T := T) hs
  have hsn : Integrable (shiftExtend T s n) (cylinderMeasure d T) :=
    (memLp_shiftExtend hs (memLp_one_iff_integrable.mpr hn)).integrable le_rfl
  ext A hA
  unfold glueLeft
  rw [VectorMeasure.map_apply _ hemb.measurable hA,
    VectorMeasure.restrict_apply _ hSm (hemb.measurable hA), withDensityᵥ_apply hn
      ((hemb.measurable hA).inter hSm), withDensityᵥ_apply hsn hA, shiftExtend_eq_indicator,
    setIntegral_indicator (measurableSet_lt_sub T s)]
  let e : (ℝ × UnitAddTorus (Fin d)) ≃ᵐ (ℝ × UnitAddTorus (Fin d)) :=
    (MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.refl (UnitAddTorus (Fin d)))
  have hΦ : MeasurableEmbedding (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2)) :=
    e.measurableEmbedding
  have h1 := hmp.setIntegral_preimage_emb hΦ n
    ((fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2)) ⁻¹' A)
  have hpre : (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2)) ⁻¹'
      ((fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2)) ⁻¹' A) = A := by
    ext z; simp
  rw [hpre] at h1
  have h2 : (∫ x in A ∩ {z | z.1 < T - s}, n (x.1 + s, x.2) ∂cylinderMeasure d T) =
      ∫ x in A, n (x.1 + s, x.2) ∂cylinderMeasure d (T - s) := by
    rw [← cylinderMeasure_sub_eq hs, Measure.restrict_restrict hA]
  rw [h2, h1, Measure.restrict_restrict (hemb.measurable hA)]

/-- **Decomposition of the glued measure.** The glued measure is the sum of a singular measure
and the density `shiftExtend T s (τ.rnDeriv μ)`. -/
theorem glueMeasure_decomposition (hs : 0 ≤ s) (b : UnitAddTorus (Fin d) → ℝ) :
    glueMeasure T s K τ b =
      (glueLeft s (τ.singularPart (cylinderMeasure d T)) + glueAtom T s K b) +
        (cylinderMeasure d T).withDensityᵥ
          (shiftExtend T s (τ.rnDeriv (cylinderMeasure d T))) := by
  have hdec := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ)
    (μ := cylinderMeasure d T)
  have h1 : glueLeft s τ = glueLeft s (τ.singularPart (cylinderMeasure d T)) +
      glueLeft s ((cylinderMeasure d T).withDensityᵥ (τ.rnDeriv (cylinderMeasure d T))) := by
    conv_lhs => rw [← hdec]
    unfold glueLeft
    rw [VectorMeasure.restrict_add, VectorMeasure.map_add]
  rw [glueMeasure_eq, h1, glueLeft_withDensityᵥ hs (SignedMeasure.integrable_rnDeriv τ _)]
  abel

theorem integrable_shiftExtend_rnDeriv (hs : 0 ≤ s) :
    Integrable (shiftExtend T s (τ.rnDeriv (cylinderMeasure d T))) (cylinderMeasure d T) :=
  (memLp_shiftExtend hs (memLp_one_iff_integrable.mpr
    (SignedMeasure.integrable_rnDeriv τ _))).integrable le_rfl

/-- **The singular part of the glued measure**: the translated singular part of `τ` plus the atom
on the seam. -/
theorem glueMeasure_singularPart (hs : 0 ≤ s)
    (hτ : τ.variation (openCylinder d T)ᶜ = 0) (b : UnitAddTorus (Fin d) → ℝ) :
    (glueMeasure T s K τ b).singularPart (cylinderMeasure d T) =
      glueLeft s (τ.singularPart (cylinderMeasure d T)) + glueAtom T s K b :=
  (SignedMeasure.eq_singularPart _ _
    (VectorMeasure.MutuallySingular.add_left
      (glueLeft_mutuallySingular hs (singularPart_variation_null hτ)
        (SignedMeasure.mutuallySingular_singularPart τ _)) (glueAtom_mutuallySingular b))
    (glueMeasure_decomposition hs b)).symm

/-- **The density of the glued measure**: `τ^{ac}(t + s, x)` for `t < T - s`, and `0` after. -/
theorem glueMeasure_rnDeriv (hs : 0 ≤ s)
    (hτ : τ.variation (openCylinder d T)ᶜ = 0) (b : UnitAddTorus (Fin d) → ℝ) :
    (glueMeasure T s K τ b).rnDeriv (cylinderMeasure d T) =ᵐ[cylinderMeasure d T]
      shiftExtend T s (τ.rnDeriv (cylinderMeasure d T)) :=
  (SignedMeasure.eq_rnDeriv _ _ (integrable_shiftExtend_rnDeriv hs)
    (VectorMeasure.MutuallySingular.add_left
      (glueLeft_mutuallySingular hs (singularPart_variation_null hτ)
        (SignedMeasure.mutuallySingular_singularPart τ _)) (glueAtom_mutuallySingular b))
    (glueMeasure_decomposition hs b)).symm

/-- **Nonnegative singular part of the glued measure.** If `τ^s ≥ 0` and `b ≤ K` almost
everywhere, the singular part of the glued measure is nonnegative. -/
theorem glueMeasure_singularPart_nonneg (hs : 0 ≤ s)
    (hτ : τ.variation (openCylinder d T)ᶜ = 0) {b : UnitAddTorus (Fin d) → ℝ}
    (hb : Integrable b (torusMeasure d)) (hKb : ∀ᵐ x ∂torusMeasure d, b x ≤ K)
    (hsing : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    0 ≤ (glueMeasure T s K τ b).singularPart (cylinderMeasure d T) A := by
  rw [glueMeasure_singularPart hs hτ b, VectorMeasure.add_apply]
  refine add_nonneg ?_ ?_
  · have hemb := measurableEmbedding_timeSub (d := d) s
    unfold glueLeft
    rw [VectorMeasure.map_apply _ hemb.measurable hA,
      VectorMeasure.restrict_apply _ (measurableSet_tail s) (hemb.measurable hA)]
    exact hsing _ ((hemb.measurable hA).inter (measurableSet_tail s))
  · have hemb : MeasurableEmbedding (fun x : UnitAddTorus (Fin d) => (T - s, x)) :=
      measurableEmbedding_prodMk_left (T - s)
    unfold glueAtom
    rw [VectorMeasure.map_apply _ hemb.measurable hA,
      withDensityᵥ_apply (show Integrable (fun x => K - b x) (torusMeasure d) from
        (integrable_const K).sub hb) (hemb.measurable hA)]
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hKb.mono fun x hx => sub_nonneg.2 hx))

/-- The spatial translation of a carried signed measure is carried. -/
theorem carried_map_space (hτ : τ.variation (openCylinder d T)ᶜ = 0)
    (y : UnitAddTorus (Fin d)) :
    (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + y))).variation
      (openCylinder d T)ᶜ = 0 := by
  have hemb : MeasurableEmbedding (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + y)) :=
    (spaceShiftEquiv d y).measurableEmbedding
  rw [hemb.variation_map, hemb.map_apply]
  have : (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + y)) ⁻¹' (openCylinder d T)ᶜ =
      (openCylinder d T)ᶜ := by
    ext z; simp [openCylinder]
  rw [this]; exact hτ

/-- **The density of the glued, translated measure** (`main.tex` 3012-3030): the density of the
time measure of `υ(t,x) = u(t+s,x+y) - 2K` (`t < T - s`), `υ = -K` after, is
`u_t^{ac}(t+s,x+y)` for `t < T - s` and `0` after. -/
theorem glue_translate_rnDeriv (hs : 0 ≤ s) (hτ : τ.variation (openCylinder d T)ᶜ = 0)
    (y : UnitAddTorus (Fin d)) (b : UnitAddTorus (Fin d) → ℝ) :
    (glueMeasure T s K (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y))) b).rnDeriv
        (cylinderMeasure d T) =ᵐ[cylinderMeasure d T]
      shiftExtend T s (fun z => τ.rnDeriv (cylinderMeasure d T) (z.1, z.2 + y)) := by
  have hτ' := carried_map_space hτ (-y)
  refine (glueMeasure_rnDeriv hs hτ' b).trans (shiftExtend_congr_ae hs ?_)
  have := rnDeriv_map_equiv (spaceShiftEquiv d (-y)) (measurePreserving_spaceShift T (-y)) τ
  refine this.trans (Eventually.of_forall fun z => ?_)
  simp [spaceShiftEquiv, MeasurableEquiv.prodCongr]
  rfl

/-- **Nonnegative singular part of the glued, translated measure.** -/
theorem glue_translate_singularPart_nonneg (hs : 0 ≤ s)
    (hτ : τ.variation (openCylinder d T)ᶜ = 0) (y : UnitAddTorus (Fin d))
    {b : UnitAddTorus (Fin d) → ℝ} (hb : Integrable b (torusMeasure d))
    (hKb : ∀ᵐ x ∂torusMeasure d, b x ≤ K)
    (hsing : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    0 ≤ (glueMeasure T s K (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y))) b
      ).singularPart (cylinderMeasure d T) A := by
  refine glueMeasure_singularPart_nonneg hs (carried_map_space hτ (-y)) hb hKb ?_ hA
  intro B hB
  have hmp := measurePreserving_spaceShift (d := d) T (-y)
  have := singularPart_map_equiv (spaceShiftEquiv d (-y)) hmp τ
  have e : (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y))) =
      τ.map (spaceShiftEquiv d (-y)) := rfl
  rw [e, this, VectorMeasure.map_apply _ (spaceShiftEquiv d (-y)).measurable hB]
  exact hsing _ ((spaceShiftEquiv d (-y)).measurable hB)

end Glue

end

end AnalysisBase.BoundedVariation
