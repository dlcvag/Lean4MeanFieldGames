/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.SignedMeasureCompactness
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Lp.SignedPositivity

/-!
# Limits of finite signed time measures on the cylinder

A sequence of finite signed measures on `ℝ × 𝕋ᵈ`, carried by the open cylinder
`(0,T) × 𝕋ᵈ` with uniformly bounded total variation, has a subsequence converging against every
periodic `C¹` test vanishing at both time faces to a finite signed measure, again carried by the
open cylinder. The limit may charge the time faces before restriction: this mass is discarded, as
it is for the interior time derivative of a limit of BV functions.

* `AnalysisBase.BoundedVariation.exists_subseq_measure_limit`: the statement.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {T : ℝ}

/-- A periodic test descends to a continuous function on the cylinder. -/
theorem continuous_toCylinder (φ : C1PeriodicTest d) : Continuous φ.toCylinder := by
  have hq := (IsOpenQuotientMap.id (X := ℝ)).prodMap
    (AnalysisBase.Sobolev.TorusDensity.torusQuotient_isOpenQuotientMap d)
  apply hq.continuous_comp_iff.mp
  have : (φ.toCylinder ∘ Prod.map id (torusQuotient d)) = fun p => φ p := by
    funext p
    exact φ.toCylinder_lift p.1 p.2
  rw [this]
  exact φ.contDiff.continuous

/-- A periodic test is bounded on the closed time interval. -/
theorem exists_bound_toCylinder (φ : C1PeriodicTest d) (T : ℝ) :
    ∃ M : ℝ, ∀ w : ℝ × UnitAddTorus (Fin d), w.1 ∈ Icc 0 T → ‖φ.toCylinder w‖ ≤ M := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) :=
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hcompact).bddAbove_image
    φ.contDiff.continuous.norm.continuousOn
  refine ⟨M, fun w hw => ?_⟩
  apply hM
  refine ⟨cylinderSection d w, ⟨hw, ?_⟩, rfl⟩
  refine ⟨WithLp.ofLp (torusSection d w.2), ?_, rfl⟩
  exact fun i _ => ⟨(torusSection_mem_cell d w.2 i).1.le, (torusSection_mem_cell d w.2 i).2⟩

theorem integrable_of_bounded_signed {Y : Type*} [MeasurableSpace Y] (ν : SignedMeasure Y)
    {F : Y → ℝ} (hF : AEStronglyMeasurable F ν.variation) {M : ℝ}
    (hM : ∀ᵐ y ∂ν.variation, ‖F y‖ ≤ M) : ν.Integrable F := by
  exact Integrable.of_bound hF M hM

/-- **Limits of time measures.** -/
theorem exists_subseq_measure_limit (hT : 0 < T)
    (τ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d))) {C : ℝ}
    (hsupp : ∀ n, (τ n).variation (openCylinder d T)ᶜ = 0)
    (hC : ∀ n, ((τ n).variation univ).toReal ≤ C) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))), StrictMono k ∧
      σ.variation (openCylinder d T)ᶜ = 0 ∧
      ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        σ.Integrable φ.toCylinder ∧
        Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•(τ (k n))) atTop
          (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)) := by
  classical
  have hopen : MeasurableSet (openCylinder d T) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  set K : Set (ℝ × UnitAddTorus (Fin d)) := Icc 0 T ×ˢ univ with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hKm : MeasurableSet K := measurableSet_Icc.prod MeasurableSet.univ
  let c : ℝ × UnitAddTorus (Fin d) → K := fun w =>
    ⟨(Set.projIcc 0 T hT.le w.1, w.2), ⟨(Set.projIcc 0 T hT.le w.1).2, mem_univ _⟩⟩
  have hc_cont : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_projIcc.comp continuous_fst).subtype_val).prodMk continuous_snd
  have hc : Measurable c := hc_cont.measurable
  have hcval : ∀ w ∈ openCylinder d T, (c w).1 = w := by
    intro w hw
    have hmem : w.1 ∈ Icc 0 T := ⟨hw.1.1.le, hw.1.2.le⟩
    exact Prod.ext (by simp [c, Set.projIcc_of_mem _ hmem]) rfl
  have hν : ∀ n, ((τ n).map c).variation.real univ ≤ C := fun n => by
    have h1 : ((τ n).map c).variation univ ≤ (τ n).variation univ := by
      refine (Measure.le_iff'.1 (VectorMeasure.variation_map_le (μ := τ n) (φ := c)) univ).trans ?_
      rw [Measure.map_apply hc MeasurableSet.univ, preimage_univ]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hC n)
  obtain ⟨k, σK, hk, hlim⟩ := exists_subseq_signedMeasure_weakStar (fun n => (τ n).map c) hν
  set ν' : SignedMeasure (ℝ × UnitAddTorus (Fin d)) := σK.map (Subtype.val : K → _) with hν'
  set σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)) := ν'.restrict (openCylinder d T) with hσ
  have hσsupp : σ.variation (openCylinder d T)ᶜ = 0 := by
    rw [hσ, VectorMeasure.variation_restrict hopen, Measure.restrict_apply hopen.compl]
    simp
  refine ⟨k, σ, hk, hσsupp, fun φ hφ => ?_⟩
  obtain ⟨M, hM⟩ := exists_bound_toCylinder φ T
  let f : C(K, ℝ) := ⟨fun p => φ.toCylinder p.1,
    (continuous_toCylinder φ).comp continuous_subtype_val⟩
  have hae_open : ∀ n, ∀ᵐ w ∂(τ n).variation, w ∈ openCylinder d T := fun n => by
    have := measure_eq_zero_iff_ae_notMem.mp (hsupp n)
    filter_upwards [this] with w hw using not_not.mp hw
  have hi : ∀ n, ∫ᵛ p, f p ∂•((τ n).map c) = ∫ᵛ w, φ.toCylinder w ∂•(τ n) := fun n => by
    rw [VectorMeasure.integral_map hc f.continuous.aestronglyMeasurable
      (integrable_of_bounded_signed _ (f.continuous.measurable.comp hc).aestronglyMeasurable
        (M := ‖f‖) (Eventually.of_forall fun w => f.norm_coe_le_norm (c w)))]
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [hae_open n] with w hw
    show φ.toCylinder (c w).1 = φ.toCylinder w
    rw [hcval w hw]
  have hint : ∫ᵛ w, φ.toCylinder w ∂•σ = ∫ᵛ p, f p ∂•σK := by
    have h1 : ∫ᵛ w, φ.toCylinder w ∂•σ =
        ∫ᵛ w, (openCylinder d T).indicator φ.toCylinder w ∂•ν' := by
      rw [VectorMeasure.integral_indicator hopen]
    rw [h1, (MeasurableEmbedding.subtype_coe hKm).integral_map_vectorMeasure]
    refine VectorMeasure.integral_congr_ae (Eventually.of_forall fun p => ?_)
    show (openCylinder d T).indicator φ.toCylinder p.1 = φ.toCylinder p.1
    by_cases hp : p.1 ∈ openCylinder d T
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      have hp1 : p.1.1 ∈ Icc 0 T := p.2.1
      have hb : p.1.1 = 0 ∨ p.1.1 = T := by
        by_contra hcon
        push Not at hcon
        exact hp ⟨⟨lt_of_le_of_ne hp1.1 (Ne.symm hcon.1), lt_of_le_of_ne hp1.2 hcon.2⟩,
          mem_univ _⟩
      symm
      rcases hb with hb | hb
      · have := hφ.1 (torusSection d p.1.2)
        simp only [C1PeriodicTest.toCylinder, Function.comp_apply, cylinderSection, hb]
        exact this
      · have := hφ.2 (torusSection d p.1.2)
        simp only [C1PeriodicTest.toCylinder, Function.comp_apply, cylinderSection, hb]
        exact this
  refine ⟨?_, ?_⟩
  · refine integrable_of_bounded_signed σ (continuous_toCylinder φ).aestronglyMeasurable
      (M := M) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσsupp] with w hw
    have hw' : w ∈ openCylinder d T := not_not.mp hw
    exact hM w ⟨hw'.1.1.le, hw'.1.2.le⟩
  · rw [hint]
    have := hlim f
    simpa only [hi] using this

end

end AnalysisBase.BoundedVariation
