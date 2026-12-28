/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.Torus

/-! # Sectional bounded variation: normalization and cylinder sections

Scalar pointwise BV functions admit right-continuous representatives with the same Stieltjes
measure, and that measure depends only on the Lebesgue almost-everywhere class. Spatial weak
cylinder derivatives restrict simultaneously to almost every time section. For absolutely
continuous time measures, signed slice reconstruction and the exact variation identity follow
from Fubini and Mathlib's variation formula for measures with density.

The full one-dimensional distributional equivalence and slicing of singular time derivatives
remain proposed in `docs/proposals/BV-B2.md`; they are not asserted by this module.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.BoundedVariation

/-- A scalar BV function has an a.e.-equal right-continuous BV representative whose open-interval
variation equals the variation of its Stieltjes measure. -/
theorem bv_exists_right_continuous_representative {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    ∃ g : ℝ → ℝ, BoundedVariationOn g univ ∧ f =ᵐ[volume] g ∧
      (∀ t : ℝ, ContinuousWithinAt g (Ici t) t) ∧
      ∀ a b : ℝ, hf.vectorMeasure.variation (Ioo a b) = eVariationOn g (Ioo a b) := by
  refine ⟨f.rightLim, hf.rightLim, ?_, ?_, ?_⟩
  · filter_upwards [hf.countable_not_continuousAt.ae_notMem volume] with x hx
    have hc : ContinuousAt f x := by simpa only [mem_ofPred_eq, not_not] using hx
    exact hc.continuousWithinAt.rightLim_eq.symm
  · exact fun t => hf.continuousWithinAt_rightLim
  · exact fun _ _ => hf.variation_vectorMeasure_Ioo_right

/-- Taking right limits preserves the Stieltjes measure of a scalar BV function. -/
theorem bv_rightLim_vectorMeasure {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    hf.rightLim.vectorMeasure = hf.vectorMeasure := by
  apply MeasureTheory.VectorMeasure.ext_of_Icc
  intro a b hab
  simp only [BoundedVariationOn.vectorMeasure_Icc _ hab,
    rightLim_rightLim (hf.tendsto_rightLim b), leftLim_rightLim (hf.tendsto_leftLim a)]

private theorem bv_rightLim_eq_of_ae_eq {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    (hfg : f =ᵐ[volume] g) : f.rightLim = g.rightLim := by
  have hd : Dense {x | f x = g x} := MeasureTheory.Measure.dense_of_ae hfg
  funext t
  apply tendsto_nhds_unique_of_frequently_eq (hf.tendsto_rightLim t) (hg.tendsto_rightLim t)
  rw [frequently_nhdsWithin_iff]
  change ∃ᶠ x in 𝓝 t, x ∈ ({x | f x = g x} ∩ Ioi t)
  rw [← mem_closure_iff_frequently]
  have hh : closure (Ioi t) ⊆ closure (Ioi t ∩ {x | f x = g x}) :=
    closure_minimal (hd.open_subset_closure_inter isOpen_Ioi) isClosed_closure
  simpa only [inter_comm] using hh (by simp)

/-- The Stieltjes measures of Lebesgue-a.e.-equal scalar BV functions agree. -/
theorem bv_vectorMeasure_eq_of_ae_eq {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    (hfg : f =ᵐ[volume] g) : hf.vectorMeasure = hg.vectorMeasure := by
  have hr := bv_rightLim_eq_of_ae_eq hf hg hfg
  have hl : f.leftLim = g.leftLim := by
    funext t
    rw [← leftLim_rightLim (hf.tendsto_leftLim t),
      ← leftLim_rightLim (hg.tendsto_leftLim t), hr]
  apply MeasureTheory.VectorMeasure.ext_of_Icc
  intro a b hab
  simp only [BoundedVariationOn.vectorMeasure_Icc _ hab, hr, hl]

private theorem ae_forall_continuous_zero {α X ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace X] [SecondCountableTopology X]
    (F : α → X) (L : ι → X → ℝ) (hL : ∀ i, Continuous (L i))
    (h : ∀ i, ∀ᵐ a ∂μ, L i (F a) = 0) :
    ∀ᵐ a ∂μ, ∀ i, L i (F a) = 0 := by
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => {x : X | L i x ≠ 0}) (fun i => (isClosed_eq (hL i) continuous_const).isOpen_compl)
  filter_upwards [(ae_ball_iff hS).mpr (fun i _ => h i)] with a ha
  intro i
  by_contra hne
  have hx : F a ∈ ⋃ i, {x : X | L i x ≠ 0} := mem_iUnion.mpr ⟨i, hne⟩
  rw [← hcover] at hx
  obtain ⟨j, hj, hjne⟩ := mem_iUnion₂.mp hx
  exact hjne (ha j hj)

private theorem weakSpaceDeriv_slice_test {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (T := T) i f g) (ψ : SmoothPeriodic d) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x, g (t, x) * ψ.toTorus x ∂torusMeasure d) =
        -(∫ x, f (t, x) * ψ.derivToTorus i x ∂torusMeasure d) := by
  let P := C1PeriodicTest.separated (fun _ => 1) contDiff_const ψ
  have hgψ : Integrable (fun z => g z * ψ.toTorus z.2) (cylinderMeasure d T) := by
    simpa [P] using integrable_mul_test h.2.1 (P.toCylinder_memLp_top T)
  have hfψ : Integrable (fun z => f z * ψ.derivToTorus i z.2)
      (cylinderMeasure d T) := by
    simpa [P] using integrable_mul_test h.1 (P.spaceDeriv_memLp_top T i)
  let F := fun z : ℝ × UnitAddTorus (Fin d) =>
    g z * ψ.toTorus z.2 + f z * ψ.derivToTorus i z.2
  have hF : Integrable F (cylinderMeasure d T) := hgψ.add hfψ
  have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
    (hF.integral_prod_left.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
    fun η hη_smooth hη_supp _ => by
      obtain ⟨C, hC⟩ := hη_supp.exists_bound_of_continuous hη_smooth.continuous
      have hηF : Integrable (fun z => η z.1 * F z) (cylinderMeasure d T) :=
        hF.bdd_mul (hη_smooth.continuous.comp continuous_fst).aestronglyMeasurable
          (Eventually.of_forall fun z => hC z.1)
      let Q := C1PeriodicTest.separated η (hη_smooth.of_le (by simp)) ψ
      calc
        ∫ t in Ioo 0 T, η t • (∫ x, F (t, x) ∂torusMeasure d) =
            ∫ t in Ioo 0 T, ∫ x, η t * F (t, x) ∂torusMeasure d := by
              simp only [smul_eq_mul, integral_const_mul]
        _ = ∫ z, η z.1 * F z ∂cylinderMeasure d T := (integral_prod _ hηF).symm
        _ = (∫ z, g z * Q.toCylinder z ∂cylinderMeasure d T) +
            ∫ z, f z * Q.spaceDeriv i z ∂cylinderMeasure d T := by
              rw [← integral_add (integrable_mul_test h.2.1 (Q.toCylinder_memLp_top T))
                (integrable_mul_test h.1 (Q.spaceDeriv_memLp_top T i))]
              apply integral_congr_ae
              filter_upwards [] with z
              simp only [Q, C1PeriodicTest.separated_toCylinder,
                C1PeriodicTest.separated_spaceDeriv, F]
              ring
        _ = 0 := by rw [h.2.2 Q, neg_add_cancel]
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo, hgψ.prod_right_ae,
    hfψ.prod_right_ae] with t ht htmem hgt hft
  have ht' := ht htmem
  change (∫ x, g (t, x) * ψ.toTorus x + f (t, x) * ψ.derivToTorus i x
    ∂torusMeasure d) = 0 at ht'
  rw [integral_add hgt hft] at ht'
  exact eq_neg_of_add_eq_zero_left ht'

/-- Cylinder weak derivatives restrict to almost every spatial section. -/
private theorem ae_hasWeakDeriv_spatial_section {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (T := T) i f g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasWeakDeriv i (fun x => f (t, x)) (fun x => g (t, x)) := by
  classical
  let : IsSeparable (torusMeasure d) := isSeparable_of_sigmaFinite _
  let : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (Lp ℝ 1 (torusMeasure d)) := Lp.SecondCountableTopology
  let sf : ℝ → Lp ℝ 1 (torusMeasure d) := fun t =>
    if ht : Integrable (fun x => f (t, x)) (torusMeasure d)
    then ht.toL1 (fun x => f (t, x)) else 0
  let sg : ℝ → Lp ℝ 1 (torusMeasure d) := fun t =>
    if ht : Integrable (fun x => g (t, x)) (torusMeasure d)
    then ht.toL1 (fun x => g (t, x)) else 0
  let L : SmoothPeriodic d →
      (Lp ℝ 1 (torusMeasure d) × Lp ℝ 1 (torusMeasure d)) → ℝ := fun ψ p =>
    Sobolev.Torus.testPairing ψ.toTorus_memLp_top p.2 +
      Sobolev.Torus.testPairing (ψ.derivToTorus_memLp_top i) p.1
  have hL : ∀ ψ, Continuous (L ψ) := fun ψ =>
    ((Sobolev.Torus.testPairing ψ.toTorus_memLp_top).continuous.comp continuous_snd).add
      ((Sobolev.Torus.testPairing (ψ.derivToTorus_memLp_top i)).continuous.comp continuous_fst)
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (sf t : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] (fun x => f (t, x)) ∧
      (sg t : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] (fun x => g (t, x)) := by
    filter_upwards [h.1.prod_right_ae, h.2.1.prod_right_ae] with t hft hgt
    simp only [sf, sg, dite_eq_left hft, dite_eq_left hgt]
    exact ⟨hft.coeFn_toL1, hgt.coeFn_toL1⟩
  have hzero : ∀ ψ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), L ψ (sf t, sg t) = 0 := by
    intro ψ
    filter_upwards [hs, weakSpaceDeriv_slice_test h ψ] with t ht heq
    dsimp only [L]
    rw [Sobolev.Torus.testPairing_apply, Sobolev.Torus.testPairing_apply]
    have hgf := integral_congr_ae (ht.2.mul (ae_eq_refl ψ.toTorus))
    have hff := integral_congr_ae (ht.1.mul (ae_eq_refl (ψ.derivToTorus i)))
    simp only [Pi.mul_apply] at hgf hff
    rw [hgf, hff, heq, neg_add_cancel]
  have hall := ae_forall_continuous_zero (fun t => (sf t, sg t)) L hL hzero
  filter_upwards [hall, hs, h.1.prod_right_ae, h.2.1.prod_right_ae] with t ht hst hft hgt
  apply Sobolev.Torus.hasWeakDeriv_of_integral_eq hft hgt
  intro ψ
  have heq := ht ψ
  dsimp only [L] at heq
  rw [Sobolev.Torus.testPairing_apply, Sobolev.Torus.testPairing_apply] at heq
  have hgf := integral_congr_ae (hst.2.mul (ae_eq_refl ψ.toTorus))
  have hff := integral_congr_ae (hst.1.mul (ae_eq_refl (ψ.derivToTorus i)))
  simp only [Pi.mul_apply] at hgf hff
  rw [hgf, hff] at heq
  exact eq_neg_of_add_eq_zero_left heq

/-- Spatial weak derivatives on the cylinder restrict simultaneously to almost every section. -/
theorem spatial_weakDeriv_sections {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Integrable u (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T))
    (hspace : ∀ i : Fin d,
      HasWeakSpaceDeriv (T := T) i u (fun z => g z i)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => u (t, x)) (torusMeasure d) ∧
      Integrable (fun x => g (t, x)) (torusMeasure d) ∧
      ∀ i : Fin d,
        HasWeakDeriv i (fun x => u (t, x)) (fun x => g (t, x) i) := by
  filter_upwards [hu.prod_right_ae, hg.prod_right_ae,
    ae_all_iff.mpr (fun i => ae_hasWeakDeriv_spatial_section (hspace i))] with t hut hgt hweak
  exact ⟨hut, hgt, hweak⟩

private theorem density_rectangle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod ν).withDensityᵥ f (A ×ˢ B) =
      ∫ x in B, (μ.withDensityᵥ (fun t => f (t, x))) A ∂ν := by
  rw [withDensityᵥ_apply hf (hA.prod hB), ← Measure.prod_restrict]
  have hrest : Integrable f ((μ.restrict A).prod (ν.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hf.restrict
  rw [integral_prod_symm _ hrest]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.prod_left_ae] with x hx
  exact (withDensityᵥ_apply hx hA).symm

private theorem density_variation_rectangle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in B, (μ.withDensityᵥ (fun t => f (t, x))).variation A ∂ν) =
      ((μ.prod ν).withDensityᵥ f).variation (A ×ˢ B) := by
  rw [Measure.variation_withDensityᵥ hf, withDensity_apply _ (hA.prod hB),
    ← Measure.prod_restrict]
  have hmeas : AEMeasurable (fun z => ‖f z‖ₑ)
      ((μ.restrict A).prod (ν.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hf.aestronglyMeasurable.enorm.restrict
  rw [lintegral_prod_symm _ hmeas]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.prod_left_ae] with x hx
  rw [Measure.variation_withDensityᵥ hx, withDensity_apply _ hA]

private theorem integrable_density_slice_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    {A : Set α} (hA : MeasurableSet A) :
    Integrable (fun x => (μ.withDensityᵥ (fun t => f (t, x))) A) ν := by
  have hrest : Integrable f ((μ.restrict A).prod ν) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      (hf.restrict (s := A ×ˢ (univ : Set β)))
  apply hrest.integral_prod_right.congr
  filter_upwards [hf.prod_left_ae] with x hx
  exact (withDensityᵥ_apply hx hA).symm

private theorem measurable_density_slice_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {f : α × β → ℝ} (hf : Measurable f)
    {A : Set α} (hA : MeasurableSet A) :
    Measurable (fun x => (μ.withDensityᵥ (fun t => f (t, x))) A) ∧
      Measurable (fun x => (μ.withDensityᵥ (fun t => f (t, x))).variation A) := by
  classical
  have hi : MeasurableSet {x | Integrable (fun t => f (t, x)) μ} :=
    measurableSet_integrable (hf.comp measurable_swap).stronglyMeasurable
  constructor
  · have hrep : (fun x => (μ.withDensityᵥ (fun t => f (t, x))) A) =
        {x | Integrable (fun t => f (t, x)) μ}.indicator
          (fun x => ∫ t in A, f (t, x) ∂μ) := by
      funext x
      by_cases hx : Integrable (fun t => f (t, x)) μ
      · simp [hx, withDensityᵥ_apply hx hA]
      · simp [Measure.withDensityᵥ, hx]
    rw [hrep]
    exact hf.stronglyMeasurable.integral_prod_left'.measurable.indicator hi
  · have hrep : (fun x => (μ.withDensityᵥ (fun t => f (t, x))).variation A) =
        {x | Integrable (fun t => f (t, x)) μ}.indicator
          (fun x => ∫⁻ t in A, ‖f (t, x)‖ₑ ∂μ) := by
      funext x
      by_cases hx : Integrable (fun t => f (t, x)) μ
      · simp [hx, Measure.variation_withDensityᵥ hx, withDensity_apply _ hA]
      · simp [Measure.withDensityᵥ, hx]
    rw [hrep]
    exact hf.enorm.lintegral_prod_left'.indicator hi

/-- A Borel integrable time density gives measurable signed slice measures and reconstructs
its cylinder signed measure on every measurable rectangle. -/
theorem time_density_slicing {d : ℕ} {T : ℝ}
    {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable h) (hi : Integrable h (cylinderMeasure d T)) :
    (∀ᵐ x ∂torusMeasure d,
      Integrable (fun t => h (t, x)) (volume.restrict (Ioo 0 T))) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A) ∧
      Integrable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A)
        (torusMeasure d) ∧
      Measurable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A)) ∧
    (∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      (cylinderMeasure d T).withDensityᵥ h (A ×ˢ B) =
        ∫ x in B,
          ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A
          ∂torusMeasure d) := by
  refine ⟨hi.prod_left_ae, fun A hA => ?_, fun A B hA hB => ?_⟩
  · exact ⟨(measurable_density_slice_eval hm hA).1,
      integrable_density_slice_eval hi hA, (measurable_density_slice_eval hm hA).2⟩
  · exact density_rectangle hi hA hB

/-- The integrated variations of absolutely continuous time sections equal the cylinder
variation on every measurable rectangle. -/
theorem time_density_variation {d : ℕ} {T : ℝ}
    {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hi : Integrable h (cylinderMeasure d T))
    {A : Set ℝ} {B : Set (UnitAddTorus (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((cylinderMeasure d T).withDensityᵥ h).variation (A ×ˢ B) =
      ∫⁻ x in B,
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A
        ∂torusMeasure d := by
  exact (density_variation_rectangle hi hA hB).symm

end AnalysisBase.BoundedVariation
