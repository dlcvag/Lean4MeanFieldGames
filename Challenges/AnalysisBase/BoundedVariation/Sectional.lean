/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Sections and normalized representatives

Normalization of scalar BV functions and their Stieltjes measures, almost-everywhere spatial
W¹,¹ sections of cylinder functions, and the slicing of absolutely continuous time
derivatives. These are auxiliary and adapted results in the setting of Evans–Gariepy (1992),
§4.9.2, Theorem 2 (pp. 164–165), §5.10.1, Theorem 1 (pp. 217–219), and §5.10.2, Lemma 1 and
Theorem 2 (pp. 219–220); none is a literal restatement of the book.
-/

set_option autoImplicit false
open MeasureTheory Set Filter AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

/-- A scalar BV function has an a.e.-equal right-continuous BV representative whose open-interval
variation equals the variation of its Stieltjes measure. -/
theorem bv_exists_right_continuous_representative {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    ∃ g : ℝ → ℝ, BoundedVariationOn g univ ∧ f =ᵐ[volume] g ∧
      (∀ t : ℝ, ContinuousWithinAt g (Ici t) t) ∧
      ∀ a b : ℝ, hf.vectorMeasure.variation (Ioo a b) = eVariationOn g (Ioo a b) := by
  sorry

/-- Taking right limits preserves the Stieltjes measure of a scalar BV function. -/
theorem bv_rightLim_vectorMeasure {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) :
    hf.rightLim.vectorMeasure = hf.vectorMeasure := by
  sorry

/-- The Stieltjes measures of Lebesgue-a.e.-equal scalar BV functions agree. -/
theorem bv_vectorMeasure_eq_of_ae_eq {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    (hfg : f =ᵐ[volume] g) : hf.vectorMeasure = hg.vectorMeasure := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end AnalysisBase.BoundedVariation
