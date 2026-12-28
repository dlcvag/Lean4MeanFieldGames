/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# The sectional bridge for BV in time on the cylinder

The normalized representative of a function on an interval with a finite signed distributional
derivative, the slicing of a finite signed time derivative on the cylinder into normalized BV
time sections, and reconstruction of its total variation from the sectional variations. These
are adapted targets in the setting of Evans–Gariepy (1992), §5.10.1, Theorem 1 (pp. 217–219),
and §5.10.2, Lemma 1 and Theorem 2 (pp. 219–220); none is a literal restatement of the book.
-/

set_option autoImplicit false
open MeasureTheory Set Filter AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

/-- On an interval, a finite signed distributional derivative is exactly the Stieltjes measure
of a normalized BV representative, whose variation is the least over all representatives. -/
theorem interval_derivative_iff_normalized {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ) (ν : SignedMeasure ℝ) :
    (Integrable f (volume.restrict (Ioo 0 T)) ∧
      ν.variation (Ioo 0 T)ᶜ = 0 ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 T →
        ν.Integrable ψ ∧
        Integrable (fun t => f t * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
        (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, f t * deriv ψ t)) ↔
    ∃ v : ℝ → ℝ,
      v =ᵐ[volume.restrict (Ioo 0 T)] f ∧
      ∃ hv : BoundedVariationOn v univ,
        (∀ t, ContinuousWithinAt v (Ici t) t) ∧ ContinuousAt v T ∧
        (∀ t ≤ 0, v t = v 0) ∧ (∀ t, T ≤ t → v t = v T) ∧
        ν = hv.vectorMeasure ∧
        ν.variation univ = eVariationOn v (Ioo 0 T) ∧
        ν.variation univ =
          ⨅ w : ℝ → ℝ, ⨅ (_ : w =ᵐ[volume.restrict (Ioo 0 T)] f),
            eVariationOn w (Ioo 0 T) := by
  sorry

/-- A finite signed weak time derivative on the cylinder slices into normalized BV time sections,
whose signed derivatives reconstruct it on measurable rectangles. -/
theorem temporal_sectional_reconstruction {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : Integrable u (cylinderMeasure d T))
    (hμ : μ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) :
    ∃ (v : ℝ × UnitAddTorus (Fin d) → ℝ)
      (ν : UnitAddTorus (Fin d) → SignedMeasure ℝ),
      Measurable v ∧ v =ᵐ[cylinderMeasure d T] u ∧
      (∀ᵐ x ∂torusMeasure d,
        ∃ hv : BoundedVariationOn (fun t => v (t, x)) univ,
          (∀ t, ContinuousWithinAt (fun s => v (s, x)) (Ici t) t) ∧
          ContinuousAt (fun t => v (t, x)) T ∧
          (∀ t ≤ 0, v (t, x) = v (0, x)) ∧
          (∀ t, T ≤ t → v (t, x) = v (T, x)) ∧
          ν x = hv.vectorMeasure ∧ (ν x).variation (Ioo 0 T)ᶜ = 0 ∧
          Integrable (fun t => v (t, x)) (volume.restrict (Ioo 0 T)) ∧
          ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Ioo 0 T →
            (ν x).Integrable ψ ∧
            Integrable (fun t => v (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
            (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, v (t, x) * deriv ψ t)) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun x => ν x A) ∧
        Integrable (fun x => ν x A) (torusMeasure d) ∧
        Measurable (fun x => (ν x).variation A)) ∧
      (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤ ∧
      (∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
        MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) := by
  sorry

/-- A measurable integrable family of signed time measures that reconstructs a signed measure on
rectangles also reconstructs its total variation on rectangles. -/
theorem sectional_variation_eq {d : ℕ}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
    (hmeas : ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => ν x A) ∧
      Integrable (fun x => ν x A) (torusMeasure d) ∧
      Measurable (fun x => (ν x).variation A))
    (hfinite : (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤)
    (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) :
    ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      μ.variation (A ×ˢ B) = ∫⁻ x in B, (ν x).variation A ∂torusMeasure d := by
  sorry

end AnalysisBase.BoundedVariation
