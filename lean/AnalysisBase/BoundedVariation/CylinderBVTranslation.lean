/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.Sobolev.CylinderTranslation

/-!
# Spatial translation of anisotropic BV functions on the periodic cylinder

For `a ∈ 𝕋ᵈ` the map `(t, x) ↦ (t, x + a)` preserves the cylinder measure. This file shows that
it acts on the anisotropic BV structure, in the way `CylinderTranslation` does for Sobolev
functions:

* `AnalysisBase.BoundedVariation.HasAnisotropicBV.translate_space`: if `u` has the gradient `g`
  and the time measure `τ`, then `(t, x) ↦ u(t, x + a)` has the gradient `(t, x) ↦ g(t, x + a)`
  and the time measure `τ.map (z ↦ (z.1, z.2 - a))`.
* `AnalysisBase.BoundedVariation.HasTimeTraces.translate_space`: the traces are translated.

This is the spatial half of the foundation for the cross estimate of Gomes and Üçer
(`main.tex` 3012-3105, `υ(t,x) = u(t+s, x+y) - 2‖u_T‖`). The time translation, which needs the
interior traces and the gluing of a constant after `T - s`, is not in this file.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTranslation
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Translate

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The spatial translation `(t, x) ↦ (t, x + a)` as a measurable equivalence. -/
def spaceShiftEquiv (d : ℕ) (a : UnitAddTorus (Fin d)) :
    (ℝ × UnitAddTorus (Fin d)) ≃ᵐ (ℝ × UnitAddTorus (Fin d)) :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)

theorem spaceShiftEquiv_apply (a : UnitAddTorus (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    spaceShiftEquiv d a z = (z.1, z.2 + a) := rfl

private theorem quotient_section' (a : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d a) = a := (cellEquiv d).symm_apply_apply a

/-- **Spatial translation of an anisotropic BV function.** -/
theorem HasAnisotropicBV.translate_space (h : HasAnisotropicBV T u g τ)
    (a : UnitAddTorus (Fin d)) :
    HasAnisotropicBV T (fun z => u (z.1, z.2 + a)) (fun z => g (z.1, z.2 + a))
      (τ.map (fun z => (z.1, z.2 + -a))) := by
  obtain ⟨hT, hu, hg, hτ, htime, hsp⟩ := h
  have hmp := measurePreserving_spaceShift T a
  have hemb : MeasurableEmbedding (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -a)) :=
    (spaceShiftEquiv d (-a)).measurableEmbedding
  refine ⟨hT, hmp.integrable_comp_of_integrable hu, hmp.integrable_comp_of_integrable hg, ?_,
    ?_, fun i => hasWeakSpaceDeriv_translate (hsp i) a⟩
  · rw [hemb.variation_map, hemb.map_apply]
    have : (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -a)) ⁻¹' (openCylinder d T)ᶜ =
        (openCylinder d T)ᶜ := by
      ext z; simp [openCylinder]
    rw [this]; exact hτ
  · intro φ hφ
    set ψ := shiftTest φ (torusSection d (-a)) with hψ
    have hψI : ψ.InteriorTime T := ⟨shiftTest_vanishesAt hφ.1 _, shiftTest_vanishesAt hφ.2 _⟩
    obtain ⟨i1, i2, i3⟩ := htime ψ hψI
    have hψc : ∀ z, ψ.toCylinder z = φ.toCylinder (z.1, z.2 + -a) := fun z => by
      rw [hψ, shiftTest_toCylinder, quotient_section']
    have hψt : ∀ z, ψ.timeDeriv z = φ.timeDeriv (z.1, z.2 + -a) := fun z => by
      rw [hψ, shiftTest_timeDeriv, quotient_section']
    have hcomp : (φ.toCylinder ∘ fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -a)) =
        ψ.toCylinder := funext fun z => (hψc z).symm
    refine ⟨hemb.integrable_map_vectorMeasure.2 (by rw [hcomp]; exact i1), ?_, ?_⟩
    · have hw : Integrable (fun z => u z * φ.timeDeriv (z.1, z.2 + -a))
          (cylinderMeasure d T) := i2.congr (Eventually.of_forall fun z => by simp only [hψt])
      refine (hmp.integrable_comp_of_integrable hw).congr (Eventually.of_forall fun z => ?_)
      simp [Function.comp_def]
    · rw [hemb.integral_map_vectorMeasure]
      have e1 : (∫ᵛ z, φ.toCylinder (z.1, z.2 + -a) ∂•τ) = ∫ᵛ z, ψ.toCylinder z ∂•τ :=
        VectorMeasure.integral_congr_ae (Eventually.of_forall fun z => (hψc z).symm)
      have e2 : (∫ z, u z * ψ.timeDeriv z ∂cylinderMeasure d T) =
          ∫ z, u z * φ.timeDeriv (z.1, z.2 + -a) ∂cylinderMeasure d T :=
        integral_congr_ae (Eventually.of_forall fun z => by simp only [hψt])
      change (∫ᵛ z, φ.toCylinder (z.1, z.2 + -a) ∂•τ) = _
      rw [e1, i3, e2, integral_translate a u φ.timeDeriv]

/-- **Spatial translation of the averaged time traces.** -/
theorem HasTimeTraces.translate_space {a b : UnitAddTorus (Fin d) → ℝ}
    (h : HasTimeTraces T u a b) (y : UnitAddTorus (Fin d)) :
    HasTimeTraces T (fun z => u (z.1, z.2 + y)) (fun x => a (x + y)) (fun x => b (x + y)) := by
  obtain ⟨hT, hu, ha, hb, hal, hbl⟩ := h
  have hmp := measurePreserving_spaceShift T y
  have hmpt := measurePreserving_add_right (torusMeasure d) y
  have key : ∀ (f : UnitAddTorus (Fin d) → ℝ),
      (∫ x, f (x + y) ∂torusMeasure d) = ∫ x, f x ∂torusMeasure d := fun f =>
    hmpt.integral_comp (MeasurableEquiv.addRight y).measurableEmbedding f
  refine ⟨hT, hmp.integrable_comp_of_integrable hu, hmpt.integrable_comp_of_integrable ha,
    hmpt.integrable_comp_of_integrable hb, ?_, ?_⟩
  · have key' : ∀ t : ℝ, (∫ x, |u (t, x + y) - a (x + y)| ∂torusMeasure d) =
        ∫ x, |u (t, x) - a x| ∂torusMeasure d := fun t => key (fun x => |u (t, x) - a x|)
    simp only [key']
    exact hal
  · have key' : ∀ t : ℝ, (∫ x, |u (t, x + y) - b (x + y)| ∂torusMeasure d) =
        ∫ x, |u (t, x) - b x| ∂torusMeasure d := fun t => key (fun x => |u (t, x) - b x|)
    simp only [key']
    exact hbl

end Translate

end

end AnalysisBase.BoundedVariation
