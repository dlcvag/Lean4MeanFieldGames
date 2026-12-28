/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic

/-!
# Independence of the representative

The anisotropic BV structure `HasAnisotropicBV` and the averaged time traces `HasTimeTraces` of a
function on the cylinder depend only on its almost-everywhere class.

* `HasAnisotropicBV.congr_ae`: `u =ᵐ u'` and `HasAnisotropicBV T u g τ` give
  `HasAnisotropicBV T u' g τ`.
* `HasTimeTraces.congr_ae`: the same for `HasTimeTraces`; it needs that, for almost every `t`,
  `u(t,·) = u'(t,·)` almost everywhere (Fubini), and that the windows `(0,r)`, `(T-r,T)` lie in
  `(0,T)` for small `r`.

No new definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology
open AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains

namespace AnalysisBase.BoundedVariation

noncomputable section

section Congr

variable {d : ℕ} {T : ℝ} {u u' : ℝ × UnitAddTorus (Fin d) → ℝ}

theorem HasAnisotropicBV.congr_ae {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (h : HasAnisotropicBV T u g τ)
    (he : u =ᵐ[cylinderMeasure d T] u') : HasAnisotropicBV T u' g τ := by
  obtain ⟨hT, hu, hg, hτ, htime, hspace⟩ := h
  refine ⟨hT, hu.congr he, hg, hτ, fun φ hφ => ?_, fun i => ?_⟩
  · obtain ⟨i1, i2, i3⟩ := htime φ hφ
    have hee : (fun z => u z * φ.timeDeriv z) =ᵐ[cylinderMeasure d T]
        fun z => u' z * φ.timeDeriv z := he.mono fun z hz => by simp only [hz]
    refine ⟨i1, i2.congr hee, ?_⟩
    rw [i3]
    exact congrArg Neg.neg (integral_congr_ae hee)
  · exact (hasWeakSpaceDeriv_congr he (ae_eq_refl _)).mp (hspace i)

/-- The slice statement: for almost every `t ∈ (0,T)`, `u(t,·) = u'(t,·)` almost everywhere. -/
theorem ae_slice_eq (he : u =ᵐ[cylinderMeasure d T] u') :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂torusMeasure d, u (t, x) = u' (t, x) :=
  Measure.ae_ae_of_ae_prod he

theorem HasTimeTraces.congr_ae {a b : UnitAddTorus (Fin d) → ℝ} (h : HasTimeTraces T u a b)
    (he : u =ᵐ[cylinderMeasure d T] u') : HasTimeTraces T u' a b := by
  obtain ⟨hT, hu, ha, hb, h0, hT0⟩ := h
  have hs := ae_slice_eq he
  have hinner : ∀ (c : UnitAddTorus (Fin d) → ℝ) t,
      (∀ᵐ x ∂torusMeasure d, u (t, x) = u' (t, x)) →
      (∫ x, |u' (t, x) - c x| ∂torusMeasure d) = ∫ x, |u (t, x) - c x| ∂torusMeasure d :=
    fun c t ht => integral_congr_ae (ht.mono fun x hx => by simp only [hx])
  refine ⟨hT, hu.congr he, ha, hb, ?_, ?_⟩
  · refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have : ∀ᵐ t ∂(volume.restrict (Ioo 0 r)), ∀ᵐ x ∂torusMeasure d, u (t, x) = u' (t, x) :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hr.2.le) hs
    congr 1
    exact (integral_congr_ae (this.mono fun t ht => hinner a t ht)).symm
  · refine hT0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hsub : Ioo (T - r) T ⊆ Ioo 0 T := Ioo_subset_Ioo (by linarith [hr.2]) le_rfl
    have : ∀ᵐ t ∂(volume.restrict (Ioo (T - r) T)), ∀ᵐ x ∂torusMeasure d,
        u (t, x) = u' (t, x) := ae_restrict_of_ae_restrict_of_subset hsub hs
    congr 1
    exact (integral_congr_ae (this.mono fun t ht => hinner b t ht)).symm

end Congr

end

end AnalysisBase.BoundedVariation
