/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderLinear
import AnalysisBase.Sobolev.CylinderNegativePart

/-!
# Locality of the spatial gradient for nonnegative functions

If `f ≥ 0` has the weak spatial gradient `g` on the cylinder and `f = 0` almost everywhere on a set
`A`, then `g = 0` almost everywhere on `A`.

The proof is the Stampacchia argument, done by uniqueness of weak derivatives: `f = max (f) 0 =
(-f)⁻` has, by `hasWeakSpaceDeriv_negPart`, the weak spatial derivative `1_{f > 0} g`, so
`g = 1_{f > 0} g` almost everywhere.

* `AnalysisBase.BoundedVariation.gradient_eq_zero_of_nonneg`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderNegativePart

namespace AnalysisBase.BoundedVariation

noncomputable section

section Space

variable {d : ℕ} {T : ℝ}

/-- A weak derivative of `f` is a weak derivative of any function almost everywhere equal to `f`. -/
theorem HasWeakSpaceDeriv.congr_left {i : Fin d} {f f' g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (T := T) i f g) (hff' : f =ᵐ[cylinderMeasure d T] f') :
    HasWeakSpaceDeriv (T := T) i f' g := by
  refine ⟨h.1.congr hff', h.2.1, fun φ => ?_⟩
  rw [h.2.2 φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hff'] with z hz
  rw [hz]

/-- **Locality of the spatial gradient, nonnegative case.** -/
theorem gradient_eq_zero_of_nonneg {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, HasWeakSpaceDeriv (T := T) i f (fun z => g z i))
    (hf0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) {A : Set (ℝ × UnitAddTorus (Fin d))}
    (hfA : ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → f z = 0) :
    ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → g z = 0 := by
  have hi : ∀ i, ∀ᵐ z ∂cylinderMeasure d T, g z i = if 0 < f z then g z i else 0 := fun i => by
    have hn : HasWeakSpaceDeriv (T := T) i (fun z => -f z) (fun z => -g z i) := by
      simpa using hasWeakSpaceDeriv_lincomb (T := T) (-1 : ℝ) (0 : ℝ) (hs i) (hs i)
    have h1 := hasWeakSpaceDeriv_negPart hn
    have h2 : HasWeakSpaceDeriv (T := T) i f (fun z => if -f z < 0 then -(-g z i) else 0) :=
      HasWeakSpaceDeriv.congr_left h1 (hf0.mono fun z hz => by simp [max_eq_left hz])
    have h3 := HasWeakSpaceDeriv.unique (hs i) h2
    filter_upwards [h3] with z hz
    refine hz.trans ?_
    by_cases hc : 0 < f z
    · have : -f z < 0 := by linarith
      simp [this, hc]
    · have : ¬ (-f z < 0) := by linarith [not_lt.mp hc]
      simp [this, hc]
  have hall : ∀ᵐ z ∂cylinderMeasure d T, ∀ i, g z i = if 0 < f z then g z i else 0 :=
    ae_all_iff.mpr hi
  filter_upwards [hall, hfA] with z hz hzA hzA'
  have hf : f z = 0 := hzA hzA'
  ext i
  rw [hz i, hf]
  simp

end Space

end

end AnalysisBase.BoundedVariation
