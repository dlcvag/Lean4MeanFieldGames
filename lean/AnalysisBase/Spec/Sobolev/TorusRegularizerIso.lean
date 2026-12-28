/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.DualityMap
import AnalysisBase.Interface.Sobolev.TorusFlux

/-!
# Specification: the isotropic regularizer on the torus Sobolev space

Definitions only, with the lemmas the definitions need in order to elaborate. This file is part of
the trusted specification layer.

## Main definitions

* `AnalysisBase.Sobolev.Torus.regularizerIso`: for `1 < p`, the functional
  `v ↦ ∫ |u|^{p-2} u v + ∫ ‖Du‖^{p-2} ⟨Du, Dv⟩` on `W^{1,p}` of the torus, where `‖Du‖` is the
  Euclidean length of the gradient.
* `AnalysisBase.Sobolev.Torus.isoPairing`: the Hölder pairing of an `Lᵠ` class with `Lᵖ`.
* `AnalysisBase.Sobolev.Torus.isoFluxCoord`: the `i`th component of `w ↦ ‖w‖^{p-2} • w`.
* `AnalysisBase.Sobolev.Torus.isoFlux`: the `Lᵠ` class of `‖Du‖^{p-2} ∂ᵢ u`, with the lemmas
  `memLp_isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le` and
  `isoFluxCoord_growth` that its definition needs.

They moved from `AnalysisBase.Sobolev.TorusRegularizerIsotropic`, which imports this file. There
the helpers were private, named `pairing`, `flux`, `memLp_flux`, `continuous_flux`, `abs_flux_le`
and `flux_growth`; they were renamed when they became public, and are otherwise unchanged.
-/

noncomputable section

open MeasureTheory Filter Topology
open AnalysisBase.Domains AnalysisBase.Monotone
open scoped ENNReal BigOperators

namespace AnalysisBase.Sobolev.Torus

section Flux

variable {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The Hölder pairing of an `Lᵠ` class with `Lᵖ`, as a functional on `Lᵖ`. -/
def isoPairing {α : Type*} [MeasurableSpace α] (μ : Measure α) (hp : 1 < p)
    (h : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) μ) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  letI : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent p))
    (ENNReal.ofReal p) h

/-- The `i`th component of `w ↦ ‖w‖^{p-2} • w`. -/
def isoFluxCoord (p : ℝ) (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  EuclideanSpace.proj i (powerMap p w)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
/-- Each coordinate flux is continuous. -/
theorem continuous_isoFluxCoord (hp : 1 < p) (i : Fin d) :
    Continuous (isoFluxCoord (d := d) p i) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_powerMap hp)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
/-- A coordinate flux is bounded by `‖w‖^{p-1}`. -/
theorem abs_isoFluxCoord_le (hp : 1 < p) (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    |isoFluxCoord p i w| ≤ ‖w‖ ^ (p - 1) := by
  rw [← norm_powerMap hp w, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (powerMap p w) i

omit [Fact (1 ≤ ENNReal.ofReal p)] in
/-- The growth bound of a coordinate flux in the form the Nemytskii lemmas read. -/
theorem isoFluxCoord_growth (hp : 1 < p) (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    |isoFluxCoord p i w| ≤ 0 + 1 * ‖w‖ ^ (p / Real.conjExponent p) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  simpa [hpq.div_conj_eq_sub_one] using abs_isoFluxCoord_le hp i w

/-- The coordinate flux of the gradient field is in the conjugate space `Lᵠ`. -/
theorem memLp_isoFluxCoord (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) (i : Fin d) :
    MemLp (fun x => isoFluxCoord p i (gradientField u x))
      (ENNReal.ofReal (Real.conjExponent p)) (torusMeasure d) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  exact AnalysisBase.Lp.memLp_nemytskii
    (H := fun (_ : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) => isoFluxCoord p i w)
    (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => continuous_isoFluxCoord hp i)
    hp.le hpq.symm.lt.le (a := fun _ => 0) (C := 1) (by simp)
    (Filter.Eventually.of_forall fun x v => isoFluxCoord_growth hp i v) (memLp_gradientField u)

/-- The `Lᵠ` flux `|Du|^{p-2} ∂ᵢ u`. -/
def isoFlux (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) (i : Fin d) :
    Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) (torusMeasure d) :=
  (memLp_isoFluxCoord hp u i).toLp _

end Flux

/-- The isotropic `p`-regularizer of the torus Sobolev space: the functional
`v ↦ ∫ |u|^{p-2} u v + ∫ ‖Du‖^{p-2} ⟨Du, Dv⟩`, with `‖Du‖` the Euclidean length of the gradient.
It is the real `Lᵖ` duality map pulled back by the value map, plus the Hölder pairings against
the `Lᵠ` fluxes `‖Du‖^{p-2} ∂ᵢ u` pulled back by the coordinate-gradient maps. -/
def regularizerIso {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p d (ENNReal.ofReal p)) : StrongDual ℝ (W1p d (ENNReal.ofReal p)) :=
  (AnalysisBase.Lp.dualityMap hp (value u)).comp value +
    ∑ i : Fin d, (isoPairing (torusMeasure d) hp (isoFlux hp u i)).comp (gradient i)

end AnalysisBase.Sobolev.Torus
