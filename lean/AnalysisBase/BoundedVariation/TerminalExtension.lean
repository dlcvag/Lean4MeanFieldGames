/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierGradient

/-!
# The extension of a function on `(0,T) × 𝕋ᵈ` by its terminal value

For `u` on the cylinder and `u_T` on the torus, the extension of Gomes–Üçer
(`main.tex` 2260, `eq:upsilon-extension`) is `υ* = u` for `0 < t < T`, `υ* = u_T` for `t ≥ T`;
we also set `υ* = 0` for `t ≤ 0` (only the half mollifier at times `t ≥ 0` sees the values for
`t > 0`, and this makes the lift locally integrable on all of `ℝ × ℝᵈ`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The extension `υ*` of `u` on `(0,T) × 𝕋ᵈ` by the terminal value `u_T` (and by `0` for
`t ≤ 0`). -/
def extendTerminal (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ) (uT : UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  if z.1 ≤ 0 then 0 else if z.1 < T then u z else uT z.2

theorem extendTerminal_of_mem {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT : UnitAddTorus (Fin d) → ℝ} {z : ℝ × UnitAddTorus (Fin d)} (h0 : 0 < z.1)
    (hT : z.1 < T) : extendTerminal T u uT z = u z := by
  simp [extendTerminal, not_le.2 h0, hT]

theorem extendTerminal_of_ge {T : ℝ} (hT : 0 < T) {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT : UnitAddTorus (Fin d) → ℝ} {z : ℝ × UnitAddTorus (Fin d)} (h : T ≤ z.1) :
    extendTerminal T u uT z = uT z.2 := by
  simp [extendTerminal, not_le.2 (hT.trans_le h), not_lt.2 h]

theorem extendTerminal_of_nonpos {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {uT : UnitAddTorus (Fin d) → ℝ} {z : ℝ × UnitAddTorus (Fin d)} (h : z.1 ≤ 0) :
    extendTerminal T u uT z = 0 := by
  simp [extendTerminal, h]

/-- Restricting the cylinder measure of `(0,b)` to the strip `(0,T)` gives a smaller measure than
the cylinder measure of `(0,T)`. -/
theorem cylinderMeasure_restrict_le (b T : ℝ) :
    (cylinderMeasure d b).restrict (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) ≤
      cylinderMeasure d T := by
  unfold cylinderMeasure
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
  exact Measure.restrict_mono inter_subset_left le_rfl

/-- The extension is integrable on every strip `(0,b) × 𝕋ᵈ`. -/
theorem integrable_extendTerminal {T : ℝ} (hT : 0 < T) {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : Integrable u (cylinderMeasure d T)) {uT : UnitAddTorus (Fin d) → ℝ}
    (huT : Integrable uT (torusMeasure d)) (b : ℝ) :
    Integrable (extendTerminal T u uT) (cylinderMeasure d b) := by
  set A : Set (ℝ × UnitAddTorus (Fin d)) := Ioo 0 T ×ˢ univ with hA
  have h1 : Integrable (A.indicator u) (cylinderMeasure d b) := by
    rw [integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    exact hu.mono_measure (cylinderMeasure_restrict_le b T)
  have h2 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      (Ici T).indicator (fun _ => (1 : ℝ)) z.1 * uT z.2) (cylinderMeasure d b) := by
    unfold cylinderMeasure
    refine Integrable.mul_prod (f := fun t : ℝ => (Ici T).indicator (fun _ => (1 : ℝ)) t)
      (g := uT) ?_ huT
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  refine (h1.add h2).congr ?_
  have hae : ∀ᵐ z ∂cylinderMeasure d b, z.1 ∈ Ioo 0 b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae] with z hz
  by_cases hzT : z.1 < T
  · rw [extendTerminal_of_mem hz.1 hzT]
    simp [hA, indicator, hz.1, hzT, not_le.2 hzT]
  · rw [extendTerminal_of_ge hT (not_lt.1 hzT)]
    simp [hA, indicator, hzT, not_lt.1 hzT]

/-- The lift of the extension is locally integrable. -/
theorem locallyIntegrable_extendTerminal {T : ℝ} (hT : 0 < T)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (cylinderMeasure d T))
    {uT : UnitAddTorus (Fin d) → ℝ} (huT : Integrable uT (torusMeasure d)) :
    LocallyIntegrable (periodicLift (extendTerminal T u uT)) volume := by
  refine locallyIntegrable_periodicLift fun R => ?_
  have hb := integrable_extendTerminal hT hu huT (|R| + 1)
  set B : Set (ℝ × UnitAddTorus (Fin d)) := Ioo 0 (|R| + 1) ×ˢ univ with hB
  have hind : Integrable (B.indicator (extendTerminal T u uT))
      ((volume.restrict (Icc (-R) R)).prod (torusMeasure d)) := by
    rw [integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine hb.mono_measure ?_
    unfold cylinderMeasure
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
    exact Measure.restrict_mono inter_subset_left le_rfl
  refine hind.congr ?_
  have hae : ∀ᵐ z ∂((volume.restrict (Icc (-R) R)).prod (torusMeasure d)), z.1 ∈ Icc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hae] with z hz
  by_cases h : z.1 ≤ 0
  · rw [extendTerminal_of_nonpos h]
    have hnot : z ∉ B := by
      rintro ⟨⟨h1, _⟩, _⟩
      exact absurd h1 (not_lt.2 h)
    exact indicator_of_notMem hnot _
  · have hz0 : 0 < z.1 := not_le.1 h
    have : z ∈ B := ⟨⟨hz0, by linarith [hz.2, le_abs_self R]⟩, mem_univ _⟩
    exact indicator_of_mem this _

end

end AnalysisBase.BoundedVariation
