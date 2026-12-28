/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The region under the graph of a Lebesgue measurable function

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 2.3 (p. 87): if `f : ℝ^n → [0, ∞]` is `ℒⁿ`-measurable then
`A = {(x, y) | x ∈ ℝ^n, y ∈ ℝ, 0 ≤ y ≤ f x}` is `ℒⁿ⁺¹`-measurable.

In Mathlib "`ℒⁿ`-measurable" is `AEMeasurable f volume` (equivalently, measurable for the
completed `σ`-algebra), and "`ℒⁿ⁺¹`-measurable" is `NullMeasurableSet A volume` for the product
measure `volume` on `ℝ^n × ℝ`. The set `A` is written with `ENNReal.ofReal y ≤ f x`, which for
`y ≥ 0` means `y ≤ f x`, with `f x = ∞` allowed.
-/

namespace AnalysisBase.Lp

open MeasureTheory Set
open scoped ENNReal

/-- **Lemma 2.3** (Evans–Gariepy, p. 87). For `f : ℝ^n → [0, ∞]` Lebesgue measurable, the region
under the graph `{(x, y) | 0 ≤ y ≤ f x}` is Lebesgue measurable in `ℝ^n × ℝ`. -/
theorem nullMeasurableSet_regionUnderGraph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    NullMeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 ≤ f p.1}
      (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  have hg : Measurable (hf.mk f) := hf.measurable_mk
  have hmeas : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 ≤ hf.mk f p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  refine hmeas.nullMeasurableSet.congr ?_
  have hae : ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)), f p.1 = hf.mk f p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := (volume : Measure ℝ))).ae hf.ae_eq_mk
  filter_upwards [hae] with p hp
  simp only [hp]

end AnalysisBase.Lp
