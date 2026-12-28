/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Interface to TauCeti's products of weighted measures

Thin interface layer restating `TauCeti.pi_withDensity₀` and `TauCeti.pi_withDensity`, from
`TauCeti/MeasureTheory/Measure/PiWithDensity.lean`, in `AnalysisBase.Stochastic.Upstream`.
Nothing is proved here: library modules multiply coordinatewise densities, for instance to compute
the finite-dimensional laws of Brownian motion, without importing TauCeti directly.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Stochastic.Upstream

variable {ι : Type*} [Fintype ι] {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)}

/-- **Coordinatewise densities multiply.** For a finite family of σ-finite measures `μ i` and
almost everywhere measurable densities `f i` whose weighted measures are σ-finite, the product of
the weighted measures `(μ i).withDensity (f i)` is the product measure weighted by the product
density `x ↦ ∏ i, f i (x i)`. -/
theorem pi_withDensity₀ (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) :=
  TauCeti.pi_withDensity₀ μ hf

/-- **Coordinatewise densities multiply**, for measurable densities; see `pi_withDensity₀` for the
almost everywhere measurable version. -/
theorem pi_withDensity (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) :=
  TauCeti.pi_withDensity μ hf

end AnalysisBase.Stochastic.Upstream
