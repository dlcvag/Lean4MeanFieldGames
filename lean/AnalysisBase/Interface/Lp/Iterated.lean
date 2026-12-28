/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Iterated `L^p` norms on product measures: interface to TauCeti

Thin interface layer re-exporting TauCeti's measurability and Tonelli/Fubini-type iterated `L^p`
extended seminorm identity on product measures for every exponent `p : ℝ≥0∞`, including the
essential-supremum endpoint `p = ∞`, from TauCeti revision
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (Lean/Mathlib `v4.35.0`), corresponding to
`TauCeti/MeasureTheory/Function/Lp/Iterated.lean`.

## Main declarations

* `AnalysisBase.Lp.aestronglyMeasurable_eLpNorm_prod_right`: slicewise `eLpNorm` of a product
  `AEStronglyMeasurable` function is `AEStronglyMeasurable` (upstream
  `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right`).
* `AnalysisBase.Lp.eLpNorm_prod_eq_eLpNorm_eLpNorm`: product `eLpNorm` equals iterated slice
  `eLpNorm` for every `p : ℝ≥0∞`, including `p = ∞` (upstream
  `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`).
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- The slicewise `L^p` extended seminorm `x ↦ eLpNorm (fun y => f (x, y)) p ν` of an
`AEStronglyMeasurable` function on a product measure is `AEStronglyMeasurable` for every
`p : ℝ≥0∞` (upstream `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right`). -/
theorem aestronglyMeasurable_eLpNorm_prod_right
    {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
    [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} [SFinite ν] {p : ℝ≥0∞}
    {f : α × β → ε} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun x => eLpNorm (fun y => f (x, y)) p ν) μ :=
  hf.eLpNorm_prod_right

/-- The `L^p` extended seminorm on a product measure equals the iterated `L^p` extended seminorm
of the slices for every `p : ℝ≥0∞`, including `p = ∞`
(upstream `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`). -/
theorem eLpNorm_prod_eq_eLpNorm_eLpNorm
    {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
    [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} [SFinite ν] {p : ℝ≥0∞}
    {f : α × β → ε} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f p (μ.prod ν) = eLpNorm (fun x => eLpNorm (fun y => f (x, y)) p ν) p μ :=
  TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf

end AnalysisBase.Lp
