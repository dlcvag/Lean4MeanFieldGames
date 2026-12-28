/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop

/-!
# Interface to TauCeti's limit of the `Lᵖ` norms as `p → ∞`

Thin interface layer restating `TauCeti.tendsto_eLpNorm_atTop`, from
`TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean`, in `AnalysisBase.Lp.Upstream`.
Nothing is proved here: library modules use the limit without importing TauCeti directly. The
statement to cite is `AnalysisBase.Lp.tendsto_eLpNorm_atTop`, in `AnalysisBase.Lp.ExponentTop`.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp.Upstream

/-- **The `Lᵖ` norms tend to the essential supremum.** For a finite measure and an a.e. strongly
measurable `f`, `‖f‖_p` tends to `‖f‖_∞` as `p → ∞`, in `[0, ∞]`. -/
theorem tendsto_eLpNorm_atTop {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → F} (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun p : ℝ≥0 => eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) :=
  TauCeti.tendsto_eLpNorm_atTop hf

end AnalysisBase.Lp.Upstream
