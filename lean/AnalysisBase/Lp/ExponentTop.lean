/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.LpExponentTop

/-!
# The limit of the `Lᵖ` norms as `p → ∞`

On a finite measure space the `Lᵖ` norms tend to the essential supremum. The proof is TauCeti's,
reached through `AnalysisBase.Interface.LpExponentTop`.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- **The `Lᵖ` norms tend to the essential supremum.** For a finite measure and an a.e. strongly
measurable `f`, `‖f‖_p` tends to `‖f‖_∞` as `p → ∞`, in `[0, ∞]`. -/
theorem tendsto_eLpNorm_atTop {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → F} (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun p : ℝ≥0 => eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) :=
  Upstream.tendsto_eLpNorm_atTop hf

end AnalysisBase.Lp
