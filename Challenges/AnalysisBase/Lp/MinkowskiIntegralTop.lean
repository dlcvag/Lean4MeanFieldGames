/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Minkowski's integral inequality in `eLpNorm` form (`1 ≤ p ≤ ∞`)
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Minkowski's integral inequality** in `eLpNorm` form, covering all `1 ≤ p ≤ ∞` for jointly
measurable functions valued in `[0, ∞]`. -/
theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    eLpNorm (fun x => ∫⁻ y, F x y ∂ν) p μ ≤
      ∫⁻ y, eLpNorm (fun x => F x y) p μ ∂ν := by
  sorry

end AnalysisBase.Lp
