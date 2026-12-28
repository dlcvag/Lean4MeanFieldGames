/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: approximation in probability by elementary processes (Øksendal, Section 3.3)

Target statement for Øksendal, *Stochastic Differential Equations*, Section 3.3, after
Definition 3.3.2: a process `f` of the class `W(S, T)`, jointly measurable, adapted to `ℱ`, with
`∫_S^T f² dt < ∞` almost surely, is approximated by step functions `f_n` in the sense that
`∫_S^T (f_n - f)² dt → 0` in probability. The step functions are elementary processes
(`ElementaryGen`, Øksendal (3.1.9)): finite combinations `∑ c_g e_g(ω) 1_{[a_g, b_g)}(t)` with
`S ≤ a_g ≤ b_g ≤ T` and each `e_g` bounded and `ℱ_{a_g}`-measurable.

* `AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Approximation in probability by elementary processes** (Øksendal, Section 3.3, after
Definition 3.3.2): for a finite measure `P` and a process `f` that is jointly measurable, adapted
to `ℱ`, and has `∫_S^T f² dt < ∞` almost surely, there are elementary processes `φ_n` on `[S, T]`
with `∫_S^T (φ_n - f)² dt → 0` in probability. -/
theorem exists_elementary_tendsto_lintegral_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞) :
    ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Stochastic
