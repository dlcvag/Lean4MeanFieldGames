/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Nemytskii operators between `Lᵖ` spaces
-/

open MeasureTheory Filter Topology

namespace AnalysisBase.Lp

/-- **Nemytskii operators map `L^r` into `L^s`.** If `H` is measurable in `x`, continuous in `v` for
almost every `x`, and grows at most like `a(x) + C |v|^{r/s}` with `a ∈ L^s`, then `x ↦ H(x, u(x))`
is in `L^s` whenever `u` is in `L^r`. -/
theorem memLp_nemytskii {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {H : α → E → ℝ} (hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (H x)) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {a : α → ℝ} (ha : MemLp a (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ v, |H x v| ≤ a x + C * ‖v‖ ^ (r / s))
    {u : α → E} (hu : MemLp u (ENNReal.ofReal r) μ) :
    MemLp (fun x => H x (u x)) (ENNReal.ofReal s) μ := by
  sorry

/-- **Nemytskii operators are continuous from `L^r` to `L^s`** under the same hypotheses. -/
theorem tendsto_nemytskii {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {H : α → E → ℝ} (hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (H x)) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {a : α → ℝ} (ha : MemLp a (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ v, |H x v| ≤ a x + C * ‖v‖ ^ (r / s))
    {u : ℕ → α → E} {u₀ : α → E} (hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) μ)
    (hu₀ : MemLp u₀ (ENNReal.ofReal r) μ)
    (hlim : Tendsto (fun n => eLpNorm (u n - u₀) (ENNReal.ofReal r) μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => H x (u n x) - H x (u₀ x)) (ENNReal.ofReal s) μ) atTop
      (𝓝 0) := by
  sorry

end AnalysisBase.Lp
