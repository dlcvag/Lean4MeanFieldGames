/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Nemytskii

/-!
# Nemytskii operators on `L^∞`

This module proves the `r = s = ∞` endpoint companion to `AnalysisBase.Lp.memLp_nemytskii`:

* `AnalysisBase.Lp.memLp_top_nemytskii`: under the Carathéodory conditions and the linear growth
  bound `|H x v| ≤ a x + C * ‖v‖` with `a ∈ L^∞(μ)`, the Nemytskii operator maps `L^∞(μ; E)` into
  `L^∞(μ)`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Nemytskii operators map `L^∞` into `L^∞`.** If `H` is measurable in `x`, continuous in `v` for
almost every `x`, and grows at most linearly like `a(x) + C ‖v‖` with `a ∈ L^∞(μ)`, then
`x ↦ H(x, u(x))` is in `L^∞(μ)` whenever `u` is in `L^∞(μ; E)`. -/
theorem memLp_top_nemytskii {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {H : α → E → ℝ}
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (H x))
    {a : α → ℝ} (ha : MemLp a ⊤ μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ v, |H x v| ≤ a x + C * ‖v‖)
    {u : α → E} (hu : MemLp u ⊤ μ) :
    MemLp (fun x => H x (u x)) ⊤ μ := by
  have hdom : MemLp (fun x => a x + |C| * ‖u x‖) ⊤ μ :=
    ha.add (hu.norm.const_mul |C|)
  refine hdom.mono' (aestronglyMeasurable_nemytskii hmeas hcont hu.aestronglyMeasurable) ?_
  filter_upwards [hgrowth] with x hx
  rw [Real.norm_eq_abs]
  calc
    |H x (u x)| ≤ a x + C * ‖u x‖ := hx (u x)
    _ ≤ a x + |C| * ‖u x‖ := by
      gcongr
      exact le_abs_self C

end AnalysisBase.Lp
