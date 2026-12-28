/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Convergence in intermediate Lebesgue spaces

Target statements for `AnalysisBase.Lp.IntermediateConvergence`:

* `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le`
* `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Convergence in intermediate Lebesgue spaces (difference-bound form).** On any measure space
`(α, μ)`, for exponents `1 ≤ p ≤ q < r ≤ ∞` and a finite constant `C ≠ ⊤`, if `f n → g` in `L^p(μ)`
and `‖f n - g‖_{L^r(μ)} ≤ C` for every `n`, then `f n → g` in `L^q(μ)`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {p q r C : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤)
    {f : ℕ → α → E} {g : α → E}
    (hconv : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0))
    (hbdd : ∀ n, eLpNorm (f n - g) r μ ≤ C) :
    Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0) := by
  sorry

/-- **Convergence in intermediate Lebesgue spaces.** On any measure space `(α, μ)`, for exponents
`1 ≤ p ≤ q < r ≤ ∞` and a finite constant `C ≠ ⊤`, if `f n → g` in `L^p(μ)` and both `f n` and `g`
satisfy `‖f n‖_{L^r(μ)} ≤ C` and `‖g‖_{L^r(μ)} ≤ C` for every `n`, then `f n → g` in `L^q(μ)`. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_of_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {p q r C : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤)
    {f : ℕ → α → E} {g : α → E}
    (hconv : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0))
    (hf : ∀ n, eLpNorm (f n) r μ ≤ C)
    (hg : eLpNorm g r μ ≤ C) :
    Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Lp
