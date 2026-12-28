/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.IteratedLogarithmLower
import AnalysisBase.Stochastic.IteratedLogarithmUpper

/-!
# The law of the iterated logarithm

Øksendal, *Stochastic Differential Equations*, Theorem 5.1.2, p. 68: for a real Brownian motion
`B`, `limsup_{t → ∞} B_t / √(2 t log log t) = 1` almost surely. The book cites it (Lamperti 1977,
§22) without proof.

The two halves are proved separately. The upper one,
`IsFilteredPreBrownianReal.ae_eventually_div_sqrt_two_mul_log_log_le`, says that almost surely
`B_t ≤ (1 + ε) √(2 t log log t)` for all large `t`, for every `ε > 0`: Doob's inequality for the
exponential martingale `exp (c B_t - c² t / 2)` and the Borel–Cantelli lemma at the times `θ^k`,
`θ > 1`. It needs the paths to be continuous almost surely, and a filtration for which `B` is a
Brownian motion, here the natural one. The lower one, `ae_frequently_le_div_sqrt_two_mul_log_log`,
says that almost surely `B_t ≥ (1 - ε) √(2 t log log t)` for arbitrarily large `t`: the
independent increments over `[θ^k, θ^{k+1}]`, a lower bound for the Gaussian tail, and the second
Borel–Cantelli lemma. Together they determine the `limsup` in `ℝ`
(`limsup_eq_of_eventually_le_of_frequently_ge`).

## Main results

* `AnalysisBase.Stochastic.limsup_eq_of_eventually_le_of_frequently_ge`: a real function that is
  eventually at most `a + ε` and frequently at least `a - ε`, for every `ε > 0`, has `limsup` `a`.
* `AnalysisBase.Stochastic.ae_limsup_div_sqrt_two_mul_log_log_eq_one`: the law of the iterated
  logarithm (Øksendal, Theorem 5.1.2).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- If, for every `ε > 0`, eventually `f ≤ a + ε` and frequently `a - ε ≤ f` along `l`, then
`limsup f l = a`. -/
theorem limsup_eq_of_eventually_le_of_frequently_ge {α : Type*} {l : Filter α} {f : α → ℝ}
    {a : ℝ} (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ a + ε)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ᶠ x in l, a - ε ≤ f x) : limsup f l = a := by
  have hbdd : IsBoundedUnder (· ≤ ·) l f := isBoundedUnder_of_eventually_le (hu 1 one_pos)
  have hcob : IsCoboundedUnder (· ≤ ·) l f := IsCoboundedUnder.of_frequently_ge (hl 1 one_pos)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcob (hu ε hε))
    (le_of_forall_sub_le fun ε hε ↦ le_limsup_of_frequently_le (hl ε hε) hbdd)

/-- **The law of the iterated logarithm** (Øksendal, Theorem 5.1.2): for a real Brownian motion
`B` with measurable values, `limsup_{t → ∞} B_t / √(2 t log log t) = 1` almost surely. -/
theorem ae_limsup_div_sqrt_two_mul_log_log_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / √(2 * t * Real.log (Real.log t))) atTop = 1 := by
  have hF := isFilteredPreBrownianReal_natural hB.toIsPreBrownianReal
    fun t ↦ (hBm t).stronglyMeasurable
  filter_upwards [hF.ae_eventually_div_sqrt_two_mul_log_log_le hB.cont,
    ae_frequently_le_div_sqrt_two_mul_log_log hB.toIsPreBrownianReal hBm] with ω hu hl
  exact limsup_eq_of_eventually_le_of_frequently_ge hu hl

end AnalysisBase.Stochastic
