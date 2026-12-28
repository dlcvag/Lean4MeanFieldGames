/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianExpMartingaleCriterion
import AnalysisBase.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ItoIntegralWLocalMartingale
import AnalysisBase.Stochastic.UnitIntegrandExpMartingale

/-! # An Itô integral with an integrand of square one is a Brownian motion

Let `B` be a real Brownian motion for the filtration `ℱ`, and `v` a jointly measurable adapted
process with `v² = 1`. A version `Y` of `t ↦ ∫_0^t v dB` that is jointly measurable, adapted and
has almost every path continuous is then a pre-Brownian motion for `ℱ`
(`IsFilteredPreBrownianReal`): it has the finite-dimensional laws of Brownian motion, and its
increments are independent of the past. With its continuous paths it is a Brownian motion for
`ℱ`. This is the "if" half of Øksendal's Theorem 8.4.2 for `n = m = 1`, in a stronger form: `Y`
is a Brownian motion for the filtration `ℱ`, not only in law.

By Itô's formula, `exp(u²t/2) cos(u Y_t)` and `exp(u²t/2) sin(u Y_t)` are martingales for every
real `u` (`martingale_exp_mul_cos_of_sq_eq_one`, `martingale_exp_mul_sin_of_sq_eq_one`), and an
adapted process starting at `0` with these martingales is a pre-Brownian motion for `ℱ`
(`isFilteredPreBrownianReal_of_martingale_cos_sin`).

When `ℱ_0` contains the null sets, such a version exists: the continuous version of the integral
on `W` is adapted (`exists_continuous_itoIntegralW`, `localMartingale_itoIntegralW`).

The book uses Theorem 8.4.2 for Tanaka's equation `dX_t = sign(X_t) dB_t`, `X_0 = 0` (Example
5.3.2), where `sign(x) = 1` for `x ≥ 0` and `-1` for `x < 0`: every weak solution is a Brownian
motion, which is the example's weak uniqueness. Mathlib's `Real.sign` has `Real.sign 0 = 0`, so
the book's sign is written out.

## Main results

* `AnalysisBase.Stochastic.isFilteredPreBrownianReal_of_ae_eq_itoIntegralW`: a version of
  `∫_0^t v dB` with `v² = 1` is a pre-Brownian motion for `ℱ`.
* `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal_itoIntegralW`: when `ℱ_0` contains
  the null sets, such a version exists, with every path continuous.
* `AnalysisBase.Stochastic.IsContinuousItoProcess.isFilteredPreBrownianReal_of_sq_eq_one`: a
  continuous Itô process `dX = v dB` with `X_0 = 0` and `v² = 1` is a pre-Brownian motion.
* `AnalysisBase.Stochastic.isFilteredPreBrownianReal_of_tanaka`: every weak solution of Tanaka's
  equation is a pre-Brownian motion, hence, with its continuous paths, a Brownian motion. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- **An Itô integral with an integrand of square one is a Brownian motion** (Øksendal, the "if"
half of Theorem 8.4.2 for `n = m = 1`): let `B` be a real Brownian motion for `ℱ`, jointly
measurable and with almost every path continuous, and `v` a jointly measurable adapted process
with `v² = 1`. A version `Y` of `t ↦ ∫_0^t v dB` that is jointly measurable, adapted and has
almost every path continuous is a pre-Brownian motion for `ℱ`, so a Brownian motion for `ℱ`. -/
theorem isFilteredPreBrownianReal_of_ae_eq_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {v : ℝ≥0 → Ω → ℝ} (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v)
    (hv : ∀ t ω, v t ω ^ 2 = 1)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hY : ∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) :
    IsFilteredPreBrownianReal Y ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact isFilteredPreBrownianReal_of_martingale_cos_sin hYa (ae_eq_zero_of_ae_eq_itoIntegralW hB hY)
    (martingale_exp_mul_cos_of_sq_eq_one hB hBm hBc hvm hva hv hYm hYa hYc hY)
    (martingale_exp_mul_sin_of_sq_eq_one hB hBm hBc hvm hva hv hYm hYa hYc hY)

/-- **A Brownian motion from an integrand of square one** (Øksendal, Theorem 8.4.2, and the
`B̃_t = ∫_0^t sign(B_s) dB_s` of Example 5.3.2): let `B` be a real Brownian motion for `ℱ`, jointly
measurable and with almost every path continuous, where `ℱ 0` contains the null sets, and `v` a
jointly measurable adapted process with `v² = 1`. Then `t ↦ ∫_0^t v dB` has a version that is
jointly measurable, adapted, has every path continuous, and is a pre-Brownian motion for `ℱ`. -/
theorem exists_isFilteredPreBrownianReal_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {v : ℝ≥0 → Ω → ℝ} (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v)
    (hv : ∀ t ω, v t ω ^ 2 = 1) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧ Adapted ℱ Y ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ (∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) ∧
      IsFilteredPreBrownianReal Y ℱ P := by
  have hvW : ∀ T, v ∈ itoClassW ℱ P 0 T := fun T ↦ ⟨hvm, hva, ae_of_all _ fun ω ↦ by
    simp only [hv, ENNReal.ofReal_one, lintegral_one]
    exact measure_lt_top _ _⟩
  obtain ⟨Y, hYm, hYc, hY⟩ := exists_continuous_itoIntegralW hB hBc hvW
  have hYa : Adapted ℱ Y := (localMartingale_itoIntegralW hB hBc hnull hvW hYm hYc hY).1
  have hYm' : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc hYm
  exact ⟨Y, hYm', hYa, hYc, hY, isFilteredPreBrownianReal_of_ae_eq_itoIntegralW hB hBm hBc hvm
    hva hv hYm' hYa (ae_of_all _ hYc) hY⟩

/-- **A continuous Itô process `dX = v dB` with `v² = 1` is a Brownian motion** (Øksendal, the
"if" half of Theorem 8.4.2 for `n = m = 1`): if `X` is a continuous Itô process with zero drift
and diffusion `v`, `v² = 1` and `X_0 = 0` almost surely, then `X` is a pre-Brownian motion for
`ℱ`, so, with its continuous paths, a Brownian motion for `ℱ`. -/
theorem IsContinuousItoProcess.isFilteredPreBrownianReal_of_sq_eq_one
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {X v : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousItoProcess X (fun _ _ ↦ 0) v B ℱ P) (hv : ∀ t ω, v t ω ^ 2 = 1)
    (hX0 : X 0 =ᵐ[P] 0) :
    IsFilteredPreBrownianReal X ℱ P := by
  obtain ⟨hvm, hva, -⟩ := hX.mem_itoClassW 0
  refine isFilteredPreBrownianReal_of_ae_eq_itoIntegralW hB hBm hBc hvm hva hv hX.measurable
    hX.adapted hX.ae_continuous fun t ↦ ?_
  filter_upwards [hX.ae_eq t, hX0] with ω h h0
  simpa [h0] using h

/-- **Every weak solution of Tanaka's equation is a Brownian motion** (Øksendal, Example 5.3.2,
the weak uniqueness): if `X` is a continuous Itô process with `dX_t = sign(X_t) dB_t`, where
`sign(x) = 1` for `x ≥ 0` and `-1` for `x < 0`, and `X_0 = 0` almost surely, then `X` is a
pre-Brownian motion for `ℱ`, so, with its continuous paths, a Brownian motion for `ℱ`. All weak
solutions therefore have the finite-dimensional laws of Brownian motion. -/
theorem isFilteredPreBrownianReal_of_tanaka (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P)
    (hX0 : X 0 =ᵐ[P] 0) :
    IsFilteredPreBrownianReal X ℱ P :=
  hX.isFilteredPreBrownianReal_of_sq_eq_one hB hBm hBc
    (fun t ω ↦ by split_ifs <;> norm_num) hX0

end AnalysisBase.Stochastic
