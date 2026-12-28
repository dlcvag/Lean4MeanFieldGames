/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianOfUnitIntegrand
import AnalysisBase.Stochastic.FilteredBrownianMotionNeg
import AnalysisBase.Stochastic.ItoIntegralChangeOfIntegrator
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWMul
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoProcessMultidimBrownian
import AnalysisBase.Stochastic.SDEPicardConvergence

/-!
# The driving Brownian motion of Tanaka's equation as an integral of the solution

Øksendal, *Stochastic Differential Equations*, Example 5.3.2, studies Tanaka's equation
`dX_t = sign(X_t) dB_t`, `X_0 = 0`, where `sign(x) = 1` for `x ≥ 0` and `-1` for `x < 0` (so
`sign(0) = 1`, unlike Mathlib's `Real.sign`). Every weak solution `X` is a Brownian motion for the
filtration (`isFilteredPreBrownianReal_of_tanaka`), and so is `-X`
(`IsFilteredPreBrownianReal.neg`). The change of integrator
(`itoIntegral_ae_eq_itoIntegral_mul`) then gives back the driving Brownian motion from the
solution in two ways:

* `B_t = ∫_0^t sign(X_s) dX_s`, since `∫_0^t sign(X) dX = ∫_0^t sign(X)² dB` and `sign(X)² = 1`;
* `B_t = ∫_0^t sign(-X_s) d(-X_s)`, since `-X_t = ∫_0^t (-sign(X_s)) dB_s` and
  `∫_0^t sign(-X) d(-X) = ∫_0^t sign(-X) (-sign(X)) dB`, whose integrand is `1` except where
  `X = 0`. That set is null for `dt ⊗ P`, since `X_t` is Gaussian with variance `t`, so
  `P(X_t = 0) = 0`, for every `t > 0`.

These identities are groundwork for the absence of a strong solution in Example 5.3.2. The book
proves it with Tanaka's formula and local time; the project goes by the reflection `X ↦ -X`
instead, which needs `B` as the same functional of `X` and of `-X`.

## Main results

* `AnalysisBase.Stochastic.measure_prod_eq_zero_of_isPreBrownianReal`: the zero set
  `{(t, ω) : X_t(ω) = 0}` of a jointly measurable pre-Brownian motion is null for `dt ⊗ P` on
  `[S, T] × Ω`.
* `AnalysisBase.Stochastic.ae_eq_itoIntegralW_sign_of_tanaka`: for a weak solution `X` of Tanaka's
  equation, `B_t = ∫_0^t sign(X_s) dX_s` almost surely.
* `AnalysisBase.Stochastic.ae_eq_itoIntegralW_sign_neg_of_tanaka`: for a weak solution `X` of
  Tanaka's equation, `B_t = ∫_0^t sign(-X_s) d(-X_s)` almost surely.
-/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- **The zero set of a Brownian motion is null for `dt ⊗ P`** (used for Øksendal,
Example 5.3.2): for a pre-Brownian motion `X` whose map `(t, ω) ↦ X_t(ω)` is jointly measurable,
the set `{(t, ω) : X_t(ω) = 0}` is null for `dt ⊗ P` on `[S, T] × Ω`. For each time `t ≠ 0`, `X_t`
is Gaussian with variance `t`, so `P(X_t = 0) = 0`, and the time `0` is Lebesgue-null. -/
theorem measure_prod_eq_zero_of_isPreBrownianReal (hX : IsPreBrownianReal X P)
    (hXm : Measurable (Function.uncurry X)) (S T : ℝ≥0) :
    ((timeVolume S T).prod P) {p | X p.1 p.2 = 0} = 0 := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  have hs : MeasurableSet {p : ℝ≥0 × Ω | X p.1 p.2 = 0} := hXm (measurableSet_singleton 0)
  rw [Measure.measure_prod_null hs]
  have h0 : ∀ᵐ t ∂(timeVolume S T), t ∉ ({0} : Set ℝ≥0) :=
    measure_eq_zero_iff_ae_notMem.1 (timeVolume_singleton S T 0)
  filter_upwards [h0] with t ht
  have ht0 : t ≠ 0 := ht
  have := nullSingletonClass_gaussianReal (μ := 0) ht0
  change P {ω | X t ω = 0} = 0
  exact ((hX.hasLaw_eval t).measure_eq (p := fun x ↦ x = 0) (measurableSet_singleton 0)).trans
    (measure_singleton (0 : ℝ))

/-- **The driving Brownian motion of Tanaka's equation is `∫ sign(X) dX`** (Øksendal,
Example 5.3.2): let `B` be a real Brownian motion for `ℱ`, jointly measurable and with almost every
path continuous, and `X` a weak solution of Tanaka's equation `dX_t = sign(X_t) dB_t`, `X_0 = 0`,
where `sign(x) = 1` for `x ≥ 0` and `-1` for `x < 0`. Then `B_t = ∫_0^t sign(X_s) dX_s` almost
surely, for every `t`: `X` is a Brownian motion for `ℱ`, and by the change of integrator
`∫_0^t sign(X) dX = ∫_0^t sign(X)² dB = B_t`. -/
theorem ae_eq_itoIntegralW_sign_of_tanaka (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P)
    (hX0 : X 0 =ᵐ[P] 0) (s : ℝ≥0) :
    B s =ᵐ[P] itoIntegralW X ℱ P 0 s (fun r ω ↦ if 0 ≤ X r ω then 1 else -1) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hXB := isFilteredPreBrownianReal_of_tanaka hB hBm hBc hX hX0
  obtain ⟨hvm, hva, -⟩ := hX.mem_itoClassW 0
  have hv1 : ∀ t ω, |(if 0 ≤ X t ω then (1 : ℝ) else -1)| ≤ 1 := fun t ω ↦ by
    split_ifs <;> norm_num
  have hvL : MemLp (Function.uncurry fun t ω ↦ if 0 ≤ X t ω then (1 : ℝ) else -1) 2
      ((timeVolume 0 s).prod P) :=
    MemLp.of_bound hvm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact hv1 p.1 p.2)
  -- `X_t = ∫_0^t sign(X) dB`.
  have hXv : ∀ t ≤ s, X t =ᵐ[P] itoIntegralW B ℱ P 0 t
      (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) := fun t _ ↦ by
    filter_upwards [hX.ae_eq t, hX0] with ω h h0
    simpa [h0] using h
  -- The change of integrator: `∫_0^s sign(X) dX = ∫_0^s sign(X)² dB = ∫_0^s 1 dB`.
  have hchange := itoIntegral_ae_eq_itoIntegral_mul hB hXB hvm hva hv1 hXv hvm hva hvL
  have hsq : itoIntegral B ℱ P 0 s (fun t ω ↦
      (if 0 ≤ X t ω then (1 : ℝ) else -1) * (if 0 ≤ X t ω then (1 : ℝ) else -1)) =
      itoIntegral B ℱ P 0 s (fun _ _ ↦ 1) := by
    congr 1
    funext t ω
    split_ifs <;> norm_num
  rw [hsq] at hchange
  have h1L : MemLp (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) 2
      ((timeVolume 0 s).prod P) :=
    memLp_const 1
  exact (itoIntegralW_one_ae hB hBc s).symm.trans
    ((itoIntegralW_ae_eq_itoIntegral hB zero_le measurable_const (fun _ ↦ measurable_const)
      h1L).trans (hchange.symm.trans (itoIntegralW_ae_eq_itoIntegral hXB zero_le hvm hva hvL).symm))

/-- **The driving Brownian motion of Tanaka's equation is `∫ sign(-X) d(-X)`** (Øksendal,
Example 5.3.2): let `B` be a real Brownian motion for `ℱ`, jointly measurable and with almost every
path continuous, and `X` a weak solution of Tanaka's equation `dX_t = sign(X_t) dB_t`, `X_0 = 0`,
where `sign(x) = 1` for `x ≥ 0` and `-1` for `x < 0`. Then `B_t = ∫_0^t sign(-X_s) d(-X_s)` almost
surely, for every `t`: `-X` is a Brownian motion for `ℱ` with `-X_t = ∫_0^t (-sign(X)) dB`, and
by the change of integrator `∫_0^t sign(-X) d(-X) = ∫_0^t sign(-X) (-sign(X)) dB`, whose integrand
is `1` except on the `dt ⊗ P`-null set where `X = 0`. -/
theorem ae_eq_itoIntegralW_sign_neg_of_tanaka (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsContinuousItoProcess X (fun _ _ ↦ 0) (fun t ω ↦ if 0 ≤ X t ω then 1 else -1) B ℱ P)
    (hX0 : X 0 =ᵐ[P] 0) (s : ℝ≥0) :
    B s =ᵐ[P] itoIntegralW (fun r ω ↦ -X r ω) ℱ P 0 s
      (fun r ω ↦ if 0 ≤ -X r ω then 1 else -1) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hXB := isFilteredPreBrownianReal_of_tanaka hB hBm hBc hX hX0
  have hYB := hXB.neg
  obtain ⟨hvm, hva, -⟩ := hX.mem_itoClassW 0
  -- The integrand `g = -sign(X)` of `-X` against `B`.
  have hgm : Measurable (Function.uncurry fun t ω ↦ -(if 0 ≤ X t ω then (1 : ℝ) else -1)) :=
    hvm.neg
  have hga : Adapted ℱ fun t ω ↦ -(if 0 ≤ X t ω then (1 : ℝ) else -1) := fun t ↦ (hva t).neg
  have hg1 : ∀ t ω, |-(if 0 ≤ X t ω then (1 : ℝ) else -1)| ≤ 1 := fun t ω ↦ by
    split_ifs <;> norm_num
  -- The integrand `h = sign(-X)` against `-X`.
  have hhm : Measurable (Function.uncurry fun t ω ↦ if 0 ≤ -X t ω then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const hX.measurable.neg) measurable_const
      measurable_const
  have hha : Adapted ℱ fun t ω ↦ if 0 ≤ -X t ω then (1 : ℝ) else -1 := fun t ↦
    Measurable.ite (measurableSet_le measurable_const (hX.adapted t).neg) measurable_const
      measurable_const
  have hhL : MemLp (Function.uncurry fun t ω ↦ if 0 ≤ -X t ω then (1 : ℝ) else -1) 2
      ((timeVolume 0 s).prod P) :=
    MemLp.of_bound hhm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      change ‖(if 0 ≤ -X p.1 p.2 then (1 : ℝ) else -1)‖ ≤ 1
      split_ifs <;> norm_num)
  -- `-X_t = ∫_0^t (-sign(X)) dB`.
  have hYg : ∀ t ≤ s, (fun ω ↦ -X t ω) =ᵐ[P] itoIntegralW B ℱ P 0 t
      (fun t ω ↦ -(if 0 ≤ X t ω then (1 : ℝ) else -1)) := fun t _ ↦ by
    have hmul := itoIntegralW_mul_left_ae hB zero_le (ξ := fun _ ↦ (-1 : ℝ)) measurable_const
      (hX.mem_itoClassW t)
    have hfun : (fun t ω ↦ (fun _ ↦ (-1 : ℝ)) ω * (if 0 ≤ X t ω then (1 : ℝ) else -1)) =
        fun t ω ↦ -(if 0 ≤ X t ω then (1 : ℝ) else -1) := by
      funext t ω
      ring
    rw [hfun] at hmul
    filter_upwards [hX.ae_eq t, hX0, hmul] with ω h h0 hm
    rw [hm]
    simp only [h0, Pi.zero_apply, integral_zero, zero_add] at h
    rw [h]
    ring
  -- The change of integrator: `∫_0^s sign(-X) d(-X) = ∫_0^s sign(-X) (-sign(X)) dB`.
  have hchange := itoIntegral_ae_eq_itoIntegral_mul hB hYB hgm hga hg1 hYg hhm hha hhL
  -- The integrand `sign(-X) (-sign(X))` is `1` off the null set `{X = 0}`.
  have hnull := measure_prod_eq_zero_of_isPreBrownianReal hXB.toIsPreBrownianReal hX.measurable 0 s
  have hprod : Function.uncurry (fun t ω ↦ (if 0 ≤ -X t ω then (1 : ℝ) else -1) *
      -(if 0 ≤ X t ω then (1 : ℝ) else -1)) =ᵐ[(timeVolume 0 s).prod P]
      Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
    have hp0 : X p.1 p.2 ≠ 0 := hp
    change (if 0 ≤ -X p.1 p.2 then (1 : ℝ) else -1) * -(if 0 ≤ X p.1 p.2 then (1 : ℝ) else -1) = 1
    rcases hp0.lt_or_gt with hlt | hgt
    · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr hlt)]
      norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left hgt.le]
      norm_num
  have hone : itoIntegral B ℱ P 0 s (fun t ω ↦ (if 0 ≤ -X t ω then (1 : ℝ) else -1) *
      -(if 0 ≤ X t ω then (1 : ℝ) else -1)) = itoIntegral B ℱ P 0 s (fun _ _ ↦ 1) :=
    itoIntegral_congr_ae hprod
  rw [hone] at hchange
  have h1L : MemLp (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) 2
      ((timeVolume 0 s).prod P) :=
    memLp_const 1
  exact (itoIntegralW_one_ae hB hBc s).symm.trans
    ((itoIntegralW_ae_eq_itoIntegral hB zero_le measurable_const (fun _ ↦ measurable_const)
      h1L).trans (hchange.symm.trans (itoIntegralW_ae_eq_itoIntegral hYB zero_le hhm hha hhL).symm))

end AnalysisBase.Stochastic
