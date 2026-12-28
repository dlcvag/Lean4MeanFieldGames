/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.BrownianExistence
import AnalysisBase.Stochastic.BrownianMotionFourthMoment
import AnalysisBase.Stochastic.BrownianMotionVersion
import AnalysisBase.Stochastic.KolmogorovDyadic

/-!
# Kolmogorov's continuity theorem

Øksendal, *Stochastic Differential Equations*, Theorem 2.2.3, p. 14. A process `X` in `ℝⁿ`
satisfies Kolmogorov's condition (2.2.13) when for every `T > 0` there are positive constants `α`,
`β`, `D`, which may depend on `T`, with `E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for
`0 ≤ s, t ≤ T`, the expectation being the lower Lebesgue integral. Such a process has a continuous
version (Definition 2.2.2): a process `Y` with measurable values and every path continuous, such
that `Y_t = X_t` almost surely for every `t`.

For a real process, almost every path has dyadic increments bounded by the summable threshold
`a n = (n + 1) ^ (-2)` (`KolmogorovDyadic.lean`). The continuation `dyadicContinuationWith a x` of
a path `x` is its extension from the dyadic points (`dyadicExtension`) when its dyadic increments
are bounded by `a`, and `0` otherwise. Every path of it is continuous (`DyadicExtension.lean`), and
it is measurable at each time, as the pointwise limit of the values at the dyadic floors on the
measurable event where the increments are bounded. It is a version of `X`: at a time `t`, the
values of `X` at the dyadic floors of `t` converge to it almost surely, and to `X t` in
probability, by Markov's inequality with the moment of order `α`, so the two limits agree almost
surely. A process in `ℝⁿ` is treated one coordinate at a time, since each coordinate satisfies
Kolmogorov's condition with the same constants.

Brownian motion satisfies the condition with `α = 4` and `β = 1`, by its fourth moment
(`BrownianMotionFourthMoment.lean`), so it has a continuous version, as Øksendal remarks after the
theorem (p. 15), and the version is again a Brownian motion, since it has the same
finite-dimensional laws (`IsPreBrownianMotion.congr`).

## Main definitions

* `AnalysisBase.Stochastic.dyadicContinuationWith a x`: the extension of a path `x` from the
  dyadic times when its dyadic increments are bounded by `a`, and `0` otherwise.

## Main results

* `AnalysisBase.Stochastic.dyadicContinuationWith_ae_eq`: the continuation is a version of `X`
  when almost every path has bounded dyadic increments and `X` is continuous in probability along
  the dyadic floors.
* `AnalysisBase.Stochastic.exists_continuous_version_real`: Kolmogorov's continuity theorem, the
  real case.
* `AnalysisBase.Stochastic.exists_continuous_version`: Kolmogorov's continuity theorem
  (Øksendal, Theorem 2.2.3), for `ℝⁿ`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version`: Brownian motion has a
  continuous version, which is again a Brownian motion (p. 15).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Continuation

/-- The continuation of a path `x` known at the dyadic times, with threshold `a`: its extension
from the dyadic times (`dyadicExtension`) when, on every `[0, N]`, its increments between
consecutive dyadic points of level `n` are at most `a n` for all large `n`, and `0` otherwise.
`dyadicContinuation` is the case `a n = (9 / 10) ^ n`. -/
noncomputable def dyadicContinuationWith (a : ℕ → ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  open Classical in
  if DyadicIncrementsBounded a x then dyadicExtension x else 0

/-- On a path with dyadic increments bounded by `a`, the continuation is the extension from the
dyadic times. -/
lemma dyadicContinuationWith_of_bounded {a : ℕ → ℝ} {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) : dyadicContinuationWith a x = dyadicExtension x := by
  simp [dyadicContinuationWith, hx]

/-- On a path whose dyadic increments are not bounded by `a`, the continuation is `0`. -/
lemma dyadicContinuationWith_of_not_bounded {a : ℕ → ℝ} {x : ℝ≥0 → ℝ}
    (hx : ¬ DyadicIncrementsBounded a x) : dyadicContinuationWith a x = 0 := by
  simp [dyadicContinuationWith, hx]

/-- For a summable threshold `a`, every path of the continuation is continuous. -/
theorem continuous_dyadicContinuationWith {a : ℕ → ℝ} (ha : Summable a) (x : ℝ≥0 → ℝ) :
    Continuous (dyadicContinuationWith a x) := by
  by_cases hx : DyadicIncrementsBounded a x
  · rw [dyadicContinuationWith_of_bounded hx]
    exact continuous_dyadicExtension ha hx
  · rw [dyadicContinuationWith_of_not_bounded hx]
    exact continuous_const

/-- On a path with dyadic increments bounded by a summable threshold `a`, the values at the dyadic
floors of `t` converge to the continuation at `t`. -/
lemma tendsto_dyadicContinuationWith {a : ℕ → ℝ} (ha : Summable a) {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) (t : ℝ≥0) :
    Tendsto (fun n ↦ x (dyadicFloor n t)) atTop (𝓝 (dyadicContinuationWith a x t)) := by
  rw [dyadicContinuationWith_of_bounded hx]
  exact tendsto_dyadicExtension ha hx t

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a process with measurable values and a summable threshold `a`, the continuation of its
paths is measurable at each time: it is the pointwise limit of the values at the dyadic floors on
the measurable event where the dyadic increments are bounded by `a`, and `0` off it. -/
theorem measurable_dyadicContinuationWith {a : ℕ → ℝ} (ha : Summable a) {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (t : ℝ≥0) :
    Measurable fun ω ↦ dyadicContinuationWith a (Y · ω) t := by
  classical
  let G := {ω | DyadicIncrementsBounded a (Y · ω)}
  have hG : MeasurableSet G := measurableSet_dyadicIncrementsBounded hY a
  refine measurable_of_tendsto_metrizable (f := fun n ↦ G.piecewise (Y (dyadicFloor n t)) 0)
    (fun n ↦ Measurable.piecewise hG (hY _) measurable_const) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ G
  · simp only [Set.piecewise_eq_of_mem _ _ _ hω]
    exact tendsto_dyadicContinuationWith ha hω t
  · simp only [Set.piecewise_eq_of_notMem _ _ _ hω]
    rw [dyadicContinuationWith_of_not_bounded hω]
    exact tendsto_const_nhds

end Continuation

section Version

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The continuation is a version.** If almost every path of a process `X` with measurable
values has dyadic increments bounded by a summable threshold `a`, and the values of `X` at the
dyadic floors of `t` converge to `X t` in probability, then the continuation of the paths agrees
with `X t` almost surely. -/
theorem dyadicContinuationWith_ae_eq [IsFiniteMeasure P] {a : ℕ → ℝ} (ha : Summable a)
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hgood : ∀ᵐ ω ∂P, DyadicIncrementsBounded a (X · ω)) {t : ℝ≥0}
    (ht : TendstoInMeasure P (fun n ↦ X (dyadicFloor n t)) atTop (X t)) :
    (fun ω ↦ dyadicContinuationWith a (X · ω) t) =ᵐ[P] X t := by
  have h1 : TendstoInMeasure P (fun n ↦ X (dyadicFloor n t)) atTop
      (fun ω ↦ dyadicContinuationWith a (X · ω) t) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hXm _).aestronglyMeasurable) ?_
    filter_upwards [hgood] with ω hω
    exact tendsto_dyadicContinuationWith ha hω t
  exact tendstoInMeasure_ae_unique h1 ht

/-- Under Kolmogorov's condition, the values of `X` at the dyadic floors of `t` converge to `X t`
in probability: by Markov's inequality with the moment of order `α`, the probability that they
differ by at least `ε` is at most `D 2 ^ (-n) / ε ^ α`. -/
theorem tendstoInMeasure_dyadicFloor_of_lintegral_le {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β)))
    (t : ℝ≥0) : TendstoInMeasure P (fun n ↦ X (dyadicFloor n t)) atTop (X t) := by
  obtain ⟨α, β, D, hα, hβ, hD, hmom⟩ := hX (t + 1) (by positivity)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hbound : ∀ n : ℕ, P {ω | ε ≤ dist (X (dyadicFloor n t) ω) (X t ω)} ≤
      ENNReal.ofReal (D * ((2 : ℝ) ^ n)⁻¹ / ε ^ α) := by
    intro n
    have hs : dyadicFloor n t ≤ t + 1 := (dyadicFloor_le n t).trans le_self_add
    have hm := hmom t (dyadicFloor n t) le_self_add hs
    have hd : |((dyadicFloor n t : ℝ≥0) : ℝ) - t| ^ (1 + β) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      have h1 : |((dyadicFloor n t : ℝ≥0) : ℝ) - t| ≤ ((2 : ℝ) ^ n)⁻¹ := by
        rw [← Real.dist_eq]
        exact dist_dyadicFloor_le n t
      have h2 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      calc |((dyadicFloor n t : ℝ≥0) : ℝ) - t| ^ (1 + β) ≤ (((2 : ℝ) ^ n)⁻¹) ^ (1 + β) :=
            Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
        _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) h2 (by linarith)
        _ = ((2 : ℝ) ^ n)⁻¹ := Real.rpow_one _
    have hm' : ∫⁻ ω, ‖X (dyadicFloor n t) ω - X t ω‖ₑ ^ α ∂P ≤
        ENNReal.ofReal (D * ((2 : ℝ) ^ n)⁻¹) :=
      hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd hD.le))
    refine le_trans (measure_mono fun ω hω ↦ ?_) (meas_le_abs_le_of_lintegral_rpow_le
      (Z := fun ω ↦ X (dyadicFloor n t) ω - X t ω) ((hXm _).sub (hXm _)).aemeasurable hα hε hm')
    simpa [Real.dist_eq] using hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    hbound
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have h : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa using (h.const_mul D).div_const (ε ^ α)

end Version

/-- **Kolmogorov's continuity theorem, real case** (Øksendal, Theorem 2.2.3). Let `X` be a real
process with measurable values such that for every `T > 0` there are positive constants `α`, `β`,
`D` with `E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T`. Then `X` has a continuous
version: a process `Y` with measurable values and every path continuous, such that `Y t = X t`
almost surely for every `t`. -/
theorem exists_continuous_version_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β))) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  have ha := summable_inv_add_one_sq
  refine ⟨fun t ω ↦ dyadicContinuationWith (fun n ↦ (((n : ℝ) + 1) ^ 2)⁻¹) (X · ω) t,
    fun t ↦ measurable_dyadicContinuationWith ha hXm t,
    fun ω ↦ continuous_dyadicContinuationWith ha _, fun t ↦ ?_⟩
  exact dyadicContinuationWith_ae_eq ha hXm (ae_dyadicIncrementsBounded_of_lintegral_le hXm hX)
    (tendstoInMeasure_dyadicFloor_of_lintegral_le hXm hX t)

/-- **Kolmogorov's continuity theorem** (Øksendal, Theorem 2.2.3). Let `X` be a process in `ℝⁿ`
with measurable values such that for every `T > 0` there are positive constants `α`, `β`, `D` with
`E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T` (2.2.13). Then `X` has a continuous
version: a process `Y` with measurable values and every path continuous, such that `Y t = X t`
almost surely for every `t`. -/
theorem exists_continuous_version {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β))) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ t, Y t =ᵐ[P] X t := by
  -- Each coordinate satisfies Kolmogorov's condition with the same constants.
  have hcoord : ∀ i : Fin n, ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ t, Y t =ᵐ[P] fun ω ↦ X t ω i := by
    intro i
    refine exists_continuous_version_real (X := fun t ω ↦ X t ω i) (fun t ↦ ?_) fun T hT ↦ ?_
    · exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (hXm t))
    · obtain ⟨α, β, D, hα, hβ, hD, h⟩ := hX T hT
      refine ⟨α, β, D, hα, hβ, hD, fun s t hs ht ↦
        (lintegral_mono fun ω ↦ ?_).trans (h s t hs ht)⟩
      refine ENNReal.rpow_le_rpow ?_ hα.le
      rw [← PiLp.sub_apply]
      exact PiLp.enorm_apply_le _ i
  choose Y hYm hYc hYv using hcoord
  refine ⟨fun t ω ↦ WithLp.toLp 2 (fun i ↦ Y i t ω), fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
  · refine (WithLp.measurable_toLp 2 _).comp ?_
    exact measurable_pi_iff.2 fun i ↦ hYm i t
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hYc i ω)
  · filter_upwards [ae_all_iff.2 fun i ↦ hYv i t] with ω hω
    refine PiLp.ext fun i ↦ ?_
    simpa using hω i

/-- **Brownian motion has a continuous version** (Øksendal, p. 15, after Theorem 2.2.3). A
pre-Brownian motion `B` in `ℝⁿ` started at `x`, with measurable values, satisfies Kolmogorov's
condition with `α = 4` and `β = 1`, since `E[|B_t - B_s|⁴] = n (n + 2) |t - s|²`. So it has a
continuous version `Y`, with measurable values and every path continuous, and `Y` is a Brownian
motion started at `x`: it has the finite-dimensional laws of `B`, and continuous paths. -/
theorem IsPreBrownianMotion.exists_continuous_version {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hB : IsPreBrownianMotion B x P)
    (hBm : ∀ t, Measurable (B t)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ (∀ t, Y t =ᵐ[P] B t) ∧ IsBrownianMotion Y x P := by
  have := hB.isProbabilityMeasure
  have hK := hB.isKolmogorovProcess hBm
  -- the fourth moment gives Kolmogorov's condition with `α = 4`, `β = 1` on every `[0, T]`
  have hmom : ∀ s t : ℝ≥0, ∫⁻ ω, ‖B t ω - B s ω‖ₑ ^ (4 : ℝ) ∂P ≤
      ENNReal.ofReal (((n : ℝ) * (n + 2) + 1) * |(t : ℝ) - s| ^ (1 + 1 : ℝ)) := by
    intro s t
    have h1 := hK.kolmogorovCondition t s
    simp_rw [edist_eq_enorm_sub] at h1
    refine h1.trans ?_
    rw [edist_dist, NNReal.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    gcongr
    push_cast
    linarith
  obtain ⟨Y, hYm, hYc, hYB⟩ := AnalysisBase.Stochastic.exists_continuous_version hBm fun T _ ↦
    ⟨4, 1, (n : ℝ) * (n + 2) + 1, by norm_num, by norm_num, by positivity,
      fun s t _ _ ↦ hmom s t⟩
  exact ⟨Y, hYm, hYc, hYB,
    ⟨hB.congr hBm hYm fun t ↦ (hYB t).symm, Filter.Eventually.of_forall hYc⟩⟩

end AnalysisBase.Stochastic
