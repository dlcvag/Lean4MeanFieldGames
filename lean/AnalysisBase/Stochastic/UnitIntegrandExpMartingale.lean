/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoFormula
import AnalysisBase.Stochastic.ItoIntegralW

/-!
# The exponential martingales of an Itô integral with a unit integrand

Groundwork for the "if" half of Øksendal, *Stochastic Differential Equations*, Theorem 8.4.2, with
`n = m = 1`: if `v² = 1` and `Y` is a continuous version of `t ↦ ∫_0^t v dB`, then for every real
`u` the processes `exp(u²t/2) cos(u Y_t)` and `exp(u²t/2) sin(u Y_t)` are martingales. For an
adapted process with `Y_0 = 0`, these martingale properties give `E[e^{iu(Y_t - Y_s)} | ℱ_s] =
e^{-u²(t - s)/2}`, so that `Y` is a Brownian motion for `ℱ`; that step is proved separately.

A version `Y` of `t ↦ ∫_0^t v dB` starts at `0`, since the integral over `[0, 0]` is `0`, and so
it is the Itô process `dY_t = v dB_t` (Definition 4.1.1). For `g(t, x) = exp(u²t/2) cos(u x)`,
Itô's formula (Theorem 4.1.2) makes `g(t, Y_t)` the Itô process with drift
`∂ₜg + ½ ∂ₓₓg v² = ½ u² g (1 - v²)`, which vanishes when `v² = 1`, and with diffusion
`∂ₓg(t, Y_t) v_t`, which is bounded on `[0, T] × Ω`. So `g(t, Y_t) = 1 + ∫_0^t ∂ₓg v dB` almost
surely, with the integral of Definition 3.1.6, and the indefinite Itô integral of a process of
`V(0, t)` is a martingale (Corollary 3.2.6). The same holds for `exp(u²t/2) sin(u x)`, which starts
at `0`.

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_self_ae`: the integral over `[S, S]` is `0`.
* `AnalysisBase.Stochastic.martingale_of_isItoProcess_of_drift_eq_zero`: an adapted Itô process
  with zero drift, a constant start and a square integrable diffusion is a martingale.
* `AnalysisBase.Stochastic.ae_eq_zero_of_ae_eq_itoIntegralW`: a version of `t ↦ ∫_0^t v dB` is
  `0` at time `0`.
* `AnalysisBase.Stochastic.isItoProcess_of_ae_eq_itoIntegralW`: a version of `t ↦ ∫_0^t v dB` is
  the Itô process `dY_t = v dB_t`.
* `AnalysisBase.Stochastic.martingale_exp_mul_cos_of_sq_eq_one`: `exp(u²t/2) cos(u Y_t)` is a
  martingale when `v² = 1`.
* `AnalysisBase.Stochastic.martingale_exp_mul_sin_of_sq_eq_one`: `exp(u²t/2) sin(u Y_t)` is a
  martingale when `v² = 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-! ### A version of the indefinite integral is an Itô process -/

/-- Lebesgue measure on the degenerate time interval `[S, S]` is zero. -/
private lemma timeVolume_self_eq_zero (S : ℝ≥0) : timeVolume S S = 0 := by
  have h := timeVolume_singleton S S S
  rw [timeVolume, Set.Icc_self, Measure.restrict_apply_self] at h
  rw [timeVolume, Set.Icc_self]
  exact Measure.restrict_eq_zero.2 h

/-- **The Itô integral over a degenerate interval is zero**: for a real Brownian motion `B` for
`ℱ`, the integral (3.3.1) of any process over `[S, S]` is `0` almost surely, since there the zero
elementary process approximates every process. -/
theorem itoIntegralW_self_ae (hB : IsFilteredPreBrownianReal B ℱ P) (S : ℝ≥0)
    (f : ℝ≥0 → Ω → ℝ) : itoIntegralW B ℱ P S S f =ᵐ[P] 0 := by
  have h0 := timeVolume_self_eq_zero S
  -- the zero elementary process approximates `f` on `[S, S]`, a null set of times
  have h := tendstoInMeasure_itoIntegralW hB le_rfl (f := f)
    (φ := fun _ ↦ (0 : ElementaryGen ℱ S S →₀ ℝ))
    (fun ω ↦ by rw [h0]; exact aemeasurable_zero_measure) (fun ε hε ↦ by
      simp [h0, not_le.mpr hε])
  -- and its integrals are `0`
  have h' : TendstoInMeasure P (fun _ : ℕ ↦ ⇑(elementaryIntegral B ℱ P S S 0)) atTop 0 := by
    refine TendstoInMeasure.congr_left (f := fun _ ↦ (0 : Ω → ℝ))
      (fun _ ↦ by rw [map_zero]; exact (Lp.coeFn_zero _ _ _).symm) fun ε hε ↦ ?_
    simp [hε.ne']
  exact tendstoInMeasure_ae_unique h h'

/-- **A version of the indefinite Itô integral starts at `0`**: for a real Brownian motion `B` for
`ℱ`, if `Y_t = ∫_0^t v dB` almost surely for each `t`, with the integral (3.3.1) of Øksendal's
Section 3.3, then `Y_0 = 0` almost surely, since the integral over `[0, 0]` is `0`. -/
theorem ae_eq_zero_of_ae_eq_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    {v : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) :
    Y 0 =ᵐ[P] 0 :=
  (hY 0).trans (itoIntegralW_self_ae hB 0 v)

/-- **A version of the indefinite Itô integral is an Itô process** (Øksendal, Definition 4.1.1):
for a real Brownian motion `B` for `ℱ` and `v ∈ W(0, T)` for every `T`, a process `Y` with
`Y_t = ∫_0^t v dB` almost surely for each `t` is the Itô process `dY_t = v dB_t`, with zero
drift. -/
theorem isItoProcess_of_ae_eq_itoIntegralW (hB : IsFilteredPreBrownianReal B ℱ P)
    {v : ℝ≥0 → Ω → ℝ} (hv : ∀ T, v ∈ itoClassW ℱ P 0 T)
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) :
    IsItoProcess Y (fun _ _ ↦ 0) v B ℱ P where
  mem_itoClassW := hv
  measurable_drift := measurable_const
  adapted_drift := fun _ ↦ measurable_const
  ae_lintegral_drift_lt_top := Eventually.of_forall fun ω t ↦ by simp
  ae_eq t := by
    filter_upwards [hY t, ae_eq_zero_of_ae_eq_itoIntegralW hB hY] with ω h1 h2
    simp [h1, h2]

/-! ### Itô processes with zero drift are martingales -/

/-- A jointly measurable adapted process with `v² = 1` lies in the class `W(0, T)` of
Definition 3.3.2, for every `T`. -/
private lemma mem_itoClassW_of_sq_eq_one {v : ℝ≥0 → Ω → ℝ}
    (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) (hv : ∀ t ω, v t ω ^ 2 = 1)
    (T : ℝ≥0) : v ∈ itoClassW ℱ P 0 T :=
  ⟨hvm, hva, Eventually.of_forall fun ω ↦ by
    simp only [hv, ENNReal.ofReal_one, lintegral_one]
    exact measure_lt_top _ _⟩

/-- A jointly measurable process bounded by `C` on `[0, T] × Ω` is square integrable on
`[0, T] × Ω`, for a finite measure `P`. -/
private lemma memLp_uncurry_of_abs_le [IsFiniteMeasure P] {w : ℝ≥0 → Ω → ℝ}
    (hwm : Measurable (Function.uncurry w)) {T : ℝ≥0} {C : ℝ}
    (hC : ∀ s ≤ T, ∀ ω, |w s ω| ≤ C) :
    MemLp (Function.uncurry w) 2 ((timeVolume 0 T).prod P) := by
  have hae : ∀ᵐ z ∂((timeVolume 0 T).prod P), z.1 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine MemLp.of_bound hwm.aestronglyMeasurable C ?_
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs]
  exact hC z.1 hz.2 z.2

/-- **An Itô process with zero drift and a square integrable diffusion is a martingale**
(Øksendal, Corollary 3.2.6): for a real Brownian motion `B` for `ℱ`, if `dM_t = a dt + w dB_t`
with `a = 0`, `M_0 = c` almost surely, `M` adapted and `w` square integrable on `[0, T] × Ω` for
every `T`, then `M_t = c + ∫_0^t w dB` almost surely, and so `M` is a martingale. -/
theorem martingale_of_isItoProcess_of_drift_eq_zero
    (hB : IsFilteredPreBrownianReal B ℱ P) {M a w : ℝ≥0 → Ω → ℝ}
    (hM : IsItoProcess M a w B ℱ P) (ha : ∀ t ω, a t ω = 0) {c : ℝ}
    (hc : M 0 =ᵐ[P] fun _ ↦ c) (hMa : StronglyAdapted ℱ M)
    (hw : ∀ T, MemLp (Function.uncurry w) 2 ((timeVolume 0 T).prod P)) :
    Martingale M ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hwm := (hM.mem_itoClassW 0).1
  have hwa := (hM.mem_itoClassW 0).2.1
  -- `M_t = c + ∫_0^t w dB` almost surely, with the integral of Definition 3.1.6
  have hrep : ∀ t, M t =ᵐ[P] (fun _ ↦ c) + ⇑(itoIntegral B ℱ P 0 t w) := by
    intro t
    have hint0 : ∀ ω, ∫ s, a s ω ∂(timeVolume 0 t) = 0 := fun ω ↦ by simp [ha]
    filter_upwards [hM.ae_eq t, hc,
      itoIntegralW_ae_eq_itoIntegral hB (zero_le : (0 : ℝ≥0) ≤ t) hwm hwa (hw t)]
      with ω h1 h2 h3
    rw [h1, h2, h3, hint0, add_zero]
    rfl
  refine ⟨hMa, fun s t hst ↦ ?_⟩
  have hint : Integrable (itoIntegral B ℱ P 0 t w) P := (Lp.memLp _).integrable one_le_two
  refine (condExp_congr_ae (hrep t)).trans ?_
  refine (condExp_add (integrable_const c) hint _).trans ?_
  rw [condExp_const (ℱ.le s)]
  filter_upwards [condExp_itoIntegral hB hwm hwa hst (hw t), hrep s] with ω h1 h2
  rw [Pi.add_apply, h1, h2]
  rfl

/-! ### The derivatives of `exp(u²t/2) cos(u x)` and `exp(u²t/2) sin(u x)` -/

/-- The time derivative of `exp(u²t/2) c` on `[0, ∞)` is `u²/2 exp(u²t/2) c`. -/
private lemma derivWithin_exp_mul_const (u c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun r ↦ Real.exp (u ^ 2 * r / 2) * c) (Set.Ici 0) t =
      u ^ 2 / 2 * Real.exp (u ^ 2 * t / 2) * c := by
  have h : HasDerivAt (fun r : ℝ ↦ u ^ 2 * r / 2) (u ^ 2 / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul (u ^ 2)).div_const 2
  rw [(h.exp.mul_const c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t (Set.mem_Ici.2 ht))]
  ring

/-- The space derivative of `exp(u²r/2) cos(u x)` is `-u exp(u²r/2) sin(u x)`. -/
private lemma deriv_exp_mul_cos (u r : ℝ) :
    deriv (fun x ↦ Real.exp (u ^ 2 * r / 2) * Real.cos (u * x)) =
      fun x ↦ -u * Real.exp (u ^ 2 * r / 2) * Real.sin (u * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ ↦ u * x) u x := by
    simpa using (hasDerivAt_id' x).const_mul u
  rw [(h.cos.const_mul (Real.exp (u ^ 2 * r / 2))).deriv]
  ring

/-- The second space derivative of `exp(u²r/2) cos(u x)` is `-u² exp(u²r/2) cos(u x)`. -/
private lemma deriv_deriv_exp_mul_cos (u r x : ℝ) :
    deriv (deriv fun x ↦ Real.exp (u ^ 2 * r / 2) * Real.cos (u * x)) x =
      -(u ^ 2 * Real.exp (u ^ 2 * r / 2) * Real.cos (u * x)) := by
  rw [deriv_exp_mul_cos]
  have h : HasDerivAt (fun x : ℝ ↦ u * x) u x := by
    simpa using (hasDerivAt_id' x).const_mul u
  rw [(h.sin.const_mul (-u * Real.exp (u ^ 2 * r / 2))).deriv]
  ring

/-- The space derivative of `exp(u²r/2) sin(u x)` is `u exp(u²r/2) cos(u x)`. -/
private lemma deriv_exp_mul_sin (u r : ℝ) :
    deriv (fun x ↦ Real.exp (u ^ 2 * r / 2) * Real.sin (u * x)) =
      fun x ↦ u * Real.exp (u ^ 2 * r / 2) * Real.cos (u * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ ↦ u * x) u x := by
    simpa using (hasDerivAt_id' x).const_mul u
  rw [(h.sin.const_mul (Real.exp (u ^ 2 * r / 2))).deriv]
  ring

/-- The second space derivative of `exp(u²r/2) sin(u x)` is `-u² exp(u²r/2) sin(u x)`. -/
private lemma deriv_deriv_exp_mul_sin (u r x : ℝ) :
    deriv (deriv fun x ↦ Real.exp (u ^ 2 * r / 2) * Real.sin (u * x)) x =
      -(u ^ 2 * Real.exp (u ^ 2 * r / 2) * Real.sin (u * x)) := by
  rw [deriv_exp_mul_sin]
  have h : HasDerivAt (fun x : ℝ ↦ u * x) u x := by
    simpa using (hasDerivAt_id' x).const_mul u
  rw [(h.cos.const_mul (u * Real.exp (u ^ 2 * r / 2))).deriv]
  ring

/-- **The drift of `exp(u²t/2) cos(u Y_t)` vanishes when `v² = 1`**: the drift
`∂ₜg + ∂ₓg · 0 + ½ ∂ₓₓg z²` of Itô's formula (Øksendal, Theorem 4.1.2) for
`g(t, x) = exp(u²t/2) cos(u x)` is `½ u² g (1 - z²) = 0` when `z² = 1`. -/
private lemma drift_exp_mul_cos_eq_zero (u y z : ℝ) (hz : z ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun r ↦ Real.exp (u ^ 2 * r / 2) * Real.cos (u * y)) (Set.Ici 0) t +
      deriv (fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.cos (u * x)) y * 0 +
      deriv (deriv fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.cos (u * x)) y * z ^ 2 / 2 = 0 := by
  rw [derivWithin_exp_mul_const u _ ht, deriv_deriv_exp_mul_cos, hz]
  ring

/-- **The drift of `exp(u²t/2) sin(u Y_t)` vanishes when `v² = 1`**: the drift
`∂ₜg + ∂ₓg · 0 + ½ ∂ₓₓg z²` of Itô's formula (Øksendal, Theorem 4.1.2) for
`g(t, x) = exp(u²t/2) sin(u x)` is `½ u² g (1 - z²) = 0` when `z² = 1`. -/
private lemma drift_exp_mul_sin_eq_zero (u y z : ℝ) (hz : z ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun r ↦ Real.exp (u ^ 2 * r / 2) * Real.sin (u * y)) (Set.Ici 0) t +
      deriv (fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.sin (u * x)) y * 0 +
      deriv (deriv fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.sin (u * x)) y * z ^ 2 / 2 = 0 := by
  rw [derivWithin_exp_mul_const u _ ht, deriv_deriv_exp_mul_sin, hz]
  ring

/-- For `t ≤ T`, `exp(u²t/2) ≤ exp(u²T/2)`. -/
private lemma exp_sq_mul_le (u : ℝ) {t T : ℝ} (htT : t ≤ T) :
    Real.exp (u ^ 2 * t / 2) ≤ Real.exp (u ^ 2 * T / 2) := by
  gcongr

/-- The diffusion `∂ₓ(exp(u²t/2) cos(u x)) z` of `exp(u²t/2) cos(u Y_t)` is at most
`|u| exp(u²T/2)` for `t ≤ T` and `z² = 1`. -/
private lemma abs_deriv_exp_mul_cos_mul_le (u y z : ℝ) (hz : z ^ 2 = 1) {t T : ℝ}
    (htT : t ≤ T) :
    |deriv (fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.cos (u * x)) y * z| ≤
      |u| * Real.exp (u ^ 2 * T / 2) := by
  simp only [deriv_exp_mul_cos]
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hz' : |z| ≤ 1 := (sq_le_one_iff_abs_le_one z).1 hz.le
  have hs : |Real.sin (u * y)| ≤ 1 := Real.abs_sin_le_one _
  have hE := exp_sq_mul_le u htT
  calc |u| * Real.exp (u ^ 2 * t / 2) * |Real.sin (u * y)| * |z|
      ≤ |u| * Real.exp (u ^ 2 * t / 2) * 1 * 1 := by gcongr
    _ ≤ |u| * Real.exp (u ^ 2 * T / 2) := by rw [mul_one, mul_one]; gcongr

/-- The diffusion `∂ₓ(exp(u²t/2) sin(u x)) z` of `exp(u²t/2) sin(u Y_t)` is at most
`|u| exp(u²T/2)` for `t ≤ T` and `z² = 1`. -/
private lemma abs_deriv_exp_mul_sin_mul_le (u y z : ℝ) (hz : z ^ 2 = 1) {t T : ℝ}
    (htT : t ≤ T) :
    |deriv (fun x ↦ Real.exp (u ^ 2 * t / 2) * Real.sin (u * x)) y * z| ≤
      |u| * Real.exp (u ^ 2 * T / 2) := by
  simp only [deriv_exp_mul_sin]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hz' : |z| ≤ 1 := (sq_le_one_iff_abs_le_one z).1 hz.le
  have hs : |Real.cos (u * y)| ≤ 1 := Real.abs_cos_le_one _
  have hE := exp_sq_mul_le u htT
  calc |u| * Real.exp (u ^ 2 * t / 2) * |Real.cos (u * y)| * |z|
      ≤ |u| * Real.exp (u ^ 2 * t / 2) * 1 * 1 := by gcongr
    _ ≤ |u| * Real.exp (u ^ 2 * T / 2) := by rw [mul_one, mul_one]; gcongr

/-! ### The exponential martingales -/

/-- **`exp(u²t/2) cos(u Y_t)` is a martingale** (groundwork for Øksendal, Theorem 8.4.2, with
`n = m = 1`): let `B` be a real Brownian motion for `ℱ`, jointly measurable and with almost every
path continuous, and let `v` be jointly measurable and adapted, with `v² = 1`. If `Y` is jointly
measurable, adapted, with almost every path continuous, and `Y_t = ∫_0^t v dB` almost surely for
each `t`, then for every real `u` the process `exp(u²t/2) cos(u Y_t)` is a martingale for `ℱ`.
By Itô's formula (Theorem 4.1.2) it is `1 + ∫_0^t ∂ₓg(s, Y_s) v_s dB_s` almost surely, with
`g(t, x) = exp(u²t/2) cos(u x)` and a bounded integrand. -/
theorem martingale_exp_mul_cos_of_sq_eq_one (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {v : ℝ≥0 → Ω → ℝ} (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v)
    (hv : ∀ t ω, v t ω ^ 2 = 1)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hY : ∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) (u : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.cos (u * Y t ω)) ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hX := isItoProcess_of_ae_eq_itoIntegralW hB (mem_itoClassW_of_sq_eq_one hvm hva hv) hY
  have hg : ContDiffOn ℝ 2
      (Function.uncurry fun r x ↦ Real.exp (u ^ 2 * r / 2) * Real.cos (u * x))
      (Set.Ici 0 ×ˢ Set.univ) :=
    (by fun_prop :
      ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Real.exp (u ^ 2 * p.1 / 2) * Real.cos (u * p.2)).contDiffOn
  -- Itô's formula for `g(t, x) = exp(u²t/2) cos(u x)`
  have hI := isItoProcess_comp hB hBm hBc hX hYm hYa hYc hg
  refine martingale_of_isItoProcess_of_drift_eq_zero hB hI
    (fun t ω ↦ drift_exp_mul_cos_eq_zero u (Y t ω) (v t ω) (hv t ω) (NNReal.coe_nonneg t))
    (c := 1) ?_ (fun t ↦ ?_) fun T ↦ ?_
  · -- `g(0, Y_0) = cos(u Y_0) = 1`
    filter_upwards [ae_eq_zero_of_ae_eq_itoIntegralW hB hY] with ω hω
    simp [hω]
  · exact ((Real.measurable_cos.comp ((hYa t).const_mul u)).const_mul _).stronglyMeasurable
  · exact memLp_uncurry_of_abs_le (hI.mem_itoClassW 0).1 fun s hs ω ↦
      abs_deriv_exp_mul_cos_mul_le u (Y s ω) (v s ω) (hv s ω) (NNReal.coe_le_coe.2 hs)

/-- **`exp(u²t/2) sin(u Y_t)` is a martingale** (groundwork for Øksendal, Theorem 8.4.2, with
`n = m = 1`): let `B` be a real Brownian motion for `ℱ`, jointly measurable and with almost every
path continuous, and let `v` be jointly measurable and adapted, with `v² = 1`. If `Y` is jointly
measurable, adapted, with almost every path continuous, and `Y_t = ∫_0^t v dB` almost surely for
each `t`, then for every real `u` the process `exp(u²t/2) sin(u Y_t)` is a martingale for `ℱ`.
By Itô's formula (Theorem 4.1.2) it is `∫_0^t ∂ₓg(s, Y_s) v_s dB_s` almost surely, with
`g(t, x) = exp(u²t/2) sin(u x)` and a bounded integrand. -/
theorem martingale_exp_mul_sin_of_sq_eq_one (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {v : ℝ≥0 → Ω → ℝ} (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v)
    (hv : ∀ t ω, v t ω ^ 2 = 1)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hY : ∀ t, Y t =ᵐ[P] itoIntegralW B ℱ P 0 t v) (u : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (u ^ 2 * (t : ℝ) / 2) * Real.sin (u * Y t ω)) ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hX := isItoProcess_of_ae_eq_itoIntegralW hB (mem_itoClassW_of_sq_eq_one hvm hva hv) hY
  have hg : ContDiffOn ℝ 2
      (Function.uncurry fun r x ↦ Real.exp (u ^ 2 * r / 2) * Real.sin (u * x))
      (Set.Ici 0 ×ˢ Set.univ) :=
    (by fun_prop :
      ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Real.exp (u ^ 2 * p.1 / 2) * Real.sin (u * p.2)).contDiffOn
  -- Itô's formula for `g(t, x) = exp(u²t/2) sin(u x)`
  have hI := isItoProcess_comp hB hBm hBc hX hYm hYa hYc hg
  refine martingale_of_isItoProcess_of_drift_eq_zero hB hI
    (fun t ω ↦ drift_exp_mul_sin_eq_zero u (Y t ω) (v t ω) (hv t ω) (NNReal.coe_nonneg t))
    (c := 0) ?_ (fun t ↦ ?_) fun T ↦ ?_
  · -- `g(0, Y_0) = sin(u Y_0) = 0`
    filter_upwards [ae_eq_zero_of_ae_eq_itoIntegralW hB hY] with ω hω
    simp [hω]
  · exact ((Real.measurable_sin.comp ((hYa t).const_mul u)).const_mul _).stronglyMeasurable
  · exact memLp_uncurry_of_abs_le (hI.mem_itoClassW 0).1 fun s hs ω ↦
      abs_deriv_exp_mul_sin_mul_le u (Y s ω) (v s ω) (hv s ω) (NNReal.coe_le_coe.2 hs)

end AnalysisBase.Stochastic
