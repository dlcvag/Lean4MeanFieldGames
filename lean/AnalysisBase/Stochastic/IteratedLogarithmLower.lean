/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.GaussianTail

/-!
# The lower half of the law of the iterated logarithm

For a pre-Brownian motion `B` with measurable values, almost surely, for every `ε > 0`,
`B_t ≥ (1 - ε) √(2 t log log t)` for arbitrarily large `t`. This is the half of Øksendal,
*Stochastic Differential Equations*, Theorem 5.1.2, p. 68, which says
`limsup_{t → ∞} B_t / √(2 t log log t) ≥ 1` almost surely. It needs no continuity of the paths.

The proof is the classical one. Fix `M ≥ 2`, write `θ = M²`, `τ_k = θ^k` and
`h(t) = √(2 t log log t)`.

* The increments `B(τ_{k+1}) - B(τ_k)` are independent centred Gaussians of variance
  `τ_{k+1} - τ_k`. The lower bound for the Gaussian tail shows that the events
  `{B(τ_{k+1}) - B(τ_k) ≥ (1 - 1/M) h(τ_{k+1})}` have probabilities at least of order
  `1 / k`, so by the second Borel–Cantelli lemma infinitely many of them happen.
* Chernoff's bound and the first Borel–Cantelli lemma show that `B(τ_k) > -2 h(τ_k)` for all
  large `k`, and `h(τ_k) ≤ h(τ_{k+1}) / M`.
* Together, `B(τ_{k+1}) ≥ (1 - 3/M) h(τ_{k+1})` for infinitely many `k`. Countably many `M`
  give every `ε > 0`.

## Main results

* `AnalysisBase.Stochastic.ae_frequently_le_div_sqrt_two_mul_log_log`: almost surely, for every
  `ε > 0`, `1 - ε ≤ B_t / √(2 t log log t)` for arbitrarily large `t`.
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Lower

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `log (M²) > 1` for `M ≥ 2`, since `e < 4`. -/
private lemma one_lt_log_sq_of_two_le {M : ℝ} (hM : 2 ≤ M) : 1 < Real.log (M ^ 2) := by
  have h4 : (4 : ℝ) ≤ M ^ 2 := by nlinarith
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- The constant of the Gaussian lower tail, written with `w = a² / (2 v)`:
`(v / a) (2 π v)^{-1/2} e = e / (2 √(π w))`. -/
private lemma div_mul_inv_sqrt_eq {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (e : ℝ) :
    v / a * ((√(2 * π * v))⁻¹ * e) = e / (2 * √(π * (a ^ 2 / (2 * v)))) := by
  have hs : 0 < √(2 * π * v) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(2 * π * v) ^ 2 = 2 * π * v := Real.sq_sqrt (by positivity)
  have hr : √(π * (a ^ 2 / (2 * v))) = π * a / √(2 * π * v) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm,
      ← sq (√(2 * π * v)), hsq]
    field_simp
  rw [hr]
  generalize √(2 * π * v) = s at hs hsq ⊢
  have hv' : v = s ^ 2 / (2 * π) := by
    rw [hsq]
    field_simp
  rw [hv']
  field_simp

/-- **The Gaussian lower tail with `w = a² / (2 v)`**: if `X` has law `gaussianReal 0 v` with
`v > 0`, and `0 < a` with `v ≤ a²`, then `P[X ≥ a] ≥ e^{-(3/2 + w)} / (2 √(π w))`. -/
private lemma measure_ge_ge_exp_div {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) (hav : (v : ℝ) ≤ a ^ 2) :
    ENNReal.ofReal (rexp (-(3 / 2 + a ^ 2 / (2 * v))) / (2 * √(π * (a ^ 2 / (2 * v))))) ≤
      P {ω | a ≤ X ω} := by
  have h := measure_ge_ge_of_hasLaw_gaussianReal hX hv ha hav
  rwa [div_mul_inv_sqrt_eq (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)) ha] at h

/-- The real estimate behind the divergence: for `0 < q < 1` and `L ≥ 1`,
`e^{-(3/2 + q L)} / (2 √(π q L)) ≥ K e^{-L}` with `K = (1 - q) e^{-3/2} / (2 √(π q))`. -/
private lemma mul_exp_neg_le_exp_div {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hL : 1 ≤ L) :
    (1 - q) * rexp (-(3 / 2)) / (2 * √(π * q)) * rexp (-L) ≤
      rexp (-(3 / 2 + q * L)) / (2 * √(π * (q * L))) := by
  have hR : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have hS : 0 < √(π * q) := Real.sqrt_pos.2 (by positivity)
  have hRL : √L ≤ L := Real.sqrt_le_self_iff.2 (Or.inr hL)
  have hexp : (1 - q) * √L ≤ rexp ((1 - q) * L) := by
    have := Real.add_one_le_exp ((1 - q) * L)
    nlinarith
  have key : (1 - q) * √L * rexp (-L) ≤ rexp (-(q * L)) := by
    calc (1 - q) * √L * rexp (-L) ≤ rexp ((1 - q) * L) * rexp (-L) := by gcongr
      _ = rexp (-(q * L)) := by rw [← Real.exp_add]; ring_nf
  rw [← mul_assoc, Real.sqrt_mul (by positivity) L, neg_add, Real.exp_add]
  calc (1 - q) * rexp (-(3 / 2)) / (2 * √(π * q)) * rexp (-L)
      = rexp (-(3 / 2)) / (2 * (√(π * q) * √L)) * ((1 - q) * √L * rexp (-L)) := by
        field_simp
    _ ≤ rexp (-(3 / 2)) / (2 * (√(π * q) * √L)) * rexp (-(q * L)) := by gcongr
    _ = rexp (-(3 / 2)) * rexp (-(q * L)) / (2 * (√(π * q) * √L)) := by ring

/-- A series of `[0, ∞]` whose terms are eventually at least `c / (k + 1)`, with `c > 0`,
diverges. -/
private lemma tsum_eq_top_of_eventually_ofReal_le {f : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (c / ((k : ℝ) + 1)) ≤ f k) : ∑' k, f k = ∞ := by
  by_contra hne
  have hharm : ¬Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ by positivity).2
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine hharm (Summable.of_norm_bounded_eventually_nat
    ((ENNReal.summable_toReal hne).mul_left c⁻¹) ?_)
  filter_upwards [hf] with k hk
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.ne_top_of_tsum_ne_top hne k)] at hk
  rw [Real.norm_of_nonneg (by positivity)]
  calc 1 / ((k : ℝ) + 1) = c⁻¹ * (c / ((k : ℝ) + 1)) := by field_simp
    _ ≤ c⁻¹ * (f k).toReal := by gcongr

/-- **The second Borel–Cantelli lemma**, almost everywhere: independent measurable events whose
probabilities have an infinite sum happen infinitely often, almost surely. -/
private lemma ae_frequently_mem_of_iIndepSet {s : ℕ → Set Ω} (hsm : ∀ n, MeasurableSet (s n))
    (hs : iIndepSet s P) (hs' : ∑' n, P (s n) = ∞) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∈ s n := by
  have := hs.isProbabilityMeasure
  have hm : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
  filter_upwards [(ae_mem_iff_measure_eq hm.nullMeasurableSet).2
    (by rw [measure_limsup_eq_one hsm hs hs', measure_univ])] with ω hω
  exact mem_limsup_iff_frequently_mem.1 hω

/-- Events, each given by one increment of a pre-Brownian motion over a monotone sequence of
times, are independent. -/
private lemma iIndepSet_preimage_sub (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (a : ℕ → ℝ) :
    iIndepSet (fun k ↦ (fun ω ↦ B (τ (k + 1)) ω - B (τ k) ω) ⁻¹' Set.Ici (a k)) P := by
  refine (hB.hasIndepIncrements.nat hτ).iIndep.iIndepSets'.iIndepSet_of_mem
    (fun _ ↦ comap_measurable _ measurableSet_Ici) fun _ ↦ ?_
  exact ((hBm _).fun_sub (hBm _)) measurableSet_Ici

/-- One event of Step 1: for `M ≥ 2`, `θ = M²` and `L = log log θ^{k+1} ≥ 2`, the event
`{B(θ^{k+1}) - B(θ^k) ≥ (1 - 1/M) √(2 θ^{k+1} L)}` has probability at least `c / (k + 1)`, where
`c = K / log θ`, `K = (1 - q) e^{-3/2} / (2 √(π q))` and `q = (M - 1) / (M + 1)`. -/
private lemma ofReal_div_le_measure_lowerA (hB : IsPreBrownianReal B P) {M : ℝ} (hM : 2 ≤ M)
    {θ : ℝ≥0} (hθ : (θ : ℝ) = M ^ 2) {k : ℕ}
    (hk : 2 ≤ Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))) :
    ENNReal.ofReal ((1 - (M - 1) / (M + 1)) * rexp (-(3 / 2)) /
        (2 * √(π * ((M - 1) / (M + 1)))) / Real.log θ / ((k : ℝ) + 1)) ≤
      P ((fun ω ↦ B (θ ^ (k + 1)) ω - B (θ ^ k) ω) ⁻¹' Set.Ici ((1 - 1 / M) *
        √(2 * ((θ ^ (k + 1) : ℝ≥0) : ℝ) * Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))))) := by
  have hM0 : 0 < M := by linarith
  have hM0' : M ≠ 0 := hM0.ne'
  have hM1 : M + 1 ≠ 0 := (by linarith : (0 : ℝ) < M + 1).ne'
  have hθ1 : 1 < θ := by
    rw [← NNReal.coe_lt_coe, hθ, NNReal.coe_one]
    nlinarith
  have hlogθ : 1 < Real.log θ := hθ ▸ one_lt_log_sq_of_two_le hM
  have hq0 : 0 < (M - 1) / (M + 1) := div_pos (by linarith) (by linarith)
  have hq1 : (M - 1) / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hq3 : 1 / 3 ≤ (M - 1) / (M + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  set q : ℝ := (M - 1) / (M + 1) with hq
  set T : ℝ := ((θ ^ (k + 1) : ℝ≥0) : ℝ) with hT_def
  set t : ℝ := ((θ ^ k : ℝ≥0) : ℝ) with ht_def
  set L : ℝ := Real.log (Real.log T) with hL_def
  have ht0 : 0 < t := NNReal.coe_pos.2 (pow_pos (zero_lt_one.trans hθ1) k)
  have hT : T = M ^ 2 * t := by rw [hT_def, ht_def, pow_succ', NNReal.coe_mul, hθ]
  have hTpos : 0 < T := by rw [hT]; positivity
  have hvpos : 0 < T - t := by
    rw [hT]
    nlinarith
  have hlogT : Real.log T = ((k : ℝ) + 1) * Real.log θ := by
    rw [hT_def, NNReal.coe_pow, Real.log_pow]
    push_cast
    ring
  have hlogT0 : 0 < Real.log T := by
    rw [hlogT]
    exact mul_pos (by positivity) (by linarith)
  have hL0 : 0 < L := by linarith
  -- the variance of the increment
  have hv : ((nndist (θ ^ (k + 1)).1 (θ ^ k).1 : ℝ≥0) : ℝ) = T - t := by
    have h : (θ ^ (k + 1)).1 - (θ ^ k).1 = T - t := rfl
    rw [coe_nndist, Real.dist_eq, h, abs_of_pos hvpos]
  have hv0 : nndist (θ ^ (k + 1)).1 (θ ^ k).1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv]
    exact hvpos.ne'
  -- the level and its ratio to the variance
  have hM1' : 0 < 1 - 1 / M := by
    rw [sub_pos, div_lt_one hM0]
    linarith
  have ha : 0 < (1 - 1 / M) * √(2 * T * L) :=
    mul_pos hM1' (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hTpos) hL0))
  have hw : ((1 - 1 / M) * √(2 * T * L)) ^ 2 / (2 * (T - t)) = q * L := by
    rw [div_eq_iff (mul_pos two_pos hvpos).ne', mul_pow,
      Real.sq_sqrt (mul_pos (mul_pos two_pos hTpos) hL0).le, hT, hq]
    field_simp
    ring
  have hav : ((nndist (θ ^ (k + 1)).1 (θ ^ k).1 : ℝ≥0) : ℝ) ≤
      ((1 - 1 / M) * √(2 * T * L)) ^ 2 := by
    rw [hv, (div_eq_iff (mul_pos two_pos hvpos).ne').1 hw]
    have h1 : 1 / 3 * 2 ≤ q * L := mul_le_mul hq3 hk (by norm_num) hq0.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hvpos.le]
  have h2 := measure_ge_ge_exp_div (hB.hasLaw_sub (θ ^ (k + 1)) (θ ^ k)) hv0 ha hav
  rw [hv, hw] at h2
  have h3 := mul_exp_neg_le_exp_div hq0 hq1 (by linarith : (1 : ℝ) ≤ L)
  have hexpL : rexp (-L) = (((k : ℝ) + 1) * Real.log θ)⁻¹ := by
    rw [Real.exp_neg, hL_def, Real.exp_log hlogT0, hlogT]
  calc ENNReal.ofReal ((1 - q) * rexp (-(3 / 2)) / (2 * √(π * q)) / Real.log θ / ((k : ℝ) + 1))
      = ENNReal.ofReal ((1 - q) * rexp (-(3 / 2)) / (2 * √(π * q)) * rexp (-L)) := by
        rw [hexpL, mul_inv]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (rexp (-(3 / 2 + q * L)) / (2 * √(π * (q * L)))) :=
        ENNReal.ofReal_le_ofReal h3
    _ ≤ _ := h2

/-- **Step 1**: for `M ≥ 2` and `θ = M²`, almost surely
`B(θ^{k+1}) - B(θ^k) ≥ (1 - 1/M) √(2 θ^{k+1} log log θ^{k+1})` for infinitely many `k`. -/
private lemma ae_frequently_le_sub (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {M : ℝ} (hM : 2 ≤ M) {θ : ℝ≥0} (hθ : (θ : ℝ) = M ^ 2) :
    ∀ᵐ ω ∂P, ∃ᶠ k in atTop, (1 - 1 / M) * √(2 * ((θ ^ (k + 1) : ℝ≥0) : ℝ) *
      Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))) ≤ B (θ ^ (k + 1)) ω - B (θ ^ k) ω := by
  have hθ1 : 1 < θ := by
    rw [← NNReal.coe_lt_coe, hθ, NNReal.coe_one]
    nlinarith
  have hlogθ : 1 < Real.log θ := hθ ▸ one_lt_log_sq_of_two_le hM
  -- the events are independent and measurable
  have hind := iIndepSet_preimage_sub hB hBm (τ := fun k ↦ θ ^ k) (pow_right_mono₀ hθ1.le)
    (fun k ↦ (1 - 1 / M) * √(2 * ((θ ^ (k + 1) : ℝ≥0) : ℝ) *
      Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))))
  have hsm : ∀ k : ℕ, MeasurableSet ((fun ω ↦ B (θ ^ (k + 1)) ω - B (θ ^ k) ω) ⁻¹'
      Set.Ici ((1 - 1 / M) * √(2 * ((θ ^ (k + 1) : ℝ≥0) : ℝ) *
        Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))))) :=
    fun k ↦ ((hBm _).fun_sub (hBm _)) measurableSet_Ici
  -- their probabilities are eventually at least `c / (k + 1)`
  have hev : ∀ᶠ k : ℕ in atTop, 2 ≤ Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (rexp 2)] with k hk
    have hlog : Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ) = ((k : ℝ) + 1) * Real.log θ := by
      rw [NNReal.coe_pow, Real.log_pow]
      push_cast
      ring
    rw [hlog, Real.le_log_iff_exp_le (mul_pos (by positivity) (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left hlogθ.le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hK : 0 < (1 - (M - 1) / (M + 1)) * rexp (-(3 / 2)) / (2 * √(π * ((M - 1) / (M + 1)))) := by
    have hq0 : 0 < (M - 1) / (M + 1) := div_pos (by linarith) (by linarith)
    have hq1 : (M - 1) / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    exact div_pos (mul_pos (by linarith) (Real.exp_pos _))
      (mul_pos two_pos (Real.sqrt_pos.2 (by positivity)))
  have hsum := tsum_eq_top_of_eventually_ofReal_le (div_pos hK (by linarith))
    (hev.mono fun k hk ↦ ofReal_div_le_measure_lowerA hB hM hθ hk)
  exact ae_frequently_mem_of_iIndepSet hsm hind hsum

/-- **Chernoff's bound at one time**: if `log t ≥ 1`, then
`P[-B_t ≥ 2 √(2 t log log t)] ≤ (log t)^{-4}`. -/
private lemma measureReal_two_mul_le_neg_le (hB : IsPreBrownianReal B P) {t : ℝ≥0}
    (ht : 1 ≤ Real.log t) :
    P.real {ω | 2 * √(2 * (t : ℝ) * Real.log (Real.log t)) ≤ -B t ω} ≤ (Real.log t ^ 4)⁻¹ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hlog0 : 0 ≤ Real.log (Real.log t) := Real.log_nonneg ht
  have ht0 : (0 : ℝ) < t := by
    by_contra h
    have : (t : ℝ) = 0 := le_antisymm (not_lt.1 h) t.coe_nonneg
    rw [this, Real.log_zero] at ht
    linarith
  have htne : t ≠ 0 := fun h ↦ by simp [h] at ht0
  have hl := hB.neg.hasLaw_eval t
  have hmain := measureReal_ge_le_of_hasLaw_gaussianReal hl htne
    (a := 2 * √(2 * (t : ℝ) * Real.log (Real.log t))) (by positivity)
  have hsq : (2 * √(2 * (t : ℝ) * Real.log (Real.log t))) ^ 2 =
      8 * t * Real.log (Real.log t) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  simp only [Pi.neg_apply] at hmain
  refine hmain.trans ?_
  rw [hsq]
  have hexp : -(8 * (t : ℝ) * Real.log (Real.log t) / (2 * t)) =
      -(4 * Real.log (Real.log t)) := by
    field_simp
    ring
  rw [hexp, show 4 * Real.log (Real.log t) = ((4 : ℕ) : ℝ) * Real.log (Real.log t) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- **Step 2**: along times with `log τ_k ≥ k`, almost surely
`B(τ_k) > -2 √(2 τ_k log log τ_k)` for all large `k`. -/
private lemma ae_eventually_neg_two_mul_lt (hB : IsPreBrownianReal B P) {τ : ℕ → ℝ≥0}
    (hτ : ∀ k : ℕ, (k : ℝ) ≤ Real.log (τ k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, -(2 * √(2 * (τ k : ℝ) * Real.log (Real.log (τ k)))) < B (τ k) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set s : ℕ → Set Ω := fun k ↦
    {ω | 2 * √(2 * (τ k : ℝ) * Real.log (Real.log (τ k))) ≤ -B (τ k) ω} with hs
  set c : ℕ → ℝ := fun k ↦ ((k : ℝ) ^ 4)⁻¹ + if k = 0 then 1 else 0 with hc
  have hcs : Summable c :=
    (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 4)).add
      (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by
    simp only [hc]
    split_ifs <;> positivity
  have hsum : (∑' k, P (s k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ENNReal.tsum_le_tsum fun k ↦ ?_).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg hc0 hcs).symm)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [hc, ite_true]
      simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hlk : 1 ≤ Real.log (τ k) := hk1.trans (hτ k)
      refine (measureReal_two_mul_le_neg_le hB hlk).trans ?_
      simp only [hc, Nat.pos_iff_ne_zero.1 hk, ite_false, add_zero]
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) (hτ k) 4
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with k hk
  have h : ¬ 2 * √(2 * (τ k : ℝ) * Real.log (Real.log (τ k))) ≤ -B (τ k) ω := hk
  rw [not_le] at h
  linarith

/-- The scale grows at least like `M` from `s` to `M² s`:
`M √(2 s log log s) ≤ √(2 M² s log log (M² s))` for `M ≥ 1` and `s > 1`. -/
private lemma mul_sqrt_le_sqrt_sq_mul {M s : ℝ} (hM : 1 ≤ M) (hs : 1 < s) :
    M * √(2 * s * Real.log (Real.log s)) ≤
      √(2 * (M ^ 2 * s) * Real.log (Real.log (M ^ 2 * s))) := by
  have hs0 : 0 < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos hs
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hle : Real.log s ≤ Real.log (M ^ 2 * s) :=
    Real.log_le_log hs0 (by nlinarith)
  have hmono : Real.log (Real.log s) ≤ Real.log (Real.log (M ^ 2 * s)) :=
    Real.log_le_log hls hle
  rcases le_or_gt 0 (Real.log (Real.log s)) with h0 | h0
  · have : M * √(2 * s * Real.log (Real.log s)) =
        √(2 * (M ^ 2 * s) * Real.log (Real.log s)) := by
      rw [show 2 * (M ^ 2 * s) * Real.log (Real.log s) =
        M ^ 2 * (2 * s * Real.log (Real.log s)) by ring, Real.sqrt_mul (sq_nonneg M),
        Real.sqrt_sq (by linarith)]
    rw [this]
    exact Real.sqrt_le_sqrt (by gcongr)
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    simp only [mul_zero]
    exact Real.sqrt_nonneg _

/-- **Step 3**, the arithmetic: from `b' - b ≥ (1 - 1/M) r'`, `b > -2 r` and `M r ≤ r'`, with
`r' > 0`, follows `b' / r' ≥ 1 - 3/M`. -/
private lemma one_sub_three_div_le_div {M b b' r r' : ℝ} (hM : 0 < M) (hr' : 0 < r')
    (h1 : (1 - 1 / M) * r' ≤ b' - b) (h2 : -(2 * r) < b) (h3 : M * r ≤ r') :
    1 - 3 / M ≤ b' / r' := by
  rw [le_div_iff₀ hr']
  have hr : r ≤ r' / M := by rw [le_div_iff₀ hM]; linarith
  have e : (1 - 3 / M) * r' = (1 - 1 / M) * r' - 2 * (r' / M) := by ring
  nlinarith

/-- **The lower half at one scale**: for `M ≥ 2` and `θ = M²`, almost surely
`B_t ≥ (1 - 3/M) √(2 t log log t)` for arbitrarily large `t`, along the times `θ^k`. -/
private lemma ae_frequently_one_sub_three_div_le (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {M : ℝ} (hM : 2 ≤ M) {θ : ℝ≥0} (hθ : (θ : ℝ) = M ^ 2) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, 1 - 3 / M ≤ B t ω / √(2 * t * Real.log (Real.log t)) := by
  have hM0 : 0 < M := by linarith
  have hθ1 : 1 < θ := by
    rw [← NNReal.coe_lt_coe, hθ, NNReal.coe_one]
    nlinarith
  have hlogθ : 1 < Real.log θ := hθ ▸ one_lt_log_sq_of_two_le hM
  have hkτ : ∀ k : ℕ, (k : ℝ) ≤ Real.log ((θ ^ k : ℝ≥0) : ℝ) := fun k ↦ by
    rw [NNReal.coe_pow, Real.log_pow]
    nlinarith [k.cast_nonneg (α := ℝ)]
  have hτtend : Tendsto (fun k : ℕ ↦ θ ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ1).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ae_frequently_le_sub hB hBm hM hθ,
    ae_eventually_neg_two_mul_lt hB (τ := fun k ↦ θ ^ k) hkτ] with ω h1 h2
  refine hτtend.frequently
    (p := fun t : ℝ≥0 ↦ 1 - 3 / M ≤ B t ω / √(2 * t * Real.log (Real.log t))) ?_
  refine (h1.and_eventually ((eventually_ge_atTop 1).and h2)).mono fun k ⟨hk1, hk2, hk3⟩ ↦ ?_
  have hτk : 1 < ((θ ^ k : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pow]
    exact one_lt_pow₀ (by exact_mod_cast hθ1) (by omega)
  have hτsucc : ((θ ^ (k + 1) : ℝ≥0) : ℝ) = M ^ 2 * ((θ ^ k : ℝ≥0) : ℝ) := by
    rw [pow_succ', NNReal.coe_mul, hθ]
  have hscale := mul_sqrt_le_sqrt_sq_mul (by linarith : (1 : ℝ) ≤ M) hτk
  rw [← hτsucc] at hscale
  have hpos : 0 < √(2 * ((θ ^ (k + 1) : ℝ≥0) : ℝ) *
      Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ))) := by
    have h3 : 1 < Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hk2) (hkτ (k + 1))
    have h4 : 0 < Real.log (Real.log ((θ ^ (k + 1) : ℝ≥0) : ℝ)) := Real.log_pos h3
    have h5 : (0 : ℝ) < ((θ ^ (k + 1) : ℝ≥0) : ℝ) := by rw [hτsucc]; positivity
    positivity
  exact one_sub_three_div_le_div hM0 hpos hk1 hk3 hscale

end Lower

/-- **The lower half of the law of the iterated logarithm** (Øksendal, Theorem 5.1.2): for a
pre-Brownian motion `B` with measurable values, almost surely, for every `ε > 0`,
`B_t ≥ (1 - ε) √(2 t log log t)` for arbitrarily large `t`. -/
theorem ae_frequently_le_div_sqrt_two_mul_log_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ≥0 in atTop,
      1 - ε ≤ B t ω / √(2 * t * Real.log (Real.log t)) := by
  have h : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ᶠ t : ℝ≥0 in atTop,
      1 - 3 / ((n : ℝ) + 2) ≤ B t ω / √(2 * t * Real.log (Real.log t)) :=
    ae_all_iff.2 fun n ↦ ae_frequently_one_sub_three_div_le hB hBm (M := (n : ℝ) + 2)
      (θ := ((n : ℝ≥0) + 2) ^ 2) (by linarith [n.cast_nonneg (α := ℝ)]) (by push_cast; ring)
  filter_upwards [h] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  refine (hω n).mono fun t ht ↦ le_trans ?_ ht
  have h3 : 3 / ((n : ℝ) + 2) ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end AnalysisBase.Stochastic
