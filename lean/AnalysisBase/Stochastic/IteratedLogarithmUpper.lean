/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ExponentialMartingale

/-!
# The upper half of the law of the iterated logarithm

For a real Brownian motion `B` for a filtration, with continuous paths almost surely, almost
surely `B_t ≤ (1 + ε) √(2 t log log t)` for every `ε > 0` and all large `t`. This is the upper
half of the law of the iterated logarithm, `limsup_{t → ∞} B_t / √(2 t log log t) ≤ 1` almost
surely (Øksendal, *Stochastic Differential Equations*, Theorem 5.1.2, p. 68).

The proof is the classical one. Fix `θ > 1` and put `t_k = θ^k`. Doob's inequality for the
exponential martingale, `IsFilteredPreBrownianReal.measure_exists_ge_le`, bounds the probability
that `B_s ≥ c_k s / 2 + β_k` for some `s ≤ t_k` by `e^{-c_k β_k}`. Take `h_k = √(2 t_k M_k)` with
`M_k = max (log log t_k) 1`, `c_k = θ h_k / t_k` and `β_k = h_k / 2`: then `c_k β_k = θ M_k`, and
the bound `e^{-θ M_k} ≤ (k log θ)^{-θ}` is summable in `k`. By the first Borel–Cantelli lemma,
almost surely `B_s < θ h_k` for every `s ≤ t_k` and all large `k`. For `t_{k-1} ≤ t ≤ t_k` and `t`
large, `h_k ≤ θ √(2 t log log t)`, so `B_t ≤ θ² √(2 t log log t)`, and `θ` close to `1` gives the
claim.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.ae_eventually_div_sqrt_two_mul_log_log_le_sq`:
  for `θ > 1`, almost surely `B_t / √(2 t log log t) ≤ θ²` for all large `t`.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.ae_eventually_div_sqrt_two_mul_log_log_le`:
  almost surely, for every `ε > 0`, `B_t / √(2 t log log t) ≤ 1 + ε` for all large `t`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- For `θ > 1` and all large `x`: `log log x > 0`, and every `T` with `x ≤ T ≤ θ x` has
`2 T max (log log T) 1 ≤ θ² · 2 x log log x`. -/
private lemma eventually_two_mul_max_log_log_le {θ : ℝ} (hθ : 1 < θ) :
    ∀ᶠ x : ℝ in atTop, 0 < Real.log (Real.log x) ∧ ∀ T : ℝ, x ≤ T → T ≤ θ * x →
      2 * T * max (Real.log (Real.log T)) 1 ≤ θ ^ 2 * (2 * x * Real.log (Real.log x)) := by
  have hL : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (Real.log 2 / (θ - 1)),
    eventually_ge_atTop θ] with x hx1 hx2 hxθ
  have hθ0 : 0 < θ := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLx : 0 < Real.log (Real.log x) := by linarith
  refine ⟨hLx, fun T hxT hTx ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  -- `log T ≤ log (θ x) = log θ + log x ≤ 2 log x`
  have h1 : Real.log T ≤ 2 * Real.log x := by
    have h := Real.log_le_log hT0 hTx
    rw [Real.log_mul hθ0.ne' hx0.ne'] at h
    linarith [Real.log_le_log hθ0 hxθ]
  -- `log log T ≤ log 2 + log log x ≤ θ log log x`
  have h2 : Real.log (Real.log T) ≤ θ * Real.log (Real.log x) := by
    have h := Real.log_le_log hlogT h1
    rw [Real.log_mul two_ne_zero hlogx.ne'] at h
    rw [div_le_iff₀ (by linarith)] at hx2
    linarith
  have h3 : max (Real.log (Real.log T)) 1 ≤ θ * Real.log (Real.log x) :=
    max_le h2 (by nlinarith)
  calc 2 * T * max (Real.log (Real.log T)) 1
      ≤ 2 * (θ * x) * (θ * Real.log (Real.log x)) :=
        mul_le_mul (by linarith) h3 (zero_le_one.trans (le_max_right _ _)) (by positivity)
    _ = θ ^ 2 * (2 * x * Real.log (Real.log x)) := by ring

/-- For `θ > 1`, the series `∑ₖ exp (-θ max (log log θ^k) 1)` converges: for `k ≥ 1` its terms
are at most `(k log θ)^{-θ}`. -/
private lemma summable_exp_neg_mul_max_log_log {θ : ℝ} (hθ : 1 < θ) :
    Summable fun k : ℕ ↦ Real.exp (-(θ * max (Real.log (Real.log (θ ^ k))) 1)) := by
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow.2 (by linarith : -θ < -1)).mul_right (Real.log θ ^ (-θ))) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.mul_rpow hk0.le hlogθ.le,
    Real.rpow_def_of_pos (mul_pos hk0 hlogθ), ← Real.log_pow, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (le_max_left (Real.log (Real.log (θ ^ k))) 1)
    (by linarith : (0 : ℝ) ≤ θ)
  linarith

/-- **Upper bound in the law of the iterated logarithm, for a fixed ratio**: for a real Brownian
motion `B` for a filtration, with continuous paths almost surely, and `θ > 1`, almost surely
`B_t / √(2 t log log t) ≤ θ²` for all large `t`. -/
theorem IsFilteredPreBrownianReal.ae_eventually_div_sqrt_two_mul_log_log_le_sq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {θ : ℝ≥0} (hθ : 1 < θ) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop,
      B t ω / √(2 * t * Real.log (Real.log t)) ≤ (θ : ℝ) ^ 2 := by
  have hθ1 : (1 : ℝ) < θ := by exact_mod_cast hθ
  have hθ0 : (0 : ℝ) < θ := by linarith
  -- the scale `H k = √(2 θ^k M k)` at time `θ^k`, with `M k = max (log log θ^k) 1 ≥ 1`
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, ∀ k, M k = max (Real.log (Real.log ((θ : ℝ) ^ k))) 1 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ k, H k = √(2 * (θ : ℝ) ^ k * M k) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = θ * H k / (θ : ℝ) ^ k := ⟨_, fun _ ↦ rfl⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ (hM k).symm ▸ le_max_right _ _
  have hHpos : ∀ k, 0 < H k := fun k ↦ by
    have := hM1 k
    rw [hH]
    positivity
  have hcpos : ∀ k, 0 < c k := fun k ↦ by
    have := hHpos k
    rw [hc]
    positivity
  -- `c_k β_k = θ M_k` for `β_k = H_k / 2`
  have hcβ : ∀ k, c k * (H k / 2) = θ * M k := fun k ↦ by
    have hsq : H k * H k = 2 * (θ : ℝ) ^ k * M k := by
      have := hM1 k
      rw [hH]
      exact Real.mul_self_sqrt (by positivity)
    have hθk : (θ : ℝ) ^ k ≠ 0 := by positivity
    calc c k * (H k / 2) = θ * (H k * H k) / (2 * (θ : ℝ) ^ k) := by rw [hc]; ring
      _ = θ * M k := by rw [hsq]; field_simp
  -- Borel–Cantelli for the events `{∃ s ≤ θ^k, B_s ≥ c_k s / 2 + β_k}`
  have hsum : (∑' k, P {ω | ∃ s ≤ θ ^ k, c k * (s : ℝ) / 2 + H k / 2 ≤ B s ω}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ENNReal.tsum_le_tsum fun k ↦ ?_).trans_eq (ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ (Real.exp_pos _).le) (summable_exp_neg_mul_max_log_log hθ1)).symm)
    have h := hB.measure_exists_ge_le hBc (hcpos k) (H k / 2) (θ ^ k)
    rwa [hcβ k, hM k] at h
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_two_mul_max_log_log_le hθ1)
  filter_upwards [eventually_ge_atTop (max (θ ^ K) a.toNNReal)] with t ht
  have htK : θ ^ K ≤ t := le_of_max_le_left ht
  have h1t : 1 ≤ t := (one_le_pow₀ hθ.le).trans htK
  -- `θ^n ≤ t < θ^(n+1)` with `n + 1 ≥ K`, so `B_t < c_{n+1} t / 2 + β_{n+1}`
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1t hθ
  have hKn : K ≤ n + 1 := by
    by_contra hcon
    exact (hn2.trans_le ((pow_le_pow_right₀ hθ.le (not_le.1 hcon).le).trans htK)).false
  have hBt : B t ω < c (n + 1) * t / 2 + H (n + 1) / 2 :=
    not_le.1 fun h ↦ hK (n + 1) hKn ⟨t, hn2.le, h⟩
  -- compare the scale at `θ^(n+1)` with `√(2 t log log t)`
  obtain ⟨hLt, henv⟩ := ha t (Real.toNNReal_le_iff_le_coe.1 (le_of_max_le_right ht))
  have hTt : (t : ℝ) ≤ (θ : ℝ) ^ (n + 1) := by exact_mod_cast hn2.le
  have hTθt : (θ : ℝ) ^ (n + 1) ≤ θ * t := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn1) hθ0.le
  have ht0 : (0 : ℝ) < t := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast h1t
    linarith
  have hHle : H (n + 1) ≤ θ * √(2 * t * Real.log (Real.log t)) := by
    rw [hH, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), hM]
    exact henv _ hTt hTθt
  have hcT : c (n + 1) * t ≤ θ * H (n + 1) := by
    calc c (n + 1) * t ≤ c (n + 1) * (θ : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hTt (hcpos _).le
      _ = θ * H (n + 1) := by rw [hc, div_mul_cancel₀ _ (by positivity)]
  have hH1 : H (n + 1) ≤ θ * H (n + 1) := le_mul_of_one_le_left (hHpos _).le hθ1.le
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
  calc B t ω ≤ θ * H (n + 1) := by linarith
    _ ≤ θ * (θ * √(2 * t * Real.log (Real.log t))) :=
        mul_le_mul_of_nonneg_left hHle hθ0.le
    _ = (θ : ℝ) ^ 2 * √(2 * t * Real.log (Real.log t)) := by ring

/-- **The upper half of the law of the iterated logarithm** (Øksendal, Theorem 5.1.2): for a real
Brownian motion `B` for a filtration, with continuous paths almost surely, almost surely, for
every `ε > 0`, `B_t / √(2 t log log t) ≤ 1 + ε` for all large `t`. -/
theorem IsFilteredPreBrownianReal.ae_eventually_div_sqrt_two_mul_log_log_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
      B t ω / √(2 * t * Real.log (Real.log t)) ≤ 1 + ε := by
  -- the ratios `θ_m = 1 + 1 / (m + 1)`, for every `m` at once
  have h := ae_all_iff.2 fun m : ℕ ↦ hB.ae_eventually_div_sqrt_two_mul_log_log_le_sq hBc
    (θ := 1 + ((m : ℝ≥0) + 1)⁻¹) (lt_add_of_pos_right 1 (by positivity))
  filter_upwards [h] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  refine (hω m).mono fun t ht ↦ ht.trans ?_
  have hx0 : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  have hx1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hx3 : 3 * ((m : ℝ) + 1)⁻¹ < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hx1 hx0.le]

end AnalysisBase.Stochastic
