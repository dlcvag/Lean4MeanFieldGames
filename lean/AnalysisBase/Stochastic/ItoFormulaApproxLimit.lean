/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaIncrements
import AnalysisBase.Stochastic.ItoFormulaCalculus
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.TendstoInMeasureProd

/-! # The Itô formula passes to limits of approximating processes

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2. The formula is first proved
for approximating processes `Y_k`, and then passed to the limit. This file proves the limit step:
if `Y_k → X` in probability at each time `s ≤ t`, the drifts `U_k → u` in `L¹(ds)` and the
integrands `V_k → v` in `L²(ds)` on `[0, t]`, both in probability, and each `Y_k` satisfies the Itô
formula at time `t` from the initial value `g(0, X_0)`, then so does `X`.

## Main results

* `AnalysisBase.Stochastic.exists_subseq_ae_tendsto_zero_of_tendsto_measure`: if
  `P {ε ≤ Z_k} → 0` for every `ε > 0`, then `Z_{n_i} → 0` almost surely along a subsequence.
* `AnalysisBase.Stochastic.tendsto_lintegral_enorm_sq_sub_sq`: if `∫ (V_i - v)² → 0` and
  `∫ v² < ∞`, then `∫ |V_i² - v²| → 0`.
* `AnalysisBase.Stochastic.tendsto_integral_drift_of_tendsto`: the convergence of the
  `ds`-integrals `∫ (a_i + b_i U_i + ½ c_i V_i²)` for bounded coefficients converging almost
  everywhere.
* `AnalysisBase.Stochastic.tendsto_lintegral_sq_mul_sub`: `∫ (b_i V_i - b v)² → 0` for bounded
  coefficients converging almost everywhere.
* `AnalysisBase.Stochastic.ae_eq_ito_formula_of_approx`: the limit step of the Itô formula.

## Method

Mathlib has no arithmetic for limits in probability, so the proof passes to one subsequence along
which all the limits hold almost surely, and argues path by path. On a path, the `ds`-integrals
converge in `L¹`, by dominated convergence for the bounded factors `∂ₜg`, `∂ₓg`, `∂ₓₓg` and the
Cauchy–Schwarz inequality for `V_i² - v²`. The `dB`-integrands converge in `L²` path by path, so
the `dB`-integrals converge in probability, by the continuity of the integral on `W(0, t)`, and
almost surely along a further subsequence. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Almost sure convergence along a subsequence**: if `P {ε ≤ Z_k} → 0` for every `ε > 0`, for
functions `Z_k` with values in `[0, ∞]`, then along a subsequence `Z_{n_i} → 0` almost surely. -/
theorem exists_subseq_ae_tendsto_zero_of_tendsto_measure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℕ → Ω → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤ Z k ω}) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun i ↦ Z (ns i) ω) atTop (𝓝 0) := by
  have hm : TendstoInMeasure P (fun k ω ↦ (min (Z k ω) 1).toReal) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun k ↦ measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at hω
    calc ENNReal.ofReal ε ≤ ENNReal.ofReal (min (Z k ω) 1).toReal := ENNReal.ofReal_le_ofReal hω
      _ = min (Z k ω) 1 := ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
          (min_le_right _ _))
      _ ≤ Z k ω := min_le_left _ _
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω
  have h1 : Tendsto (fun i ↦ min (Z (ns i) ω) 1) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hω
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun i ↦ ?_
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  refine h1.congr' ?_
  filter_upwards [h1.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact min_eq_left ((min_lt_iff.1 hi).resolve_right (lt_irrefl 1)).le

/-- `‖w‖ₑ ^ 2 = ofReal (w ^ 2)`, with a real exponent. -/
private lemma enorm_rpow_two (w : ℝ) : ‖w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (w ^ 2) := by
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg w), sq_abs]

/-- The pointwise bound `|a² - b²| ≤ (a - b)² + 2 |a - b| |b|`, in `[0, ∞]`. -/
private lemma enorm_sq_sub_sq_le (a b : ℝ) :
    ‖a ^ 2 - b ^ 2‖ₑ ≤ ENNReal.ofReal ((a - b) ^ 2) + 2 * (‖a - b‖ₑ * ‖b‖ₑ) := by
  have h : |a ^ 2 - b ^ 2| ≤ (a - b) ^ 2 + 2 * (|a - b| * |b|) := by
    have : a ^ 2 - b ^ 2 = (a - b) ^ 2 + 2 * ((a - b) * b) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_two]
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- **`L²` convergence gives `L¹` convergence of the squares**: if `∫ (V_i - v)² → 0` and
`∫ v² < ∞`, then `∫ |V_i² - v²| → 0`, by the Cauchy–Schwarz inequality. -/
theorem tendsto_lintegral_enorm_sq_sub_sq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {V : ℕ → α → ℝ} {v : α → ℝ} (hVm : ∀ i, Measurable (V i)) (hvm : Measurable v)
    (hV : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ) atTop (𝓝 0))
    (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞) :
    Tendsto (fun i ↦ ∫⁻ s, ‖V i s ^ 2 - v s ^ 2‖ₑ ∂μ) atTop (𝓝 0) := by
  set A := fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ with hA
  set C := ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ with hC
  have hbound : ∀ i, ∫⁻ s, ‖V i s ^ 2 - v s ^ 2‖ₑ ∂μ ≤
      A i + 2 * (A i ^ (1 / (2 : ℝ)) * C ^ (1 / (2 : ℝ))) := by
    intro i
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun s ↦ ‖V i s - v s‖ₑ) (g := fun s ↦ ‖v s‖ₑ)
      ((hVm i).sub hvm).enorm.aemeasurable hvm.enorm.aemeasurable
    simp only [Pi.mul_apply, enorm_rpow_two] at hcs
    calc ∫⁻ s, ‖V i s ^ 2 - v s ^ 2‖ₑ ∂μ
        ≤ ∫⁻ s, (ENNReal.ofReal ((V i s - v s) ^ 2) + 2 * (‖V i s - v s‖ₑ * ‖v s‖ₑ)) ∂μ :=
          lintegral_mono fun s ↦ enorm_sq_sub_sq_le _ _
      _ = A i + 2 * ∫⁻ s, ‖V i s - v s‖ₑ * ‖v s‖ₑ ∂μ := by
          rw [lintegral_add_left (f := fun s ↦ ENNReal.ofReal ((V i s - v s) ^ 2))
            (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      _ ≤ A i + 2 * (A i ^ (1 / (2 : ℝ)) * C ^ (1 / (2 : ℝ))) := by gcongr
  have hlim : Tendsto (fun i ↦ A i + 2 * (A i ^ (1 / (2 : ℝ)) * C ^ (1 / (2 : ℝ)))) atTop
      (𝓝 (0 + 2 * (0 * C ^ (1 / (2 : ℝ))))) := by
    have hsq : Tendsto (fun i ↦ A i ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hV
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    refine hV.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hsq ?_)
      (Or.inr ENNReal.ofNat_ne_top))
    exact Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hv.ne)
  rw [zero_mul, mul_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    hbound

/-- The pointwise bound behind the convergence of the `ds`-integrals:
`|(a + b U + ½ c V²) - (a' + b' u + ½ c' v²)|` is at most
`|a - a'| + |b - b'| |u| + |c - c'| v² + D |U - u| + D |V² - v²|` when `|b|, |c| ≤ D`. -/
private lemma abs_drift_sub_le {a b c U V a' b' c' u v D : ℝ} (hb : |b| ≤ D) (hc : |c| ≤ D) :
    |a + b * U + c * V ^ 2 / 2 - (a' + b' * u + c' * v ^ 2 / 2)| ≤
      |a - a'| + |b - b'| * |u| + |c - c'| * v ^ 2 + D * |U - u| + D * |V ^ 2 - v ^ 2| := by
  have hD : 0 ≤ D := (abs_nonneg b).trans hb
  have h1 : a + b * U + c * V ^ 2 / 2 - (a' + b' * u + c' * v ^ 2 / 2) =
      (a - a') + (b * (U - u) + (b - b') * u) +
        (c * (V ^ 2 - v ^ 2) + (c - c') * v ^ 2) / 2 := by ring
  rw [h1]
  have e1 : |b * (U - u) + (b - b') * u| ≤ D * |U - u| + |b - b'| * |u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right hb (abs_nonneg (U - u))
    linarith
  have e2 : |(c * (V ^ 2 - v ^ 2) + (c - c') * v ^ 2) / 2| ≤
      D * |V ^ 2 - v ^ 2| + |c - c'| * v ^ 2 := by
    rw [abs_div, abs_two]
    have h3 := abs_add_le (c * (V ^ 2 - v ^ 2)) ((c - c') * v ^ 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)] at h3
    have h4 := mul_le_mul_of_nonneg_right hc (abs_nonneg (V ^ 2 - v ^ 2))
    have h5 : 0 ≤ |c - c'| * v ^ 2 := by positivity
    have h6 : 0 ≤ D * |V ^ 2 - v ^ 2| := mul_nonneg hD (abs_nonneg _)
    linarith
  have h7 := abs_add_le ((a - a') + (b * (U - u) + (b - b') * u))
    ((c * (V ^ 2 - v ^ 2) + (c - c') * v ^ 2) / 2)
  have h8 := abs_add_le (a - a') (b * (U - u) + (b - b') * u)
  linarith

/-- **Convergence of the `ds`-integrals**: on a finite measure space, let `a_i, b_i, c_i` be
bounded by `D` and converge almost everywhere to `a, b, c`, let `∫ |U_i - u| → 0` and
`∫ (V_i - v)² → 0`, with `∫ |u| < ∞` and `∫ v² < ∞`, and let `a + b u + ½ c v²` be integrable.
Then `∫ (a_i + b_i U_i + ½ c_i V_i²) → ∫ (a + b u + ½ c v²)`. -/
theorem tendsto_integral_drift_of_tendsto {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {a b c U V : ℕ → α → ℝ} {a' b' c' u v : α → ℝ} {D : ℝ}
    (ham : ∀ i, Measurable (a i)) (hbm : ∀ i, Measurable (b i)) (hcm : ∀ i, Measurable (c i))
    (hUm : ∀ i, Measurable (U i)) (hVm : ∀ i, Measurable (V i)) (ham' : Measurable a')
    (hbm' : Measurable b') (hcm' : Measurable c') (hum : Measurable u) (hvm : Measurable v)
    (hbd : ∀ᵐ s ∂μ, ∀ i, |a i s| ≤ D ∧ |b i s| ≤ D ∧ |c i s| ≤ D)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun i ↦ a i s) atTop (𝓝 (a' s)) ∧
      Tendsto (fun i ↦ b i s) atTop (𝓝 (b' s)) ∧ Tendsto (fun i ↦ c i s) atTop (𝓝 (c' s)))
    (hU : Tendsto (fun i ↦ ∫⁻ s, ‖U i s - u s‖ₑ ∂μ) atTop (𝓝 0))
    (hV : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ) atTop (𝓝 0))
    (hu : ∫⁻ s, ‖u s‖ₑ ∂μ < ∞) (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞)
    (hf : Integrable (fun s ↦ a' s + b' s * u s + c' s * v s ^ 2 / 2) μ) :
    Tendsto (fun i ↦ ∫ s, (a i s + b i s * U i s + c i s * V i s ^ 2 / 2) ∂μ) atTop
      (𝓝 (∫ s, (a' s + b' s * u s + c' s * v s ^ 2 / 2) ∂μ)) := by
  -- the limits obey the same bounds
  have hbd' : ∀ᵐ s ∂μ, |a' s| ≤ D ∧ |b' s| ≤ D ∧ |c' s| ≤ D := by
    filter_upwards [hbd, hlim] with s hs hl
    exact ⟨le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hl.1) fun i ↦ (hs i).1,
      le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hl.2.1) fun i ↦ (hs i).2.1,
      le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hl.2.2) fun i ↦ (hs i).2.2⟩
  -- the bracket of bounded factors tends to `0`, by dominated convergence
  have hbr : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal (|a i s - a' s| + |b i s - b' s| * |u s| +
      |c i s - c' s| * v s ^ 2) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0)
      (F := fun i s ↦ ENNReal.ofReal (|a i s - a' s| + |b i s - b' s| * |u s| +
        |c i s - c' s| * v s ^ 2))
      (fun s ↦ ENNReal.ofReal (2 * D) + ENNReal.ofReal (2 * D) * ‖u s‖ₑ +
        ENNReal.ofReal (2 * D) * ENNReal.ofReal (v s ^ 2))
      (fun i ↦ by
        have := ham i; have := hbm i; have := hcm i
        fun_prop) ?_ ?_ ?_
    · simpa using h
    · intro i
      filter_upwards [hbd, hbd'] with s hs hs'
      obtain ⟨ha1, hb1, hc1⟩ := hs i
      obtain ⟨ha2, hb2, hc2⟩ := hs'
      have hD : 0 ≤ 2 * D := by linarith [abs_nonneg (a i s)]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hD,
        ← ENNReal.ofReal_add hD (mul_nonneg hD (abs_nonneg _)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hD (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 := abs_sub (a i s) (a' s)
      have k2 := mul_le_mul_of_nonneg_right
        ((abs_sub (b i s) (b' s)).trans (by linarith : |b i s| + |b' s| ≤ 2 * D))
        (abs_nonneg (u s))
      have k3 := mul_le_mul_of_nonneg_right
        ((abs_sub (c i s) (c' s)).trans (by linarith : |c i s| + |c' s| ≤ 2 * D))
        (sq_nonneg (v s))
      linarith
    · rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const,
        lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne⟩
    · filter_upwards [hlim] with s hs
      have h1 : Tendsto (fun i ↦ |a i s - a' s| + |b i s - b' s| * |u s| +
          |c i s - c' s| * v s ^ 2) atTop (𝓝 (|a' s - a' s| + |b' s - b' s| * |u s| +
          |c' s - c' s| * v s ^ 2)) :=
        (((hs.1.sub_const _).abs).add (((hs.2.1.sub_const _).abs).mul_const _)).add
          (((hs.2.2.sub_const _).abs).mul_const _)
      simp only [sub_self, abs_zero, zero_mul, add_zero] at h1
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
  -- the integrands converge in `L¹`
  have hL1 : Tendsto (fun i ↦ ∫⁻ s, ‖a i s + b i s * U i s + c i s * V i s ^ 2 / 2 -
      (a' s + b' s * u s + c' s * v s ^ 2 / 2)‖ₑ ∂μ) atTop (𝓝 0) := by
    have hsum := (hbr.add (ENNReal.Tendsto.const_mul hU
      (Or.inr (ENNReal.ofReal_ne_top (r := D))))).add
      (ENNReal.Tendsto.const_mul (tendsto_lintegral_enorm_sq_sub_sq hVm hvm hV hv)
        (Or.inr (ENNReal.ofReal_ne_top (r := D))))
    simp only [mul_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ ?_
    calc _ ≤ ∫⁻ s, (ENNReal.ofReal (|a i s - a' s| + |b i s - b' s| * |u s| +
          |c i s - c' s| * v s ^ 2) + ENNReal.ofReal D * ‖U i s - u s‖ₑ +
          ENNReal.ofReal D * ‖V i s ^ 2 - v s ^ 2‖ₑ) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbd] with s hs
          obtain ⟨-, hb1, hc1⟩ := hs i
          have hD : 0 ≤ D := (abs_nonneg _).trans hb1
          simp only [Real.enorm_eq_ofReal_abs]
          rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hD,
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hD (abs_nonneg _)),
            ← ENNReal.ofReal_add (add_nonneg (by positivity) (mul_nonneg hD (abs_nonneg _)))
              (mul_nonneg hD (abs_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (abs_drift_sub_le hb1 hc1)
      _ = _ := by
          have := ham i; have := hbm i; have := hcm i; have := hUm i; have := hVm i
          rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  refine tendsto_integral_of_L1 _ hf.aestronglyMeasurable ?_ hL1
  filter_upwards [hL1.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with i hi
  have := ham i; have := hbm i; have := hcm i; have := hUm i; have := hVm i
  have hd : Integrable (fun s ↦ a i s + b i s * U i s + c i s * V i s ^ 2 / 2 -
      (a' s + b' s * u s + c' s * v s ^ 2 / 2)) μ :=
    ⟨(by fun_prop : Measurable _).aestronglyMeasurable, hi.trans ENNReal.one_lt_top⟩
  refine (hd.add hf).congr (Eventually.of_forall fun s ↦ ?_)
  simp

/-- `(b V - b' v)² ≤ 2 D² (V - v)² + 2 (b - b')² v²` when `|b| ≤ D`. -/
private lemma sq_mul_sub_le {b V b' v D : ℝ} (hb : |b| ≤ D) :
    (b * V - b' * v) ^ 2 ≤ 2 * D ^ 2 * (V - v) ^ 2 + 2 * ((b - b') ^ 2 * v ^ 2) := by
  have h1 : b ^ 2 ≤ D ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h2 : b * V - b' * v = b * (V - v) + (b - b') * v := by ring
  have h3 : (b * (V - v) + (b - b') * v) ^ 2 ≤
      2 * (b * (V - v)) ^ 2 + 2 * ((b - b') * v) ^ 2 := by
    nlinarith [sq_nonneg (b * (V - v) - (b - b') * v)]
  have h4 : (b * (V - v)) ^ 2 ≤ D ^ 2 * (V - v) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  rw [h2]
  rw [mul_pow (b - b') v] at h3
  linarith

/-- **Convergence of the `dB`-integrands in `L²`**: if `b_i` are bounded by `D` and converge
almost everywhere to `b`, `∫ (V_i - v)² → 0` and `∫ v² < ∞`, then `∫ (b_i V_i - b v)² → 0`. -/
theorem tendsto_lintegral_sq_mul_sub {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {b V : ℕ → α → ℝ} {b' v : α → ℝ} {D : ℝ} (hbm : ∀ i, Measurable (b i))
    (hVm : ∀ i, Measurable (V i)) (hbm' : Measurable b') (hvm : Measurable v)
    (hbd : ∀ᵐ s ∂μ, ∀ i, |b i s| ≤ D)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun i ↦ b i s) atTop (𝓝 (b' s)))
    (hV : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ) atTop (𝓝 0))
    (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞) :
    Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((b i s * V i s - b' s * v s) ^ 2) ∂μ) atTop
      (𝓝 0) := by
  have hbd' : ∀ᵐ s ∂μ, |b' s| ≤ D := by
    filter_upwards [hbd, hlim] with s hs hl
    exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hl) hs
  have h2 : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal (2 * ((b i s - b' s) ^ 2 * v s ^ 2)) ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0)
      (F := fun i s ↦ ENNReal.ofReal (2 * ((b i s - b' s) ^ 2 * v s ^ 2)))
      (fun s ↦ ENNReal.ofReal (2 * (2 * D) ^ 2) * ENNReal.ofReal (v s ^ 2))
      (fun i ↦ by have := hbm i; fun_prop) ?_ ?_ ?_
    · simpa using h
    · intro i
      filter_upwards [hbd, hbd'] with s hs hs'
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k := (abs_sub (b i s) (b' s)).trans (by linarith [hs i] : |b i s| + |b' s| ≤ 2 * D)
      have k2 : (b i s - b' s) ^ 2 ≤ (2 * D) ^ 2 := sq_le_sq' (abs_le.1 k).1 (abs_le.1 k).2
      have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (v s))
      nlinarith
    · rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne
    · filter_upwards [hlim] with s hs
      have h1 : Tendsto (fun i ↦ 2 * ((b i s - b' s) ^ 2 * v s ^ 2)) atTop
          (𝓝 (2 * ((b' s - b' s) ^ 2 * v s ^ 2))) :=
        (((hs.sub_const _).pow 2).mul_const _).const_mul _
      rw [sub_self, zero_pow two_ne_zero, zero_mul, mul_zero] at h1
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h1
      rw [ENNReal.ofReal_zero] at h3
      exact h3
  have hsum := (ENNReal.Tendsto.const_mul hV (Or.inr (ENNReal.ofReal_ne_top
    (r := 2 * D ^ 2)))).add h2
  simp only [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun i ↦ ?_
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (2 * D ^ 2) * ENNReal.ofReal ((V i s - v s) ^ 2) +
        ENNReal.ofReal (2 * ((b i s - b' s) ^ 2 * v s ^ 2))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd] with s hs
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_mul_sub_le (hs i))
    _ = _ := by
        have := hVm i
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]

/-- Almost every point for Lebesgue measure on `[a, b]` lies in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume_approx (a b : ℝ≥0) :
    ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- A function continuous on `[0, ∞) × ℝ`, at a fixed time `s ≥ 0`, along a convergent
sequence of space points. -/
private lemma tendsto_slice_of_continuousOn {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Set.Ici 0 ×ˢ Set.univ)) (s : ℝ≥0) {y : ℕ → ℝ} {x : ℝ}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i ↦ G ((s : ℝ), y i)) atTop (𝓝 (G ((s : ℝ), x))) :=
  ((hG.comp_continuous (by fun_prop : Continuous fun z : ℝ ↦ ((s : ℝ), z))
    fun _ ↦ ⟨NNReal.coe_nonneg s, trivial⟩).tendsto x).comp hy

/-- **The limit step of the Itô formula** (Øksendal, proof of Theorem 4.1.2): let `g` be `C²` on
`[0, ∞) × ℝ` and vanish for `|x| ≥ R`, and let `X` be an Itô process with drift `u`, integrand `v`
and continuous paths. Let `Y_k` satisfy the Itô formula at time `t` from the initial value
`g(0, X_0)`, with drifts `U_k` and integrands `V_k ∈ W(0, t)`, with `Y_k s → X s` in probability
for `s ≤ t`, `∫_0^t |U_k - u| ds → 0` and `∫_0^t (V_k - v)² ds → 0` in probability. Then `X`
satisfies the Itô formula at time `t`. -/
theorem ae_eq_ito_formula_of_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B X u v : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hX : IsItoProcess X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) {t : ℝ≥0}
    {Y U V : ℕ → ℝ≥0 → Ω → ℝ}
    (hYm : ∀ k, Measurable (Function.uncurry (Y k))) (hYa : ∀ k, Adapted ℱ (Y k))
    (hUm : ∀ k, Measurable (Function.uncurry (U k)))
    (hV : ∀ k, V k ∈ itoClassW ℱ P 0 t)
    (hY : ∀ s, s ≤ t → TendstoInMeasure P (fun k ↦ Y k s) atTop (X s))
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ‖U k s ω - u s ω‖ₑ ∂(timeVolume 0 t)}) atTop (𝓝 0))
    (hVv : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal ((V k s ω - v s ω) ^ 2) ∂(timeVolume 0 t)}) atTop (𝓝 0))
    (hform : ∀ k, (fun ω ↦ g t (Y k t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (Y k s ω)) (Set.Ici 0) s +
        deriv (g s) (Y k s ω) * U k s ω +
        deriv (deriv (g s)) (Y k s ω) * V k s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (Y k s ω) * V k s ω) ω) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support hg hgR t
  have hG₀ := continuousOn_partialTime hg
  have hG₁ := continuousOn_partialSpace hg
  have hG₂ := continuousOn_partialSpace2 hg
  have hm₀ : ∀ {Z : ℝ≥0 → Ω → ℝ}, Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦
        derivWithin (fun r ↦ g r (Z s ω)) (Set.Ici 0) s) := fun hZ ↦
    measurable_uncurry_comp_of_continuousOn
      (G := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s) hG₀ hZ
  have hm₁ : ∀ {Z : ℝ≥0 → Ω → ℝ}, Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ deriv (g s) (Z s ω)) := fun hZ ↦
    measurable_uncurry_comp_of_continuousOn (G := fun s x ↦ deriv (g s) x) hG₁ hZ
  have hm₂ : ∀ {Z : ℝ≥0 → Ω → ℝ}, Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ deriv (deriv (g s)) (Z s ω)) :=
    fun hZ ↦ measurable_uncurry_comp_of_continuousOn
      (G := fun s x ↦ deriv (deriv (g s)) x) hG₂ hZ
  have hdm := measurable_drift_comp hX hXm
    (G₀ := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s)
    (G₁ := fun s x ↦ deriv (g s) x) (G₂ := fun s x ↦ deriv (deriv (g s)) x) hG₀ hG₁ hG₂
  have hdi := ae_lintegral_drift_comp_lt_top hX hXc
    (G₀ := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s)
    (G₁ := fun s x ↦ deriv (g s) x) (G₂ := fun s x ↦ deriv (deriv (g s)) x) hG₀ hG₁ hG₂
  -- one subsequence along which the four limits hold almost surely
  obtain ⟨φ, hφ, hφU, hφV, hφY, hφt⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫⁻ s, ‖U (φ i) s ω - u s ω‖ₑ ∂(timeVolume 0 t)) atTop
        (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V (φ i) s ω - v s ω) ^ 2)
        ∂(timeVolume 0 t)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(timeVolume 0 t), Tendsto (fun i ↦ Y (φ i) s ω) atTop (𝓝 (X s ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun i ↦ Y (φ i) t ω) atTop (𝓝 (X t ω))) := by
    obtain ⟨n₁, hn₁, h₁⟩ := exists_subseq_ae_tendsto_zero_of_tendsto_measure (P := P)
      (Z := fun k ω ↦ ∫⁻ s, ‖U k s ω - u s ω‖ₑ ∂(timeVolume 0 t)) hU
    obtain ⟨n₂, hn₂, h₂⟩ := exists_subseq_ae_tendsto_zero_of_tendsto_measure (P := P)
      (Z := fun k ω ↦ ∫⁻ s, ENNReal.ofReal ((V (n₁ k) s ω - v s ω) ^ 2) ∂(timeVolume 0 t))
      fun ε hε ↦ (hVv ε hε).comp hn₁.tendsto_atTop
    obtain ⟨n₃, hn₃, h₃⟩ := exists_subseq_ae_ae_tendsto_of_ae_tendstoInMeasure
      (μ := timeVolume 0 t) (P := P) (F := fun k ↦ Y (n₁ (n₂ k))) (f := X)
      (fun k ↦ hYm _) hXm (by
        filter_upwards [ae_mem_Icc_timeVolume_approx 0 t] with s hs
        exact (hY s hs.2).comp (hn₁.comp hn₂).tendsto_atTop)
    obtain ⟨n₄, hn₄, h₄⟩ := ((hY t le_rfl).comp
      (hn₁.comp (hn₂.comp hn₃)).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨fun i ↦ n₁ (n₂ (n₃ (n₄ i))), hn₁.comp (hn₂.comp (hn₃.comp hn₄)), ?_, ?_, ?_, ?_⟩
    · filter_upwards [h₁] with ω hω
      exact hω.comp (hn₂.comp (hn₃.comp hn₄)).tendsto_atTop
    · filter_upwards [h₂] with ω hω
      exact hω.comp (hn₃.comp hn₄).tendsto_atTop
    · filter_upwards [h₃] with ω hω
      filter_upwards [hω] with s hs
      exact hs.comp hn₄.tendsto_atTop
    · filter_upwards [h₄] with ω hω
      exact hω
  -- the `ds`-integrals converge path by path
  have hds : ∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫ s, (derivWithin (fun r ↦ g r (Y (φ i) s ω))
      (Set.Ici 0) s + deriv (g s) (Y (φ i) s ω) * U (φ i) s ω +
      deriv (deriv (g s)) (Y (φ i) s ω) * V (φ i) s ω ^ 2 / 2) ∂(timeVolume 0 t)) atTop
      (𝓝 (∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t))) := by
    filter_upwards [hφU, hφV, hφY, hX.ae_lintegral_drift_lt_top, (hX.mem_itoClassW t).2.2,
      hdi] with ω h1 h2 h3 h4 h5 h6
    refine tendsto_integral_drift_of_tendsto (D := D)
      (a := fun i s ↦ derivWithin (fun r ↦ g r (Y (φ i) s ω)) (Set.Ici 0) s)
      (b := fun i (s : ℝ≥0) ↦ deriv (g s) (Y (φ i) s ω))
      (c := fun i (s : ℝ≥0) ↦ deriv (deriv (g s)) (Y (φ i) s ω))
      (U := fun i s ↦ U (φ i) s ω) (V := fun i s ↦ V (φ i) s ω)
      (a' := fun s ↦ derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s)
      (b' := fun (s : ℝ≥0) ↦ deriv (g s) (X s ω))
      (c' := fun (s : ℝ≥0) ↦ deriv (deriv (g s)) (X s ω))
      (u := fun s ↦ u s ω) (v := fun s ↦ v s ω)
      (fun i ↦ (hm₀ (hYm (φ i))).of_uncurry_right) (fun i ↦ (hm₁ (hYm (φ i))).of_uncurry_right)
      (fun i ↦ (hm₂ (hYm (φ i))).of_uncurry_right) (fun i ↦ (hUm (φ i)).of_uncurry_right)
      (fun i ↦ (hV (φ i)).1.of_uncurry_right) (hm₀ hXm).of_uncurry_right
      (hm₁ hXm).of_uncurry_right (hm₂ hXm).of_uncurry_right
      hX.measurable_drift.of_uncurry_right (hX.mem_itoClassW t).1.of_uncurry_right ?_ ?_ h1 h2
      (h4 t) h5 ⟨hdm.of_uncurry_right.aestronglyMeasurable, h6 t⟩
    · filter_upwards [ae_mem_Icc_timeVolume_approx 0 t] with s hs i
      exact hD s (Y (φ i) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs.2)
    · filter_upwards [h3] with s hs
      exact ⟨tendsto_slice_of_continuousOn hG₀ s hs, tendsto_slice_of_continuousOn hG₁ s hs,
        tendsto_slice_of_continuousOn hG₂ s hs⟩
  -- the `dB`-integrands converge in `L²` path by path
  have hdB : ∀ᵐ ω ∂P, Tendsto (fun i ↦ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
      ((deriv (g s) (Y (φ i) s ω) * V (φ i) s ω - deriv (g s) (X s ω) * v s ω) ^ 2)
        ∂(timeVolume 0 t)) atTop (𝓝 0) := by
    filter_upwards [hφV, hφY, (hX.mem_itoClassW t).2.2] with ω h2 h3 h5
    refine tendsto_lintegral_sq_mul_sub (D := D)
      (b := fun i (s : ℝ≥0) ↦ deriv (g s) (Y (φ i) s ω))
      (V := fun i s ↦ V (φ i) s ω) (b' := fun (s : ℝ≥0) ↦ deriv (g s) (X s ω))
      (v := fun s ↦ v s ω)
      (fun i ↦ (hm₁ (hYm (φ i))).of_uncurry_right) (fun i ↦ (hV (φ i)).1.of_uncurry_right)
      (hm₁ hXm).of_uncurry_right (hX.mem_itoClassW t).1.of_uncurry_right ?_ ?_ h2 h5
    · filter_upwards [ae_mem_Icc_timeVolume_approx 0 t] with s hs i
      exact (hD s (Y (φ i) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs.2)).2.1
    · filter_upwards [h3] with s hs
      exact tendsto_slice_of_continuousOn hG₁ s hs
  -- the `dB`-integrands are in `W(0, t)`
  have hFW : ∀ i, (fun (s : ℝ≥0) ω ↦ deriv (g s) (Y (φ i) s ω) * V (φ i) s ω) ∈
      itoClassW ℱ P 0 t := by
    intro i
    refine ⟨(hm₁ (hYm (φ i))).mul (hV (φ i)).1, fun s ↦
      (adapted_comp_of_continuousOn (G := fun s x ↦ deriv (g s) x) hG₁ (hYa (φ i)) s).mul
        ((hV (φ i)).2.1 s), ?_⟩
    filter_upwards [(hV (φ i)).2.2] with ω hω
    calc ∫⁻ (s : ℝ≥0), ENNReal.ofReal ((deriv (g s) (Y (φ i) s ω) * V (φ i) s ω) ^ 2)
          ∂(timeVolume 0 t)
        ≤ ∫⁻ s, ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (V (φ i) s ω ^ 2)
          ∂(timeVolume 0 t) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_Icc_timeVolume_approx 0 t] with s hs
          rw [← ENNReal.ofReal_mul (sq_nonneg D)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow]
          have hb := (hD s (Y (φ i) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs.2)).2.1
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2)
            (sq_nonneg _)
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  have hfW : (fun (s : ℝ≥0) ω ↦ deriv (g s) (X s ω) * v s ω) ∈ itoClassW ℱ P 0 t :=
    mul_mem_itoClassW_of_continuousOn hX hXm hXa hXc (G := fun s x ↦ deriv (g s) x) hG₁ t
  -- the `dB`-integrals converge in probability along `φ`
  have hconv : TendstoInMeasure P (fun i ↦ itoIntegralW B ℱ P 0 t
      (fun s ω ↦ deriv (g s) (Y (φ i) s ω) * V (φ i) s ω)) atTop
      (itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω)) := by
    refine tendstoInMeasure_itoIntegralW_of_tendsto hB zero_le hFW
      (fun ω ↦ hfW.1.of_uncurry_right.aemeasurable) ?_
    intro ε hε
    have hmeas : ∀ i, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
        ((deriv (g s) (Y (φ i) s ω) * V (φ i) s ω - deriv (g s) (X s ω) * v s ω) ^ 2)
          ∂(timeVolume 0 t)} := by
      intro i
      refine measurableSet_le measurable_const ?_
      exact Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal
        ((deriv (g s) (Y (φ i) s ω) * V (φ i) s ω - deriv (g s) (X s ω) * v s ω) ^ 2))
        (ENNReal.measurable_ofReal.comp (((hFW i).1.sub hfW.1).pow_const 2))
    have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using h0
    · filter_upwards [hdB] with ω hω
      filter_upwards [hω.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      exact hi
  -- a further subsequence along which the `dB`-integrals converge almost surely
  obtain ⟨n₅, hn₅, he⟩ := hconv.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hform, hds, hφt, he] with ω hωf hωds hωt hωe
  have hL : Tendsto (fun i ↦ g t (Y (φ (n₅ i)) t ω)) atTop (𝓝 (g t (X t ω))) :=
    ((contDiff_slice_space hg (NNReal.coe_nonneg t)).continuous.tendsto _).comp
      (hωt.comp hn₅.tendsto_atTop)
  have hR := ((tendsto_const_nhds (x := g 0 (X 0 ω))).add
    (hωds.comp hn₅.tendsto_atTop)).add hωe
  exact tendsto_nhds_unique (hL.congr fun i ↦ hωf (φ (n₅ i))) hR

end AnalysisBase.Stochastic
