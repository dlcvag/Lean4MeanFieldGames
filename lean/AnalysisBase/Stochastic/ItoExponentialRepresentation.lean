/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.SDEPicardStep

/-! # The Itô representation of `exp(∑ aᵢ B_{tᵢ})`

Øksendal, *Stochastic Differential Equations*, proves the Itô representation theorem
(Theorem 4.3.3) first for the random variables `exp(∫_0^T h dB - ½ ∫_0^T h² dt)` of (4.3.1), with
`h` deterministic, whose linear span is dense in `L²(ℱ_T, P)` (Lemma 4.3.2): by Itô's formula,
`Y_t = exp(∫_0^t h dB - ½ ∫_0^t h² ds)` solves `dY_t = Y_t h(t) dB_t`, so that
`Y_T = 1 + ∫_0^T Y_t h(t) dB_t`.

This file does this for the step functions `h = ∑ aᵢ 1_{[0, tᵢ)}`, for which
`∫_0^T h dB = ∑ aᵢ B_{tᵢ}` when every `tᵢ ≤ T`: the random variable `exp(∑ aᵢ B_{tᵢ})` is
`c + ∫_0^T f dB` almost surely, for a constant `c` and a process `f ∈ V(0, T)`.

The exponent `X_s = ∑ aᵢ (B_{s ∧ tᵢ} - B_0) - ½ ∫_0^s h² dr` is the continuous Itô process
`dX_s = -½ h(s)² ds + h(s) dB_s`, since on `[0, s]` the step function `h` agrees almost everywhere
with the elementary process `∑ aᵢ 1_{[0, s ∧ tᵢ)}`, whose integral is `∑ aᵢ (B_{s ∧ tᵢ} - B_0)`.
Itô's formula (`isContinuousItoProcess_comp`) for `g(x) = exp(x + κ)`, with
`κ = ½ ∫_0^T h² dr`, gives `d g(X_s) = g(X_s) h(s) dB_s`, so that
`exp(X_T + κ) = e^κ + ∫_0^T exp(X_s + κ) h(s) dB_s` almost surely. The integrand is in
`V(0, T)`: `h` is bounded, and
`exp(2 X_s) ≤ exp(∑ᵢ 2 aᵢ (B_{s ∧ tᵢ} - B_0)) ≤ 1 + ∑ᵢ exp(2 k aᵢ (B_{s ∧ tᵢ} - B_0))`, where each
term has the Gaussian mean `E[exp(c (B_r - B_0))] = exp(c² r / 2) ≤ exp(c² tᵢ / 2)`. Finally
`X_T + κ = ∑ aᵢ B_{tᵢ}`, since `B_0 = 0` almost surely.

## Main results

* `AnalysisBase.Stochastic.exists_itoIntegral_representation_exp_sum`: for times `tᵢ ≤ T`,
  `exp(∑ aᵢ B_{tᵢ}) = c + ∫_0^T f dB` almost surely, for some `c` and some `f ∈ V(0, T)`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section StepFunction

variable {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0)

/-- The deterministic step function `h = ∑ aᵢ 1_{[0, tᵢ)}`. -/
private noncomputable def repStep (s : ℝ≥0) : ℝ :=
  ∑ i, a i * (Set.Ico 0 (t i)).indicator 1 s

/-- The step function is measurable. -/
private lemma measurable_repStep : Measurable (repStep a t) :=
  Finset.measurable_sum _ fun i _ ↦
    (measurable_one.indicator measurableSet_Ico).const_mul (a i)

/-- The step function is bounded by `∑ |aᵢ|`. -/
private lemma abs_repStep_le (s : ℝ≥0) : |repStep a t s| ≤ ∑ i, |a i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  unfold Set.indicator
  split_ifs <;> simp

/-- The square of the step function is bounded by `(∑ |aᵢ|)²`. -/
private lemma repStep_sq_le (s : ℝ≥0) : repStep a t s ^ 2 ≤ (∑ i, |a i|) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_repStep_le a t s) 2

/-- The square of the step function is integrable on `[0, T]`. -/
private lemma integrable_repStep_sq (T : ℝ≥0) :
    Integrable (fun s ↦ repStep a t s ^ 2) (timeVolume 0 T) :=
  Integrable.of_bound ((measurable_repStep a t).pow_const 2).aestronglyMeasurable
    ((∑ i, |a i|) ^ 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact repStep_sq_le a t s)

/-- The primitive `s ↦ ∫_0^s h² dr` is continuous. -/
private lemma continuous_integral_repStep_sq :
    Continuous fun s ↦ ∫ r, repStep a t r ^ 2 ∂(timeVolume 0 s) := by
  have hK : ∀ s, |repStep a t s ^ 2| ≤ (∑ i, |a i|) ^ 2 := fun s ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact repStep_sq_le a t s
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  have h := continuousOn_integral_timeVolume ((measurable_repStep a t).pow_const 2) hK (s + 1)
  exact h.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one s))
    fun r hr ↦ ⟨zero_le, le_of_lt hr⟩)

/-- `exp(x₁ + ⋯ + x_k) ≤ 1 + ∑ᵢ exp(k xᵢ)`, since the sum is at most `k` times its largest
term. -/
private lemma exp_sum_le_one_add (x : Fin k → ℝ) :
    Real.exp (∑ i, x i) ≤ 1 + ∑ i, Real.exp (k * x i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have h1 : ∑ i, x i ≤ k * x j := by
    calc ∑ i, x i ≤ ∑ _i : Fin k, x j := Finset.sum_le_sum fun i hi ↦ hj i hi
      _ = k * x j := by simp
  calc Real.exp (∑ i, x i) ≤ Real.exp (k * x j) := Real.exp_le_exp.2 h1
    _ ≤ ∑ i, Real.exp (k * x i) :=
        Finset.single_le_sum (f := fun i ↦ Real.exp (k * x i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
    _ ≤ 1 + ∑ i, Real.exp (k * x i) := le_add_of_nonneg_left zero_le_one

end StepFunction

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- The Itô integral on `W(S, T)` sees a process only through its paths up to null sets of
`timeVolume S T`. -/
private lemma itoIntegralW_congr_of_ae {S T : ℝ≥0} {f₁ f₂ : ℝ≥0 → Ω → ℝ}
    (h : ∀ ω, ∀ᵐ r ∂(timeVolume S T), f₁ r ω = f₂ r ω) :
    itoIntegralW B ℱ P S T f₁ = itoIntegralW B ℱ P S T f₂ := by
  classical
  have key : ∀ (ψ : ℝ≥0 → ℝ) (ω : Ω),
      ∫⁻ r, ENNReal.ofReal ((ψ r - f₁ r ω) ^ 2) ∂(timeVolume S T) =
        ∫⁻ r, ENNReal.ofReal ((ψ r - f₂ r ω) ^ 2) ∂(timeVolume S T) := fun ψ ω ↦
    lintegral_congr_ae ((h ω).mono fun r hr ↦ by simp only [hr])
  simp only [itoIntegralW, key]

/-- Lebesgue measure on `[S, S]` is zero. -/
private lemma timeVolume_self_eq_zero' (S : ℝ≥0) : timeVolume S S = 0 := by
  have h := timeVolume_singleton S S S
  rw [timeVolume, Set.Icc_self, Measure.restrict_apply_self] at h
  rw [timeVolume, Set.Icc_self]
  exact Measure.restrict_eq_zero.2 h

/-- Almost every time for `timeVolume 0 s` is before `s`. -/
private lemma ae_lt_timeVolume (s : ℝ≥0) : ∀ᵐ r ∂(timeVolume 0 s), r < s := by
  have h1 : ∀ᵐ r ∂(timeVolume 0 s), r ∈ Set.Icc 0 s := by
    unfold timeVolume
    exact ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ r ∂(timeVolume 0 s), r ≠ s := by
    rw [ae_iff]
    exact measure_mono_null (fun r hr ↦ not_not.1 hr) (timeVolume_singleton 0 s s)
  filter_upwards [h1, h2] with r hr1 hr2
  exact lt_of_le_of_ne hr1.2 hr2

/-- The generator `cᵢ 1_{[0, s ∧ tᵢ)}` on `[0, s]`. -/
private noncomputable def repGen {k : ℕ} (c : Fin k → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0)
    (i : Fin k) : ElementaryGen ℱ 0 s where
  a := 0
  b := min s (t i)
  e := fun _ ↦ c i
  le_a := le_rfl
  a_le_b := zero_le
  b_le := min_le_left _ _
  measurable_e := measurable_const
  bounded_e := ⟨|c i|, fun _ ↦ le_rfl⟩

/-- The elementary process `∑ aᵢ 1_{[0, s ∧ tᵢ)}` on `[0, s]`. -/
private noncomputable def repElem {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0) :
    ElementaryGen ℱ 0 s →₀ ℝ :=
  ∑ i, Finsupp.single (repGen a t s i) 1

/-- The paths of the elementary process `∑ aᵢ 1_{[0, s ∧ tᵢ)}`. -/
private lemma repElem_process {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (s r : ℝ≥0) (ω : Ω) :
    ((repElem (ℱ := ℱ) a t s).sum fun γ c ↦ c * γ.process r ω) =
      ∑ i, (Set.Ico 0 (min s (t i))).indicator 1 r * a i := by
  rw [repElem, ← Finsupp.sum_finsetSum_index
    (h := fun (γ : ElementaryGen ℱ 0 s) (c : ℝ) ↦ c * γ.process r ω)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index
    (h := fun (γ : ElementaryGen ℱ 0 s) (c : ℝ) ↦ c * γ.process r ω) (zero_mul _), one_mul]
  rfl

/-- The elementary integral of `∑ aᵢ 1_{[0, s ∧ tᵢ)}` is `∑ aᵢ (B_{s ∧ tᵢ} - B_0)`. -/
private lemma repElem_integral {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ((repElem (ℱ := ℱ) a t s).sum fun γ c ↦ c * (γ.e ω * (B γ.b ω - B γ.a ω))) =
      ∑ i, a i * (B (min s (t i)) ω - B 0 ω) := by
  rw [repElem, ← Finsupp.sum_finsetSum_index
    (h := fun (γ : ElementaryGen ℱ 0 s) (c : ℝ) ↦ c * (γ.e ω * (B γ.b ω - B γ.a ω)))
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index
    (h := fun (γ : ElementaryGen ℱ 0 s) (c : ℝ) ↦ c * (γ.e ω * (B γ.b ω - B γ.a ω)))
    (zero_mul _), one_mul]
  rfl

/-- **The Itô integral of the step function** on `[0, s]`: `∫_0^s h dB = ∑ aᵢ (B_{s ∧ tᵢ} - B_0)`
almost surely. -/
private lemma itoIntegralW_repStep_ae (hB : IsFilteredPreBrownianReal B ℱ P) {k : ℕ}
    (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0) :
    itoIntegralW B ℱ P 0 s (fun r _ ↦ repStep a t r) =ᵐ[P]
      fun ω ↦ ∑ i, a i * (B (min s (t i)) ω - B 0 ω) := by
  have hcongr : itoIntegralW B ℱ P 0 s (fun r _ ↦ repStep a t r) =
      itoIntegralW B ℱ P 0 s
        (fun r ω ↦ (repElem (ℱ := ℱ) a t s).sum fun γ c ↦ c * γ.process r ω) := by
    refine itoIntegralW_congr_of_ae fun ω ↦ ?_
    filter_upwards [ae_lt_timeVolume s] with r hr
    rw [repElem_process, repStep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
    simp only [Set.indicator_apply, Set.mem_Ico, zero_le, true_and, lt_min_iff, hr]
  rw [hcongr]
  filter_upwards [itoIntegralW_elementary_ae_eq_sum hB zero_le (repElem (ℱ := ℱ) a t s)]
    with ω hω
  rw [hω, repElem_integral]

/-- The exponent `X_s = ∑ aᵢ (B_{s ∧ tᵢ} - B_0) - ½ ∫_0^s h² dr`. -/
private noncomputable def repExponent (B : ℝ≥0 → Ω → ℝ) {k : ℕ} (a : Fin k → ℝ)
    (t : Fin k → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, a i * (B (min s (t i)) ω - B 0 ω) - 1 / 2 * ∫ r, repStep a t r ^ 2 ∂(timeVolume 0 s)

/-- The exponent starts at `0`. -/
private lemma repExponent_zero {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (ω : Ω) :
    repExponent B a t 0 ω = 0 := by
  rw [repExponent, timeVolume_self_eq_zero', integral_zero_measure, mul_zero, sub_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [min_eq_left zero_le, sub_self, mul_zero]

/-- The exponent is jointly measurable. -/
private lemma measurable_repExponent (hBm : Measurable (Function.uncurry B)) {k : ℕ}
    (a : Fin k → ℝ) (t : Fin k → ℝ≥0) : Measurable (Function.uncurry (repExponent B a t)) := by
  have hB0 : Measurable fun p : ℝ≥0 × Ω ↦ B 0 p.2 :=
    hBm.comp (measurable_const.prodMk measurable_snd)
  have hBi : ∀ i, Measurable fun p : ℝ≥0 × Ω ↦ B (min p.1 (t i)) p.2 := fun i ↦
    hBm.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  have hq := (continuous_integral_repStep_sq a t).measurable
  exact (Finset.measurable_sum _ fun i _ ↦ ((hBi i).sub hB0).const_mul (a i)).sub
    ((hq.comp measurable_fst).const_mul _)

/-- The exponent is adapted. -/
private lemma adapted_repExponent (hB : IsFilteredPreBrownianReal B ℱ P) {k : ℕ}
    (a : Fin k → ℝ) (t : Fin k → ℝ≥0) : Adapted ℱ (repExponent B a t) := fun s ↦ by
  have h0 : Measurable[ℱ s] (B 0) := (hB.adapted 0).mono (ℱ.mono zero_le) le_rfl
  have hi : ∀ i, Measurable[ℱ s] (B (min s (t i))) := fun i ↦
    (hB.adapted _).mono (ℱ.mono (min_le_left _ _)) le_rfl
  exact (Finset.measurable_sum _ fun i _ ↦ ((hi i).sub h0).const_mul (a i)).sub_const _

/-- The paths of the exponent are continuous where those of `B` are. -/
private lemma continuous_repExponent {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) {ω : Ω}
    (hω : Continuous fun s ↦ B s ω) : Continuous fun s ↦ repExponent B a t s ω := by
  unfold repExponent
  exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((hω.comp (continuous_id.min continuous_const)).sub continuous_const)).sub
    (continuous_const.mul (continuous_integral_repStep_sq a t))

/-- **The exponent is a continuous Itô process**: `dX_s = -½ h(s)² ds + h(s) dB_s`. -/
private lemma isContinuousItoProcess_repExponent (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) :
    IsContinuousItoProcess (repExponent B a t) (fun s _ ↦ -(1 / 2) * repStep a t s ^ 2)
      (fun s _ ↦ repStep a t s) B ℱ P where
  mem_itoClassW T := ⟨(measurable_repStep a t).comp measurable_fst, fun _ ↦ measurable_const,
    Eventually.of_forall fun _ ↦ (integrable_repStep_sq a t T).lintegral_lt_top⟩
  measurable_drift := (((measurable_repStep a t).pow_const 2).const_mul _).comp measurable_fst
  adapted_drift _ := measurable_const
  ae_lintegral_drift_lt_top := Eventually.of_forall fun _ T ↦
    ((integrable_repStep_sq a t T).const_mul (-(1 / 2))).hasFiniteIntegral
  ae_eq s := by
    filter_upwards [itoIntegralW_repStep_ae hB a t s] with ω hω
    change repExponent B a t s ω = repExponent B a t 0 ω +
      ∫ r, -(1 / 2) * repStep a t r ^ 2 ∂(timeVolume 0 s) +
        itoIntegralW B ℱ P 0 s (fun r _ ↦ repStep a t r) ω
    rw [repExponent_zero, integral_const_mul, hω, repExponent]
    ring
  measurable := measurable_repExponent hBm a t
  adapted := adapted_repExponent hB a t
  ae_continuous := hBc.mono fun _ hω ↦ continuous_repExponent a t hω

/-- **Itô's formula for `exp(X_s + κ)`**: `d exp(X_s + κ) = exp(X_s + κ) h(s) dB_s`. -/
private lemma isContinuousItoProcess_exp_repExponent (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0) (κ : ℝ) :
    IsContinuousItoProcess (fun s ω ↦ Real.exp (repExponent B a t s ω + κ)) (fun _ _ ↦ 0)
      (fun s ω ↦ Real.exp (repExponent B a t s ω + κ) * repStep a t s) B ℱ P := by
  have hg : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ Real.exp (x + κ))
      (Set.Ici 0 ×ˢ Set.univ) := by
    have : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (p.2 + κ)) := by fun_prop
    exact this.contDiffOn
  have h := isContinuousItoProcess_comp hB hBm hBc
    (isContinuousItoProcess_repExponent hB hBm hBc a t) hg
  have hd : deriv (fun x ↦ Real.exp (x + κ)) = fun x ↦ Real.exp (x + κ) := by
    funext x
    rw [((hasDerivAt_id' x).add_const κ).exp.deriv, mul_one]
  convert h using 1
  · funext s ω
    simp only [derivWithin_fun_const, Pi.zero_apply, hd]
    ring
  · funext s ω
    simp only [hd]

/-- **Exponential moments of the increments** `B_{s ∧ τ} - B_0`: `exp(c (B_{s ∧ τ} - B_0))` is
integrable on `[0, T] × Ω`, since its mean at time `s` is `exp(c² (s ∧ τ) / 2) ≤ exp(c² τ / 2)`. -/
private lemma integrable_exp_mul_inc (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (c : ℝ) (τ T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (c * (B (min p.1 τ) p.2 - B 0 p.2)))
      ((timeVolume 0 T).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hB0 : Measurable fun p : ℝ≥0 × Ω ↦ B 0 p.2 :=
    hBm.comp (measurable_const.prodMk measurable_snd)
  have hBτ : Measurable fun p : ℝ≥0 × Ω ↦ B (min p.1 τ) p.2 :=
    hBm.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ Real.exp (c * (B (min p.1 τ) p.2 - B 0 p.2)) :=
    ((hBτ.sub hB0).const_mul c).exp
  have hmom : ∀ s : ℝ≥0, ∫⁻ ω, ‖Real.exp (c * (B (min s τ) ω - B 0 ω))‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (τ * c ^ 2 / 2)) := by
    intro s
    have hX := hB.hasLaw_sub (min s τ) 0
    have hint : Integrable (fun ω ↦ Real.exp (c * (B (min s τ) - B 0) ω)) P := by
      rw [← mgf_pos_iff, mgf_gaussianReal hX]
      exact Real.exp_pos _
    have hv : ((nndist (min s τ).1 (0 : ℝ≥0).1 : ℝ≥0) : ℝ) ≤ τ := by
      rw [coe_nndist, Real.dist_eq]
      simp only [NNReal.val_eq_coe, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
      exact_mod_cast min_le_right s τ
    calc ∫⁻ ω, ‖Real.exp (c * (B (min s τ) ω - B 0 ω))‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (B (min s τ) - B 0) ω)) ∂P :=
          lintegral_congr fun ω ↦ Real.enorm_eq_ofReal (Real.exp_pos _).le
      _ = ENNReal.ofReal (mgf (B (min s τ) - B 0) P c) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (Real.exp (τ * c ^ 2 / 2)) := by
          rw [mgf_gaussianReal hX]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [zero_mul, zero_add]
          gcongr
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
  calc ∫⁻ s, ∫⁻ ω, ‖Real.exp (c * (B (min (s, ω).1 τ) (s, ω).2 - B 0 (s, ω).2))‖ₑ ∂P
        ∂(timeVolume 0 T)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (τ * c ^ 2 / 2)) ∂(timeVolume 0 T) :=
        lintegral_mono fun s ↦ hmom s
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **The integrand is in `V(0, T)`**: `exp(X_s + κ) h(s)` is square integrable on `[0, T] × Ω`,
since `h` is bounded and `exp(2 X_s) ≤ 1 + ∑ᵢ exp(2 k aᵢ (B_{s ∧ tᵢ} - B_0))`. -/
private lemma memLp_exp_repExponent_mul (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) {k : ℕ} (a : Fin k → ℝ) (t : Fin k → ℝ≥0)
    (κ : ℝ) (T : ℝ≥0) :
    MemLp (Function.uncurry fun s ω ↦ Real.exp (repExponent B a t s ω + κ) * repStep a t s) 2
      ((timeVolume 0 T).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm : Measurable (Function.uncurry fun s ω ↦
      Real.exp (repExponent B a t s ω + κ) * repStep a t s) :=
    ((measurable_repExponent hBm a t).add_const κ).exp.mul
      ((measurable_repStep a t).comp measurable_fst)
  have hG : Integrable (fun p : ℝ≥0 × Ω ↦ (∑ i, |a i|) ^ 2 * Real.exp (2 * κ) *
      (1 + ∑ i, Real.exp ((k * (2 * a i)) * (B (min p.1 (t i)) p.2 - B 0 p.2))))
      ((timeVolume 0 T).prod P) :=
    ((integrable_const 1).add (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_inc hB hBm _ (t i) T)).const_mul _
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine hG.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (Real.exp (repExponent B a t s ω + κ) * repStep a t s) ^ 2 ≤ _
  have hq : 0 ≤ ∫ r, repStep a t r ^ 2 ∂(timeVolume 0 s) :=
    integral_nonneg fun r ↦ sq_nonneg _
  have hX : 2 * (repExponent B a t s ω + κ) ≤
      2 * κ + ∑ i, 2 * a i * (B (min s (t i)) ω - B 0 ω) := by
    have hsum : ∑ i, 2 * a i * (B (min s (t i)) ω - B 0 ω) =
        2 * ∑ i, a i * (B (min s (t i)) ω - B 0 ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, repExponent]
    linarith
  have hexp := exp_sum_le_one_add (fun i ↦ 2 * a i * (B (min s (t i)) ω - B 0 ω))
  calc (Real.exp (repExponent B a t s ω + κ) * repStep a t s) ^ 2
      = Real.exp (2 * (repExponent B a t s ω + κ)) * repStep a t s ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
    _ ≤ Real.exp (2 * κ + ∑ i, 2 * a i * (B (min s (t i)) ω - B 0 ω)) * (∑ i, |a i|) ^ 2 :=
        mul_le_mul (Real.exp_le_exp.2 hX) (repStep_sq_le a t s) (sq_nonneg _)
          (Real.exp_pos _).le
    _ = (∑ i, |a i|) ^ 2 * Real.exp (2 * κ) *
          Real.exp (∑ i, 2 * a i * (B (min s (t i)) ω - B 0 ω)) := by
        rw [Real.exp_add]
        ring
    _ ≤ (∑ i, |a i|) ^ 2 * Real.exp (2 * κ) *
          (1 + ∑ i, Real.exp ((k * (2 * a i)) * (B (min s (t i)) ω - B 0 ω))) := by
        gcongr
        refine hexp.trans_eq ?_
        simp only [mul_assoc]

end Process

/-- **The Itô representation of `exp(∑ aᵢ B_{tᵢ})`** (Øksendal, proof of Theorem 4.3.3, first
step, for the step functions `h = ∑ aᵢ 1_{[0, tᵢ)}` in (4.3.1)): for a real Brownian motion `B`
for `ℱ`, jointly measurable and with almost every path continuous, reals `aᵢ` and times
`tᵢ ≤ T`, there are a constant `c` and a process `f ∈ V(0, T)` (jointly measurable, adapted, and
square integrable on `[0, T] × Ω`) with `exp(∑ aᵢ B_{tᵢ}) = c + ∫_0^T f dB` almost surely. -/
theorem exists_itoIntegral_representation_exp_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {T : ℝ≥0} {k : ℕ} (a : Fin k → ℝ)
    (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    ∃ (c : ℝ) (f : ℝ≥0 → Ω → ℝ), Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      (fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)) =ᵐ[P] fun ω ↦ c + itoIntegral B ℱ P 0 T f ω := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / 2 * ∫ r, repStep a t r ^ 2 ∂(timeVolume 0 T) := ⟨_, rfl⟩
  have hY := isContinuousItoProcess_exp_repExponent hB hBm hBc a t κ
  have hfm : Measurable (Function.uncurry fun s ω ↦
      Real.exp (repExponent B a t s ω + κ) * repStep a t s) :=
    ((measurable_repExponent hBm a t).add_const κ).exp.mul
      ((measurable_repStep a t).comp measurable_fst)
  have hfa : Adapted ℱ fun s ω ↦ Real.exp (repExponent B a t s ω + κ) * repStep a t s :=
    fun s ↦ ((adapted_repExponent hB a t s).add_const κ).exp.mul_const _
  have hfL := memLp_exp_repExponent_mul hB hBm a t κ T
  refine ⟨Real.exp κ, _, hfm, hfa, hfL, ?_⟩
  filter_upwards [hY.ae_eq T, itoIntegralW_ae_eq_itoIntegral hB zero_le hfm hfa hfL,
    hB.eval_zero_ae_eq_zero] with ω h1 h2 h0
  have hX : repExponent B a t T ω + κ = ∑ i, a i * B (t i) ω := by
    have hi : ∀ i, a i * (B (min T (t i)) ω - B 0 ω) = a i * B (t i) ω := fun i ↦ by
      rw [min_eq_right (ht i), h0, sub_zero]
    rw [repExponent, hκ]
    simp only [hi]
    ring
  calc Real.exp (∑ i, a i * B (t i) ω) = Real.exp (repExponent B a t T ω + κ) := by rw [hX]
    _ = Real.exp (repExponent B a t 0 ω + κ) + ∫ _, (0 : ℝ) ∂(timeVolume 0 T) +
          itoIntegralW B ℱ P 0 T
            (fun s ω ↦ Real.exp (repExponent B a t s ω + κ) * repStep a t s) ω := h1
    _ = Real.exp κ + itoIntegral B ℱ P 0 T
          (fun s ω ↦ Real.exp (repExponent B a t s ω + κ) * repStep a t s) ω := by
        rw [repExponent_zero, zero_add, integral_zero, add_zero, h2]

end AnalysisBase.Stochastic
