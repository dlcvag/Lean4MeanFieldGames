/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaMultidim
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.SDEPicardStep

/-! # The Itô representation of `exp(∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ))` in `m` dimensions

Øksendal, *Stochastic Differential Equations*, proves the Itô representation theorem
(Theorem 4.3.3) first for the random variables `exp(∫_0^T h dB - ½ ∫_0^T |h|² dt)` of (4.3.1),
with `h` deterministic, whose linear span is dense in `L²(ℱ_T, P)` (Lemma 4.3.2). This file does
this for an `m`-dimensional Brownian motion `B = (B_1, …, B_m)` and the step functions
`h_j = ∑ᵢ aᵢⱼ 1_{[0, tᵢ)}`, for which `∑ⱼ ∫_0^T h_j dB_j = ∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ)` when every
`tᵢ ≤ T`: the random variable `exp(∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ))` is `c + ∑ⱼ ∫_0^T f_j dB_j` almost surely,
for a constant `c` and processes `f_j ∈ V(0, T)`.

The exponent `X_s = ∑ⱼ ∑ᵢ aᵢⱼ (B_j(s ∧ tᵢ) - B_j(0)) - ½ ∑ⱼ ∫_0^s h_j² dr` is the Itô process
`dX_s = -½ ∑ⱼ h_j(s)² ds + ∑ⱼ h_j(s) dB_j(s)` in `ℝ¹`, since on `[0, s]` each step function `h_j`
agrees almost everywhere with an elementary process whose integral against the coordinate `B_j` is
`∑ᵢ aᵢⱼ (B_j(s ∧ tᵢ) - B_j(0))`. The general Itô formula (`ae_eq_ito_formula_multidim`) for
`g(x) = exp(x + κ)`, with `κ = ½ ∑ⱼ ∫_0^T h_j² dr`, gives
`d g(X_s) = ∑ⱼ g(X_s) h_j(s) dB_j(s)`, the drift `g(X) (-½ ∑ⱼ h_j²) + ½ g(X) ∑ⱼ h_j²` being `0`, so
that `exp(X_T + κ) = e^κ + ∑ⱼ ∫_0^T exp(X_s + κ) h_j(s) dB_j(s)` almost surely. The integrands
are in `V(0, T)`: each `h_j` is bounded, and
`exp(2 X_s) ≤ exp(∑ⱼ ∑ᵢ 2 aᵢⱼ (B_j(s ∧ tᵢ) - B_j(0)))` is at most a sum of terms
`exp(c (B_j(s ∧ tᵢ) - B_j(0)))`, each with a Gaussian mean `exp(c² (s ∧ tᵢ) / 2) ≤ exp(c² tᵢ / 2)`.
Finally `X_T + κ = ∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ)`, since `B(0) = 0` almost surely.

The helpers on a real Brownian motion are those of `ItoExponentialRepresentation`, where they are
private; they are applied here to each coordinate `B_j`.

## Main results

* `AnalysisBase.Stochastic.exists_itoIntegral_representation_exp_sum_multidim`: for times
  `tᵢ ≤ T`, `exp(∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ)) = c + ∑ⱼ ∫_0^T f_j dB_j` almost surely, for some `c` and some
  `f_j ∈ V(0, T)`. -/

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

end Process

section Multidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {k : ℕ}

/-- A coordinate `B_j` of a jointly measurable process is jointly measurable. -/
private lemma measurable_uncurry_coord (hBm : Measurable (Function.uncurry B)) (j : Fin m) :
    Measurable (Function.uncurry fun s ω ↦ B s ω j) :=
  (PiLp.continuous_apply 2 _ j).measurable.comp hBm

/-- The exponent
`X_s = ∑ⱼ ∑ᵢ aᵢⱼ (B_j(s ∧ tᵢ) - B_j(0)) - ½ ∑ⱼ ∫_0^s h_j² dr`, with `h_j = ∑ᵢ aᵢⱼ 1_{[0, tᵢ)}`. -/
private noncomputable def repExponentMultidim (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, ∑ i, a i j * (B (min s (t i)) ω j - B 0 ω j) -
    1 / 2 * ∑ j, ∫ r, repStep (fun i ↦ a i j) t r ^ 2 ∂(timeVolume 0 s)

/-- The exponent, as a process in `ℝ¹`. -/
private noncomputable def repExponentVec (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ repExponentMultidim B a t s ω

/-- The exponent starts at `0`. -/
private lemma repExponentMultidim_zero (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) (ω : Ω) :
    repExponentMultidim B a t 0 ω = 0 := by
  rw [repExponentMultidim, timeVolume_self_eq_zero']
  simp only [integral_zero_measure, Finset.sum_const_zero, mul_zero, sub_zero]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [min_eq_left zero_le, sub_self, mul_zero]

/-- The exponent is jointly measurable. -/
private lemma measurable_repExponentMultidim (hBm : Measurable (Function.uncurry B))
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) :
    Measurable (Function.uncurry (repExponentMultidim B a t)) := by
  have hB0 : ∀ j, Measurable fun p : ℝ≥0 × Ω ↦ B 0 p.2 j := fun j ↦
    (measurable_uncurry_coord hBm j).comp (measurable_const.prodMk measurable_snd)
  have hBi : ∀ i j, Measurable fun p : ℝ≥0 × Ω ↦ B (min p.1 (t i)) p.2 j := fun i j ↦
    (measurable_uncurry_coord hBm j).comp
      ((measurable_fst.min measurable_const).prodMk measurable_snd)
  have hq : ∀ j, Measurable fun s ↦ ∫ r, repStep (fun i ↦ a i j) t r ^ 2 ∂(timeVolume 0 s) :=
    fun j ↦ (continuous_integral_repStep_sq _ t).measurable
  exact (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
    ((hBi i j).sub (hB0 j)).const_mul (a i j)).sub
    ((Finset.measurable_sum _ fun j _ ↦ (hq j).comp measurable_fst).const_mul _)

/-- The exponent is adapted. -/
private lemma adapted_repExponentMultidim (hB : IsFilteredPreBrownianMotion B ℱ P)
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) : Adapted ℱ (repExponentMultidim B a t) := by
  intro s
  have h0 : ∀ j, Measurable[ℱ s] fun ω ↦ B 0 ω j := fun j ↦
    ((hB.isFilteredPreBrownianReal_coord j).adapted 0).mono (ℱ.mono zero_le) le_rfl
  have hi : ∀ i j, Measurable[ℱ s] fun ω ↦ B (min s (t i)) ω j := fun i j ↦
    ((hB.isFilteredPreBrownianReal_coord j).adapted _).mono (ℱ.mono (min_le_left _ _)) le_rfl
  exact (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
    ((hi i j).sub (h0 j)).const_mul (a i j)).sub_const _

/-- The paths of the exponent are continuous where those of `B` are. -/
private lemma continuous_repExponentMultidim (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0)
    {ω : Ω} (hω : Continuous fun s ↦ B s ω) :
    Continuous fun s ↦ repExponentMultidim B a t s ω := by
  have hj : ∀ j, Continuous fun s ↦ B s ω j := fun j ↦ (PiLp.continuous_apply 2 _ j).comp hω
  unfold repExponentMultidim
  exact (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (((hj j).comp (continuous_id.min continuous_const)).sub continuous_const)).sub
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_integral_repStep_sq _ t))

/-- A map into `ℝ¹` is measurable when its coordinate is. -/
private lemma measurable_toLp_fin_one {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ}
    (hf : Measurable f) :
    Measurable fun x ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ f x : EuclideanSpace ℝ (Fin 1)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun _ ↦ hf)

/-- The exponent in `ℝ¹` is jointly measurable. -/
private lemma measurable_repExponentVec (hBm : Measurable (Function.uncurry B))
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) :
    Measurable (Function.uncurry (repExponentVec B a t)) :=
  measurable_toLp_fin_one (measurable_repExponentMultidim hBm a t)

/-- The exponent in `ℝ¹` is adapted. -/
private lemma adapted_repExponentVec (hB : IsFilteredPreBrownianMotion B ℱ P)
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) : Adapted ℱ (repExponentVec B a t) := fun s ↦
  measurable_toLp_fin_one (mα := ℱ s) (adapted_repExponentMultidim hB a t s)

/-- The paths of the exponent in `ℝ¹` are continuous where those of `B` are. -/
private lemma continuous_repExponentVec (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) {ω : Ω}
    (hω : Continuous fun s ↦ B s ω) : Continuous fun s ↦ repExponentVec B a t s ω :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_repExponentMultidim a t hω)

/-- **The exponent is an Itô process in `ℝ¹`**:
`dX_s = -½ ∑ⱼ h_j(s)² ds + ∑ⱼ h_j(s) dB_j(s)`. -/
private lemma isItoProcessMultidim_repExponentVec (hB : IsFilteredPreBrownianMotion B ℱ P)
    (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0) :
    IsItoProcessMultidim (repExponentVec B a t)
      (fun _ s _ ↦ -(1 / 2) * ∑ j, repStep (fun i ↦ a i j) t s ^ 2)
      (fun _ j s _ ↦ repStep (fun i ↦ a i j) t s) B ℱ P where
  mem_itoClassW _ j T := ⟨(measurable_repStep _ t).comp measurable_fst,
    fun _ ↦ measurable_const,
    Eventually.of_forall fun _ ↦ (integrable_repStep_sq (fun i ↦ a i j) t T).lintegral_lt_top⟩
  measurable_drift _ := ((Finset.measurable_sum _ fun j _ ↦
    (measurable_repStep (fun i ↦ a i j) t).pow_const 2).const_mul _).comp measurable_fst
  adapted_drift _ _ := measurable_const
  ae_lintegral_drift_lt_top _ := Eventually.of_forall fun _ T ↦
    ((integrable_finsetSum _ fun j _ ↦ integrable_repStep_sq (fun i ↦ a i j) t T).const_mul
      (-(1 / 2))).hasFiniteIntegral
  ae_eq _ s := by
    have hj : ∀ᵐ ω ∂P, ∀ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 s
        (fun r _ ↦ repStep (fun i ↦ a i j) t r) ω =
          ∑ i, a i j * (B (min s (t i)) ω j - B 0 ω j) :=
      ae_all_iff.2 fun j ↦ itoIntegralW_repStep_ae (hB.isFilteredPreBrownianReal_coord j) _ t s
    filter_upwards [hj] with ω hω
    change repExponentMultidim B a t s ω = repExponentMultidim B a t 0 ω +
      ∫ r, -(1 / 2) * ∑ j, repStep (fun i ↦ a i j) t r ^ 2 ∂(timeVolume 0 s) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 s (fun r _ ↦ repStep (fun i ↦ a i j) t r) ω
    rw [repExponentMultidim_zero, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_repStep_sq (fun i ↦ a i j) t s]
    simp only [hω]
    rw [repExponentMultidim]
    ring

/-- The derivative of `x ↦ exp(x₀ + κ)` on `ℝ¹`. -/
private lemma hasFDerivAt_exp_coord_add (κ : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (x 0 + κ))
      (Real.exp (z 0 + κ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.add_const κ).exp

/-- The partial derivative of `x ↦ exp(x₀ + κ)` on `ℝ¹` is `exp(x₀ + κ)`. -/
private lemma fderiv_exp_coord_add_single (κ : ℝ) (z : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (x 0 + κ)) z
      (EuclideanSpace.single i 1) = Real.exp (z 0 + κ) := by
  rw [(hasFDerivAt_exp_coord_add κ z).fderiv, Subsingleton.elim i 0]
  simp

/-- **The integrands are in `V(0, T)`**: `exp(X_s + κ) h_j(s)` is square integrable on
`[0, T] × Ω`, since `h_j` is bounded and `exp(2 X_s)` is at most a sum of exponential moments of
the increments of the coordinates. -/
private lemma memLp_exp_repExponentMultidim_mul (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (a : Fin k → Fin m → ℝ) (t : Fin k → ℝ≥0)
    (κ : ℝ) (T : ℝ≥0) (j : Fin m) :
    MemLp (Function.uncurry fun s ω ↦
      Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) 2
      ((timeVolume 0 T).prod P) := by
  have := (hB.isFilteredPreBrownianReal_coord j).isGaussianProcess.isProbabilityMeasure
  have hm : Measurable (Function.uncurry fun s ω ↦
      Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) :=
    ((measurable_repExponentMultidim hBm a t).add_const κ).exp.mul
      ((measurable_repStep _ t).comp measurable_fst)
  have hG : Integrable (fun p : ℝ≥0 × Ω ↦ (∑ i, |a i j|) ^ 2 * Real.exp (2 * κ) *
      (1 + ∑ j', (1 + ∑ i, Real.exp ((k * (m * (2 * a i j'))) *
        (B (min p.1 (t i)) p.2 j' - B 0 p.2 j')))))
      ((timeVolume 0 T).prod P) :=
    ((integrable_const 1).add (integrable_finsetSum _ fun j' _ ↦ (integrable_const 1).add
      (integrable_finsetSum _ fun i _ ↦ integrable_exp_mul_inc
        (hB.isFilteredPreBrownianReal_coord j') (measurable_uncurry_coord hBm j') _ (t i)
        T))).const_mul _
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine hG.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) ^ 2 ≤ _
  have hq : 0 ≤ ∑ j', ∫ r, repStep (fun i ↦ a i j') t r ^ 2 ∂(timeVolume 0 s) :=
    Finset.sum_nonneg fun j' _ ↦ integral_nonneg fun r ↦ sq_nonneg _
  have hX : 2 * (repExponentMultidim B a t s ω + κ) ≤
      2 * κ + ∑ j', ∑ i, 2 * a i j' * (B (min s (t i)) ω j' - B 0 ω j') := by
    have hsum : ∑ j', ∑ i, 2 * a i j' * (B (min s (t i)) ω j' - B 0 ω j') =
        2 * ∑ j', ∑ i, a i j' * (B (min s (t i)) ω j' - B 0 ω j') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, repExponentMultidim]
    linarith
  have hexp : Real.exp (∑ j', ∑ i, 2 * a i j' * (B (min s (t i)) ω j' - B 0 ω j')) ≤
      1 + ∑ j', (1 + ∑ i, Real.exp ((k * (m * (2 * a i j'))) *
        (B (min s (t i)) ω j' - B 0 ω j'))) := by
    refine (exp_sum_le_one_add _).trans ?_
    gcongr with j'
    rw [Finset.mul_sum]
    refine (exp_sum_le_one_add _).trans_eq ?_
    simp only [mul_assoc]
  calc (Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) ^ 2
      = Real.exp (2 * (repExponentMultidim B a t s ω + κ)) *
          repStep (fun i ↦ a i j) t s ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
    _ ≤ Real.exp (2 * κ + ∑ j', ∑ i, 2 * a i j' * (B (min s (t i)) ω j' - B 0 ω j')) *
          (∑ i, |a i j|) ^ 2 :=
        mul_le_mul (Real.exp_le_exp.2 hX) (repStep_sq_le _ t s) (sq_nonneg _)
          (Real.exp_pos _).le
    _ = (∑ i, |a i j|) ^ 2 * Real.exp (2 * κ) *
          Real.exp (∑ j', ∑ i, 2 * a i j' * (B (min s (t i)) ω j' - B 0 ω j')) := by
        rw [Real.exp_add]
        ring
    _ ≤ (∑ i, |a i j|) ^ 2 * Real.exp (2 * κ) *
          (1 + ∑ j', (1 + ∑ i, Real.exp ((k * (m * (2 * a i j'))) *
            (B (min s (t i)) ω j' - B 0 ω j')))) := by
        gcongr

end Multidim

/-- **The Itô representation of `exp(∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ))`** (Øksendal, proof of Theorem 4.3.3,
first step, for an `m`-dimensional Brownian motion and the step functions
`h_j = ∑ᵢ aᵢⱼ 1_{[0, tᵢ)}` in (4.3.1)): for an `m`-dimensional Brownian motion `B` for `ℱ`,
jointly measurable and with almost every path continuous, reals `aᵢⱼ` and times `tᵢ ≤ T`, there
are a constant `c` and processes `f_j ∈ V(0, T)` (jointly measurable, adapted, and square
integrable on `[0, T] × Ω`) with `exp(∑ᵢ ∑ⱼ aᵢⱼ B_j(tᵢ)) = c + ∑ⱼ ∫_0^T f_j dB_j` almost
surely. -/
theorem exists_itoIntegral_representation_exp_sum_multidim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {T : ℝ≥0} {k : ℕ} (a : Fin k → Fin m → ℝ)
    (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    ∃ (c : ℝ) (f : Fin m → ℝ≥0 → Ω → ℝ),
      (∀ j, Measurable (Function.uncurry (f j)) ∧ Adapted ℱ (f j) ∧
        MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P)) ∧
      (fun ω ↦ Real.exp (∑ i, ∑ j, a i j * B (t i) ω j)) =ᵐ[P]
        fun ω ↦ c + ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 1 / 2 * ∑ j, ∫ r, repStep (fun i ↦ a i j) t r ^ 2 ∂(timeVolume 0 T) := ⟨_, rfl⟩
  have hg : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦
      Real.exp (x 0 + κ)) (Set.Ici 0 ×ˢ Set.univ) := by
    have : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.exp (p.2 0 + κ)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).add
        contDiff_const).exp
    exact this.contDiffOn
  have hIto := ae_eq_ito_formula_multidim hB hBm hBc (isItoProcessMultidim_repExponentVec hB a t)
    (measurable_repExponentVec hBm a t) (adapted_repExponentVec hB a t)
    (hBc.mono fun _ hω ↦ continuous_repExponentVec a t hω) hg T
  have hfm : ∀ j, Measurable (Function.uncurry fun s ω ↦
      Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) := fun j ↦
    ((measurable_repExponentMultidim hBm a t).add_const κ).exp.mul
      ((measurable_repStep _ t).comp measurable_fst)
  have hfa : ∀ j, Adapted ℱ fun s ω ↦
      Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s := fun j s ↦
    ((adapted_repExponentMultidim hB a t s).add_const κ).exp.mul_const _
  have hfL := memLp_exp_repExponentMultidim_mul hB hBm a t κ T
  refine ⟨Real.exp κ, fun j s ω ↦ Real.exp (repExponentMultidim B a t s ω + κ) *
    repStep (fun i ↦ a i j) t s, fun j ↦ ⟨hfm j, hfa j, hfL j⟩, ?_⟩
  have hW : ∀ᵐ ω ∂P, ∀ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 T
      (fun s ω ↦ Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) ω =
      itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T
      (fun s ω ↦ Real.exp (repExponentMultidim B a t s ω + κ) * repStep (fun i ↦ a i j) t s) ω :=
    ae_all_iff.2 fun j ↦ itoIntegralW_ae_eq_itoIntegral (hB.isFilteredPreBrownianReal_coord j)
      zero_le (hfm j) (hfa j) (hfL j)
  have h0 : ∀ᵐ ω ∂P, ∀ j, B 0 ω j = 0 :=
    ae_all_iff.2 fun j ↦ (hB.isFilteredPreBrownianReal_coord j).eval_zero_ae_eq_zero
  filter_upwards [hIto, hW, h0] with ω h1 h2 h3
  have hX : repExponentMultidim B a t T ω + κ = ∑ i, ∑ j, a i j * B (t i) ω j := by
    have hi : ∀ i j, a i j * (B (min T (t i)) ω j - B 0 ω j) = a i j * B (t i) ω j :=
      fun i j ↦ by rw [min_eq_right (ht i), h3 j, sub_zero]
    rw [repExponentMultidim, hκ]
    simp only [hi]
    rw [Finset.sum_comm]
    ring
  rw [← hX]
  change Real.exp (repExponentVec B a t T ω 0 + κ) = _
  rw [h1]
  have hcancel : ∀ E S : ℝ, E * (-(1 / 2) * S) + E * S / 2 = 0 := fun E S ↦ by ring
  have hvec : ∀ s ω' (i : Fin 1), repExponentVec B a t s ω' i = repExponentMultidim B a t s ω' :=
    fun _ _ _ ↦ rfl
  simp only [derivWithin_fun_const, Pi.zero_apply, Fin.sum_univ_one, fderiv_exp_coord_add_single,
    zero_add, ← pow_two, hcancel, integral_zero, add_zero, hvec, repExponentMultidim_zero]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ h2 l)

end AnalysisBase.Stochastic
