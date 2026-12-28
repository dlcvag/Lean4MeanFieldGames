/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.KolmogorovContinuity

/-! # Continuous versions of processes with Gaussian increments

A real process `X` whose increments are Gaussian, with `E[(X_t - X_s)²] ≤ C_T |t - s|` for
`0 ≤ s ≤ t ≤ T`, has a continuous version. The fourth moment of a Gaussian random variable is at
most a constant times the square of its second moment, so Kolmogorov's condition holds with `α = 4`
and `β = 1`, and the result follows from Kolmogorov's continuity theorem (Øksendal, *Stochastic
Differential Equations*, Theorem 2.2.3). It gives the continuous versions of the Brownian motion `R`
of Lemma 6.2.6 and of the estimate of Theorem 6.2.8.

## Main results

* `AnalysisBase.Stochastic.integral_pow_four_le_of_hasGaussianLaw`: `E[ξ⁴] ≤ K (E[ξ²])²` for a
  Gaussian `ξ`, with a universal constant `K`.
* `AnalysisBase.Stochastic.exists_continuous_version_of_hasGaussianLaw_sub`: the continuous version,
  jointly measurable and with every path continuous. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The fourth moment of a Gaussian random variable is controlled by its second moment**: if `ξ`
is a real Gaussian random variable, then `E[ξ⁴] ≤ 8 (1 + E[N⁴]) (E[ξ²])²`, where `N` is a standard
Gaussian. -/
theorem integral_pow_four_le_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → ℝ} (hξ : HasGaussianLaw ξ P) :
    ∫ ω, ξ ω ^ 4 ∂P ≤
      8 * (1 + ∫ z, z ^ 4 ∂(gaussianReal 0 1)) * (∫ ω, ξ ω ^ 2 ∂P) ^ 2 := by
  have := hξ.isProbabilityMeasure
  have hξ2 : MemLp ξ 2 P := hξ.memLp (by norm_num)
  set m : ℝ := ∫ ω, ξ ω ∂P with hm
  set v : ℝ≥0 := Var[ξ; P].toNNReal with hv
  set K : ℝ := ∫ z, z ^ 4 ∂(gaussianReal 0 1) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun z ↦ by positivity
  have hv' : (v : ℝ) = ∫ ω, ξ ω ^ 2 ∂P - m ^ 2 := by
    rw [hv, Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_sub hξ2]
    simp [hm]
  have hmap : P.map ξ = (gaussianReal 0 1).map fun z ↦ m + Real.sqrt v * z := by
    rw [hξ.map_eq_gaussianReal,
      show (fun z : ℝ ↦ m + Real.sqrt v * z) = (fun z ↦ m + z) ∘ fun z ↦ Real.sqrt v * z from rfl,
      ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp [hm]
    · apply NNReal.eq
      simp [hv, Real.sq_sqrt]
  have hi4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    have h : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
    refine (integrable_norm_iff (by fun_prop)).1 (h.integrable_norm_pow'.congr ?_)
    exact Filter.Eventually.of_forall fun x ↦ by simp [norm_pow]
  have h4 : ∫ ω, ξ ω ^ 4 ∂P = ∫ z, (m + Real.sqrt v * z) ^ 4 ∂(gaussianReal 0 1) := by
    rw [← integral_map (μ := P) (φ := ξ) (f := fun x : ℝ ↦ x ^ 4) hξ.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable, hmap,
      integral_map (by fun_prop)
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable]
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt v.2
  have hle : ∀ z : ℝ, (m + Real.sqrt v * z) ^ 4 ≤ 8 * m ^ 4 + 8 * (v : ℝ) ^ 2 * z ^ 4 := by
    intro z
    have e : (v : ℝ) ^ 2 * z ^ 4 = (Real.sqrt v * z) ^ 4 := by
      rw [mul_pow, show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring, hsq]
    rw [mul_assoc, e]
    nlinarith [sq_nonneg (m - Real.sqrt v * z), sq_nonneg (m + Real.sqrt v * z),
      sq_nonneg (m ^ 2 - (Real.sqrt v * z) ^ 2),
      sq_nonneg ((m - Real.sqrt v * z) ^ 2), sq_nonneg ((m + Real.sqrt v * z) ^ 2),
      mul_nonneg (sq_nonneg (m - Real.sqrt v * z)) (sq_nonneg (m + Real.sqrt v * z))]
  have hb : ∫ z, (m + Real.sqrt v * z) ^ 4 ∂(gaussianReal 0 1) ≤
      8 * m ^ 4 + 8 * (v : ℝ) ^ 2 * K := by
    calc ∫ z, (m + Real.sqrt v * z) ^ 4 ∂(gaussianReal 0 1)
        ≤ ∫ z, (8 * m ^ 4 + 8 * (v : ℝ) ^ 2 * z ^ 4) ∂(gaussianReal 0 1) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ by positivity)
            ((integrable_const _).add (hi4.const_mul _)) (Filter.Eventually.of_forall hle)
      _ = 8 * m ^ 4 + 8 * (v : ℝ) ^ 2 * K := by
          rw [integral_add (integrable_const _) (hi4.const_mul _),
            integral_const_mul (8 * (v : ℝ) ^ 2), integral_const]
          simp [hK]
  have hE : ∫ ω, ξ ω ^ 2 ∂P = m ^ 2 + v := by rw [hv']; ring
  rw [h4, hE]
  refine hb.trans ?_
  have hv0 : (0 : ℝ) ≤ v := v.2
  have h1 : m ^ 4 ≤ (m ^ 2 + v) ^ 2 := by nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) hv0]
  have h2 : (v : ℝ) ^ 2 ≤ (m ^ 2 + v) ^ 2 := by
    nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) hv0, sq_nonneg (m ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hK0]

/-- **A process with Gaussian increments whose variances are Lipschitz has a continuous version**:
let `X` be a real process with Gaussian increments such that for every `T` there is a constant `C`
with `E[(X_t - X_s)²] ≤ C (t - s)` for `0 ≤ s ≤ t ≤ T`. Then there is a jointly measurable process
`Y` with every path continuous and `Y_t = X_t` almost surely for every `t`. This is Kolmogorov's
continuity theorem (Øksendal, Theorem 2.2.3) with `α = 4` and `β = 1`. -/
theorem exists_continuous_version_of_hasGaussianLaw_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, AEMeasurable (X t) P)
    (hXG : ∀ s t, s ≤ t → HasGaussianLaw (fun ω ↦ X t ω - X s ω) P)
    (hX : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C * ((t : ℝ) - s)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  set K : ℝ := 8 * (1 + ∫ z, z ^ 4 ∂(gaussianReal 0 1)) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∫ z, z ^ 4 ∂(gaussianReal 0 1) := integral_nonneg fun z ↦ by positivity
    positivity
  -- the fourth moment of an increment, for `s ≤ t ≤ T`
  have hmom : ∀ (T : ℝ≥0) (C : ℝ), (∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C * ((t : ℝ) - s)) → ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ (4 : ℝ) ∂P ≤
        ENNReal.ofReal ((K * C ^ 2 + 1) * |(t : ℝ) - s| ^ (1 + 1 : ℝ)) := by
    intro T C hC s t hst ht
    have hG := hXG s t hst
    have hi : Integrable (fun ω ↦ (X t ω - X s ω) ^ 4) P := by
      have h : MemLp (fun ω ↦ X t ω - X s ω) ((4 : ℕ) : ℝ≥0∞) P := hG.memLp (by norm_num)
      refine (integrable_norm_iff (by fun_prop)).1 (h.integrable_norm_pow'.congr ?_)
      exact Filter.Eventually.of_forall fun x ↦ by simp [norm_pow]
    have e : ∀ ω, ‖X t ω - X s ω‖ₑ ^ (4 : ℝ) = ENNReal.ofReal ((X t ω - X s ω) ^ 4) := by
      intro ω
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Even.pow_abs (by decide)]
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun ω ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
    have h2 := hC s t hst ht
    have h20 : 0 ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂P := integral_nonneg fun ω ↦ by positivity
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    calc ∫ ω, (X t ω - X s ω) ^ 4 ∂P
        ≤ K * (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ 2 := integral_pow_four_le_of_hasGaussianLaw hG
      _ ≤ K * (C * ((t : ℝ) - s)) ^ 2 := by gcongr
      _ ≤ (K * C ^ 2 + 1) * ((t : ℝ) - s) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - s)]
  -- measurable values, and Kolmogorov's theorem
  have hmk : ∀ t, (hXm t).mk (X t) =ᵐ[P] X t := fun t ↦ (hXm t).ae_eq_mk.symm
  have hkol : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖(hXm t).mk (X t) ω - (hXm s).mk (X s) ω‖ₑ ^ α ∂P ≤
          ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β)) := by
    intro T _
    obtain ⟨C, hC⟩ := hX T
    refine ⟨4, 1, K * C ^ 2 + 1, by norm_num, by norm_num, by positivity, fun s t hs ht ↦ ?_⟩
    have hcongr : ∫⁻ ω, ‖(hXm t).mk (X t) ω - (hXm s).mk (X s) ω‖ₑ ^ (4 : ℝ) ∂P =
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ (4 : ℝ) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hmk t, hmk s] with ω h1 h2
      rw [h1, h2]
    rw [hcongr]
    rcases le_total s t with hst | hst
    · exact hmom T C hC s t hst ht
    · have h := hmom T C hC t s hst hs
      rw [abs_sub_comm] at h
      refine le_trans (le_of_eq ?_) h
      refine lintegral_congr fun ω ↦ ?_
      rw [← enorm_neg, neg_sub]
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    exists_continuous_version_real (fun t ↦ (hXm t).measurable_mk) hkol
  exact ⟨Y, measurable_uncurry_of_continuous_of_measurable (fun ω ↦ hYc ω) hYm, hYc,
    fun t ↦ (hYX t).trans (hmk t)⟩

end AnalysisBase.Stochastic
