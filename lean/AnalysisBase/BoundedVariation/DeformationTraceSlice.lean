/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceShear

/-!
# The slice estimate and the trace of Lemma 1.1

Temam and Strang, *Functions of bounded deformation* (1980), Lemma 1.1, in one chart. For `f`
with `∂₁ f = μ` on the region above a Lipschitz graph (`TraceData`), the weighted slice averages
`T_δ(y) = ∫ f(a y + t, y) ρ_δ'(t) dt` are Cauchy in `L¹(dy)` as `δ → 0⁺`, with
`∫ |T_δ - T_ε| dy ≤ |μ|{0 < s - a y ≤ δ}` for `ε ≤ δ` (the estimate (1.18) of the paper). The limit
is the trace `g`.

* `sliceAvg`, `sliceInt`: the slice averages.
* `TraceData.pairing_slice`: `∫ ψ(y) ∫ f(a y + t, y) χ'(t) dt dy = - ∫ ψ(y) χ(s - a y) dμ`.
* `TraceData.integral_abs_sliceInt_le`: duality turns the pairing into an `L¹` bound.
* `TraceData.integral_abs_sub_le`: the estimate (1.18).
* `TraceData.exists_trace`: the `L¹` limit; `TraceData.integral_trace_le` is the bound (1.19).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {a : E d → ℝ} {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}

/-- The slice integral `∫ f(a y + t, y) χ'(t) dt`. -/
def sliceInt (a : E d → ℝ) (f : ℝ × E d → ℝ) (χ : ℝ → ℝ) (y : E d) : ℝ :=
  ∫ t, f (a y + t, y) * deriv χ t

/-- The slice average of `f` at scale `δ`: `∫ f(a y + t, y) ρ_δ'(t) dt`. -/
def sliceAvg (a : E d → ℝ) (f : ℝ × E d → ℝ) (δ : ℝ) (y : E d) : ℝ :=
  sliceInt a f (traceRamp δ) y

/-- The strip `{0 < s - a y ≤ δ}`. -/
def aboveStrip (a : E d → ℝ) (δ : ℝ) : Set (ℝ × E d) := {p | 0 < p.1 - a p.2 ∧ p.1 - a p.2 ≤ δ}

theorem measurableSet_aboveStrip (ha : Continuous a) (δ : ℝ) : MeasurableSet (aboveStrip a δ) :=
  (measurableSet_lt measurable_const (measurable_fst.sub (ha.measurable.comp measurable_snd))).inter
    (measurableSet_le (measurable_fst.sub (ha.measurable.comp measurable_snd)) measurable_const)

theorem integrable_mul_deriv_shear (ha : Continuous a) (hf : Integrable f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B) :
    Integrable (fun p : ℝ × E d => f p * deriv χ (p.1 - a p.2)) := by
  have hc : Continuous fun p : ℝ × E d => deriv χ (p.1 - a p.2) :=
    (hχ.continuous_deriv (by simp)).comp (continuous_fst.sub (ha.comp continuous_snd))
  exact hf.mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hB _)

theorem integrable_sliceInt (ha : Continuous a) (hf : Integrable f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B) :
    Integrable (sliceInt a f χ) := by
  have := integrable_integral_slices a (integrable_mul_deriv_shear ha hf hχ hB)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp [sliceInt]

theorem ae_integrable_slice_deriv (ha : Continuous a) (hf : Integrable f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B) :
    ∀ᵐ y, Integrable (fun t => f (a y + t, y) * deriv χ t) := by
  filter_upwards [ae_integrable_slices a (integrable_mul_deriv_shear ha hf hχ hB)] with y hy
  simpa using hy

/-- Fubini for the product of a slice integral with a function of `y`. -/
theorem integral_mul_deriv_shear (ha : Continuous a) (hf : Integrable f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B) (ψ : E d → ℝ)
    (hψ : Continuous ψ) {Bψ : ℝ} (hψb : ∀ y, |ψ y| ≤ Bψ) :
    ∫ p, f p * (ψ p.2 * deriv χ (p.1 - a p.2)) = ∫ y, ψ y * sliceInt a f χ y := by
  have hF : Integrable (fun p : ℝ × E d => f p * (ψ p.2 * deriv χ (p.1 - a p.2))) := by
    have hc : Continuous fun p : ℝ × E d => ψ p.2 * deriv χ (p.1 - a p.2) :=
      (hψ.comp continuous_snd).mul
        ((hχ.continuous_deriv (by simp)).comp (continuous_fst.sub (ha.comp continuous_snd)))
    refine hf.mul_bdd hc.aestronglyMeasurable (c := Bψ * B) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hψb _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hψb 0))
  rw [integral_eq_integral_slices a hF]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sliceInt, add_sub_cancel_left]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

theorem TraceData.continuous (h : TraceData a f μ) : Continuous a :=
  h.lipschitz.choose_spec.continuous

/-- A function that vanishes outside the ball of radius `M` has slices vanishing for `‖y‖ > M`. -/
theorem TraceData.sliceInt_eq_zero (h : TraceData a f μ) {M : ℝ}
    (hM : ∀ p : ℝ × E d, M < ‖p‖ → f p = 0) (χ : ℝ → ℝ) {y : E d} (hy : M < ‖y‖) :
    sliceInt a f χ y = 0 := by
  unfold sliceInt
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  have : M < ‖((a y + t, y) : ℝ × E d)‖ :=
    hy.trans_le (by rw [Prod.norm_def]; exact le_max_right _ _)
  simp [hM _ this]

/-- **The pairing of a slice integral with a test function.**
`∫ ψ(y) ∫ f(a y + t, y) χ'(t) dt dy = - ∫ ψ(y) χ(s - a y) dμ`, for `ψ` smooth with compact support
and `χ` smooth, zero on `(-∞, c]` and on `[C₁, ∞)`. -/
theorem TraceData.pairing_slice (h : TraceData a f μ) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {c C₁ B : ℝ} (hc : 0 < c)
    (hχ0 : ∀ t, t ≤ c → χ t = 0) (hχ1 : ∀ t, C₁ ≤ t → χ t = 0) (hψb : ∀ y, |ψ y| ≤ B)
    (hχb : ∀ t, |χ t| ≤ B) (hχ'b : ∀ t, |deriv χ t| ≤ B) :
    ∫ y, ψ y * sliceInt a f χ y = - jordanIntegral μ (fun p => ψ p.2 * χ (p.1 - a p.2)) := by
  obtain ⟨C, hC⟩ := h.lipschitz
  obtain ⟨R, hR0, hR⟩ := hψc.exists_pos_le_norm
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × E d => ψ p.2) := hψ.comp contDiff_snd
  have hΦ' : ∀ p : ℝ × E d, fderiv ℝ (fun q : ℝ × E d => ψ q.2) p (1, 0) = 0 := fun p => by
    have : HasFDerivAt (fun q : ℝ × E d => ψ q.2)
        ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) p :=
      ((hψ.differentiable (by simp)) _).hasFDerivAt.comp p hasFDerivAt_snd
    rw [this.fderiv]; simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hχb 0)
  have key := h.ibp_shear (Φ := fun p : ℝ × E d => ψ p.2) hΦ hχ (c := c) (B := B)
    (M := |a 0| + C * R + c / 2 + C₁ + R) hc hχ0 (fun p => hψb _)
    (fun p => by rw [hΦ' p]; simpa using hB0) hχb hχ'b ?_
  · rw [← integral_mul_deriv_shear h.continuous h.integrable hχ hχ'b ψ hψ.continuous hψb]
    simp only [hΦ', zero_mul, zero_add] at key
    exact key
  · intro p hp b hb
    by_contra hne
    have h1 : ψ p.2 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : χ (p.1 - b p.2) ≠ 0 := right_ne_zero_of_mul hne
    have h3 : ‖p.2‖ < R := by
      by_contra hn; exact h1 (hR _ (not_lt.1 hn))
    have h4 : p.1 - b p.2 < C₁ := by
      by_contra hn; exact h2 (hχ1 _ (not_lt.1 hn))
    have h5 : c < p.1 - b p.2 := by
      by_contra hn; exact h2 (hχ0 _ (not_lt.1 hn))
    have h6 : |a p.2 - a 0| ≤ C * R := by
      have := hC.dist_le_mul p.2 0
      rw [Real.dist_eq, dist_zero_right] at this
      exact this.trans (mul_le_mul_of_nonneg_left h3.le C.2)
    have h7 := abs_le.1 h6
    have h8 := abs_le.1 (hb p.2)
    have h9 : |a 0| ≥ -a 0 := neg_le_abs _
    have h10 : a 0 ≤ |a 0| := le_abs_self _
    have hCR : 0 ≤ (C : ℝ) * R := by positivity
    have hp1 : ‖p.1‖ ≤ |a 0| + C * R + c / 2 + C₁ := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have : ‖p‖ ≤ |a 0| + C * R + c / 2 + C₁ + R := by
      rw [Prod.norm_def]
      exact max_le (by linarith) (by linarith)
    exact absurd hp (not_lt.2 this)

/-- **The `L¹` bound of a slice integral by the variation of the measure on the strip.** If `χ`
is smooth, zero on `(-∞, c]` and on `[C₁, ∞)`, and `|χ| ≤ B₁`, then
`∫ |∫ f(a y + t, y) χ'(t) dt| dy ≤ B₁ |μ|{0 < s - a y ≤ C₁}`. -/
theorem TraceData.integral_abs_sliceInt_le (h : TraceData a f μ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {c C₁ B₁ B' : ℝ} (hc : 0 < c) (hχ0 : ∀ t, t ≤ c → χ t = 0)
    (hχ1 : ∀ t, C₁ ≤ t → χ t = 0) (hχb : ∀ t, |χ t| ≤ B₁) (hχ'b : ∀ t, |deriv χ t| ≤ B') :
    ∫ y, |sliceInt a f χ y| ≤ B₁ * μ.variation.real (aboveStrip a C₁) := by
  have ha := h.continuous
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans (hχb 0)
  obtain ⟨M, hM⟩ := h.bounded
  have hw : Integrable (sliceInt a f χ) := integrable_sliceInt ha h.integrable hχ hχ'b
  obtain ⟨ψ, hψs, hψc, hψb, hlim⟩ := exists_smooth_dual_real hw (R := M)
    (fun y hy => h.sliceInt_eq_zero hM χ hy)
  haveI := isFiniteMeasure_variation_signed μ
  have hbd : ∀ m, ∫ y, sliceInt a f χ y * ψ m y ≤ B₁ * μ.variation.real (aboveStrip a C₁) := by
    intro m
    have hp := h.pairing_slice (hψs m) (hψc m) hχ (c := c) (C₁ := C₁)
      (B := max 1 (max B₁ B')) hc hχ0 hχ1 (fun y => (hψb m y).trans (le_max_left _ _))
      (fun t => (hχb t).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun t => (hχ'b t).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hcont : Continuous fun p : ℝ × E d => ψ m p.2 * χ (p.1 - a p.2) :=
      ((hψs m).continuous.comp continuous_snd).mul
        (hχ.continuous.comp (continuous_fst.sub (ha.comp continuous_snd)))
    have hint : ∀ ν : Measure (ℝ × E d), IsFiniteMeasure ν →
        Integrable (fun p : ℝ × E d => ψ m p.2 * χ (p.1 - a p.2)) ν := by
      intro ν _
      refine (integrable_const B₁).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |ψ m p.2| * |χ (p.1 - a p.2)| ≤ 1 * B₁ :=
            mul_le_mul (hψb m _) (hχb _) (abs_nonneg _) zero_le_one
        _ = B₁ := one_mul _
    have hj := abs_jordanIntegral_le_variation_of_support (measurableSet_aboveGraph ha)
      (measurableSet_aboveStrip ha C₁) h.carried (hint _ inferInstance) (hint _ inferInstance)
      (C := B₁) (ζ := fun p : ℝ × E d => ψ m p.2 * χ (p.1 - a p.2)) fun z hz => by
        by_cases hzS : z ∈ aboveStrip a C₁
        · rw [indicator_of_mem hzS, abs_mul]
          calc |ψ m z.2| * |χ (z.1 - a z.2)| ≤ 1 * B₁ :=
                mul_le_mul (hψb m _) (hχb _) (abs_nonneg _) zero_le_one
            _ = B₁ := one_mul _
        · rw [indicator_of_notMem hzS]
          have : C₁ ≤ z.1 - a z.2 := by
            by_contra hn
            exact hzS ⟨sub_pos.2 hz, (not_le.1 hn).le⟩
          simp [hχ1 _ this]
    calc ∫ y, sliceInt a f χ y * ψ m y = ∫ y, ψ m y * sliceInt a f χ y := by
          simp_rw [mul_comm]
      _ = - jordanIntegral μ (fun p => ψ m p.2 * χ (p.1 - a p.2)) := hp
      _ ≤ |jordanIntegral μ (fun p => ψ m p.2 * χ (p.1 - a p.2))| := by
          rw [← abs_neg]; exact le_abs_self _
      _ ≤ _ := hj
  exact le_of_tendsto' hlim hbd

/-- The ramp kernel bound `C₀`. -/
def traceConst : ℝ := exists_bound_deriv_traceRamp.choose

theorem traceConst_nonneg : 0 ≤ traceConst := exists_bound_deriv_traceRamp.choose_spec.1

theorem abs_deriv_traceRamp_le {δ : ℝ} (t : ℝ) (hδ : 0 < δ) :
    |deriv (traceRamp δ) t| ≤ traceConst / δ :=
  exists_bound_deriv_traceRamp.choose_spec.2 δ t hδ

/-- **The estimate (1.18) of Temam and Strang.** For `0 < ε ≤ δ`,
`∫ |T_δ - T_ε| dy ≤ |μ|{0 < s - a y ≤ δ}`. -/
theorem TraceData.integral_abs_sub_le (h : TraceData a f μ) {ε δ : ℝ} (hε : 0 < ε)
    (hεδ : ε ≤ δ) :
    ∫ y, |sliceAvg a f δ y - sliceAvg a f ε y| ≤ μ.variation.real (aboveStrip a δ) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  set χ : ℝ → ℝ := fun t => traceRamp δ t - traceRamp ε t with hχdef
  have hχ : ContDiff ℝ ∞ χ := contDiff_traceRamp.sub contDiff_traceRamp
  have hderiv : ∀ t, deriv χ t = deriv (traceRamp δ) t - deriv (traceRamp ε) t := fun t =>
    deriv_sub ((contDiff_traceRamp.differentiable (by simp)) t)
      ((contDiff_traceRamp.differentiable (by simp)) t)
  have hχ'b : ∀ t, |deriv χ t| ≤ traceConst / δ + traceConst / ε := fun t => by
    rw [hderiv]
    exact (abs_sub _ _).trans (add_le_add (abs_deriv_traceRamp_le t hδ)
      (abs_deriv_traceRamp_le t hε))
  have hχb : ∀ t, |χ t| ≤ 1 := fun t => by
    rw [abs_le]
    have := traceRamp_nonneg δ t; have := traceRamp_nonneg ε t
    have := traceRamp_le_one δ t; have := traceRamp_le_one ε t
    constructor <;> simp only [hχdef] <;> linarith
  have hbound := h.integral_abs_sliceInt_le hχ (c := ε / 2) (C₁ := δ) (B₁ := 1)
    (by positivity) (fun t ht => by
      simp only [hχdef]
      rw [traceRamp_of_le hδ (by linarith), traceRamp_of_le hε ht]; ring)
    (fun t ht => by
      simp only [hχdef]
      rw [traceRamp_of_ge hδ ht, traceRamp_of_ge hε (hεδ.trans ht)]; ring) hχb hχ'b
  rw [one_mul] at hbound
  have hi1 := ae_integrable_slice_deriv h.continuous h.integrable (contDiff_traceRamp (δ := δ))
    (fun t => abs_deriv_traceRamp_le t hδ)
  have hi2 := ae_integrable_slice_deriv h.continuous h.integrable (contDiff_traceRamp (δ := ε))
    (fun t => abs_deriv_traceRamp_le t hε)
  refine le_of_eq_of_le (integral_congr_ae ?_) hbound
  filter_upwards [hi1, hi2] with y h1 h2
  simp only [sliceAvg, sliceInt, hderiv, mul_sub]
  rw [integral_sub h1 h2]

end

end AnalysisBase.BoundedVariation
