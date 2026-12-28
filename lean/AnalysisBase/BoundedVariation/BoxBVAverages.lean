/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs

/-!
# The time traces of `HasBoxBV` are weak limits of smooth time averages

For `u` satisfying `HasBoxBV` and a function `χ` of class `C¹` of the space variable, the weighted
averages `∫∫ u(t,x) κ_r(t) χ(x) dx dt`, with the kernel `κ_r(t) = -d/dt ramp(t/r)` (a smooth
probability density on `[0, r]`), converge to `∫_Ω u0 χ dx` as `r → 0+`; the same at the terminal
time with the kernel on `[T - r, T]` and `uEnd`.

This is the *weak* form of "the traces are limits of time averages". The strong form, in
`L¹(Ω)` and with the indicator kernel (the box version of `HasTimeTraces` of the periodic-cylinder
library), needs the slices `t ↦ ∫ u(t,x) χ(x) dx` to be functions of bounded variation of time with
derivative the time marginal of `χ τ`, and is not proved here.

* `boxBVRamp`: the smooth ramp, `1` on `(-∞, 0]`, `0` on `[1, ∞)`.
* `HasBoxBV.initial_average_identity`, `HasBoxBV.terminal_average_identity`: the exact identities.
* `HasBoxBV.tendsto_initial_average`, `HasBoxBV.tendsto_terminal_average`: the limits.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The smooth ramp: `1` on `(-∞, 0]`, `0` on `[1, ∞)`, with values in `[0, 1]`. -/
def boxBVRamp (s : ℝ) : ℝ := 1 - Real.smoothTransition s

theorem contDiff_boxBVRamp : ContDiff ℝ 1 boxBVRamp :=
  contDiff_const.sub Real.smoothTransition.contDiff

theorem boxBVRamp_eq_one {s : ℝ} (hs : s ≤ 0) : boxBVRamp s = 1 := by
  simp [boxBVRamp, Real.smoothTransition.zero_of_nonpos hs]

theorem boxBVRamp_eq_zero {s : ℝ} (hs : 1 ≤ s) : boxBVRamp s = 0 := by
  simp [boxBVRamp, Real.smoothTransition.one_of_one_le hs]

theorem boxBVRamp_mem_Icc (s : ℝ) : boxBVRamp s ∈ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  exact ⟨by simp only [boxBVRamp]; linarith, by simp only [boxBVRamp]; linarith⟩

/-- The `t`-derivative of a product `ρ(t) χ(x)` is `ρ'(t) χ(x)`. -/
private theorem fderiv_time_mul {N : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {χ : (Fin N → ℝ) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (z : ℝ × (Fin N → ℝ)) :
    fderiv ℝ (fun w : ℝ × (Fin N → ℝ) => ρ w.1 * χ w.2) z (1, 0) = deriv ρ z.1 * χ z.2 := by
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => ρ w.1 * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have h1 : HasDerivAt (fun s => ρ s * χ z.2) (fderiv ℝ (fun w : ℝ × (Fin N → ℝ) =>
      ρ w.1 * χ w.2) z (1, 0)) z.1 := by
    have := (hφ.differentiable one_ne_zero (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s => ρ s * χ z.2) (deriv ρ z.1 * χ z.2) z.1 :=
    ((hρ.differentiable one_ne_zero z.1).hasDerivAt).mul_const _
  exact h1.unique h2

namespace HasBoxBV

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- **The initial average identity.** For `0 < r ≤ T` and `χ` of class `C¹`,
`∫∫ u (-κ_r') ...`: with `ρ_r(t) = ramp(t/r)`,
`-∫∫ u ρ_r' χ = ∫_Ω u0 χ + ∫ ρ_r χ dτ`. -/
theorem initial_average_identity (h : HasBoxBV a b T u g τ u0 uEnd uLat) {r : ℝ} (hr : 0 < r)
    (hrT : r ≤ T) {χ : (Fin N → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    -(∫ z, u z * (deriv (fun s => boxBVRamp (s / r)) z.1 * χ z.2) ∂boxCylinderMeasure a b T) =
      (∫ x, u0 x * χ x ∂boxMeasure a b) +
        ∫ᵛ z, (boxBVRamp (z.1 / r) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp (s / r)) :=
    contDiff_boxBVRamp.comp (contDiff_id.div_const r)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => boxBVRamp (w.1 / r) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have hT : boxBVRamp (T / r) = 0 := boxBVRamp_eq_zero ((one_le_div hr).2 hrT)
  have h0 : boxBVRamp (0 / r) = 1 := boxBVRamp_eq_one (by simp)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, add_zero] at e
  have hd : ∀ z : ℝ × (Fin N → ℝ),
      fderiv ℝ (fun w : ℝ × (Fin N → ℝ) => boxBVRamp (w.1 / r) * χ w.2) z (1, 0) =
        deriv (fun s => boxBVRamp (s / r)) z.1 * χ z.2 := fun z => fderiv_time_mul hρ hχ z
  simp_rw [hd] at e
  linarith

/-- **The terminal average identity.** For `0 < r ≤ T` and `χ` of class `C¹`, with
`ρ_r(t) = ramp((T - t)/r)`, `∫∫ u ρ_r' χ = ∫_Ω uEnd χ - ∫ ρ_r χ dτ`. -/
theorem terminal_average_identity (h : HasBoxBV a b T u g τ u0 uEnd uLat) {r : ℝ} (hr : 0 < r)
    (hrT : r ≤ T) {χ : (Fin N → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    (∫ z, u z * (deriv (fun s => boxBVRamp ((T - s) / r)) z.1 * χ z.2)
        ∂boxCylinderMeasure a b T) =
      (∫ x, uEnd x * χ x ∂boxMeasure a b) -
        ∫ᵛ z, (boxBVRamp ((T - z.1) / r) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((T - s) / r)) :=
    contDiff_boxBVRamp.comp ((contDiff_const.sub contDiff_id).div_const r)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => boxBVRamp ((T - w.1) / r) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have h0 : boxBVRamp (T / r) = 0 := boxBVRamp_eq_zero ((one_le_div hr).2 hrT)
  have hT : boxBVRamp ((T - T) / r) = 1 := boxBVRamp_eq_one (by simp)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, sub_zero] at e
  have hd : ∀ z : ℝ × (Fin N → ℝ),
      fderiv ℝ (fun w : ℝ × (Fin N → ℝ) => boxBVRamp ((T - w.1) / r) * χ w.2) z (1, 0) =
        deriv (fun s => boxBVRamp ((T - s) / r)) z.1 * χ z.2 := fun z =>
    fderiv_time_mul hρ hχ z
  simp_rw [hd] at e
  linarith

/-- The pairing of a ramp supported near a time face with a bounded test against `τ` tends to
zero as the ramp shrinks to the face: `τ` charges nothing on the faces. -/
theorem tendsto_ramp_pairing (h : HasBoxBV a b T u g τ u0 uEnd uLat) {χ : (Fin N → ℝ) → ℝ}
    (hχ : Continuous χ) {R : ℝ → ℝ → ℝ} (hRc : ∀ r, Continuous (R r))
    (hR : ∀ r t, |R r t| ≤ 1) (hlim : ∀ t ∈ Ioo 0 T, ∀ᶠ r in 𝓝[>] (0 : ℝ), R r t = 0) :
    Tendsto (fun r : ℝ => ∫ᵛ z, (R r z.1 * χ z.2) ∂•τ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hχ.continuousOn
  set j := τ.toJordanDecomposition with hj
  have hvar : τ.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hcyl := h.variation_compl_eq_zero
  have hP : j.posPart (boxCylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have hM : j.negPart (boxCylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have key : ∀ ν : Measure (ℝ × (Fin N → ℝ)), IsFiniteMeasure ν →
      ν (boxCylinder a b T)ᶜ = 0 →
      Tendsto (fun r : ℝ => ∫ z, R r z.1 * χ z.2 ∂ν) (𝓝[>] 0) (𝓝 0) := by
    intro ν _ hν
    have hae : ∀ᵐ z ∂ν, z ∈ boxCylinder a b T := by rw [ae_iff]; exact hν
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun r z => R r z.1 * χ z.2) (f := fun _ => (0 : ℝ)) (bound := fun _ => C ⊔ 0)
      (Eventually.of_forall fun r =>
        ((hRc r).comp continuous_fst |>.mul (hχ.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_) (integrable_const _) ?_
    · simpa using this
    · filter_upwards [hae] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |χ z.2| ≤ C ⊔ 0 := by
        have := hC z.2 (boxOpen_subset_Icc a b hz.2)
        rw [Real.norm_eq_abs] at this
        exact this.trans le_sup_left
      calc |R r z.1| * |χ z.2| ≤ 1 * (C ⊔ 0) :=
            mul_le_mul (hR r z.1) h1 (abs_nonneg _) zero_le_one
        _ = C ⊔ 0 := one_mul _
    · filter_upwards [hae] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim z.1 hz.1] with r hr
      simp [hr]
  have e : ∀ r, ∫ᵛ z, (R r z.1 * χ z.2) ∂•τ =
      (∫ z, R r z.1 * χ z.2 ∂j.posPart) - ∫ z, R r z.1 * χ z.2 ∂j.negPart := fun r =>
    integral_signed_eq_jordan τ (boxBV_integrable_variation_of_continuous a b T hcyl
      ((hRc r).comp continuous_fst |>.mul (hχ.comp continuous_snd)))
  simp_rw [e]
  have k1 := key j.posPart inferInstance hP
  have k2 := key j.negPart inferInstance hM
  simpa using k1.sub k2

/-- **The initial trace is the weak limit of smooth time averages.** -/
theorem tendsto_initial_average (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    {χ : (Fin N → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Tendsto (fun r : ℝ => -(∫ z, u z * (deriv (fun s => boxBVRamp (s / r)) z.1 * χ z.2)
        ∂boxCylinderMeasure a b T)) (𝓝[>] 0) (𝓝 (∫ x, u0 x * χ x ∂boxMeasure a b)) := by
  have hp := tendsto_ramp_pairing h hχ.continuous (R := fun r t => boxBVRamp (t / r))
    (fun r => contDiff_boxBVRamp.continuous.comp (continuous_id.div_const r))
    (fun r t => by
      have := boxBVRamp_mem_Icc (t / r)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    (fun t ht => by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
      exact boxBVRamp_eq_zero ((one_le_div hr.1).2 hr.2.le))
  have hp' := hp.const_add (∫ x, u0 x * χ x ∂boxMeasure a b)
  simp only [add_zero] at hp'
  refine hp'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr
  exact (h.initial_average_identity hr.1 hr.2.le hχ).symm

/-- **The terminal trace is the weak limit of smooth time averages.** -/
theorem tendsto_terminal_average (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    {χ : (Fin N → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Tendsto (fun r : ℝ => ∫ z, u z * (deriv (fun s => boxBVRamp ((T - s) / r)) z.1 * χ z.2)
        ∂boxCylinderMeasure a b T) (𝓝[>] 0) (𝓝 (∫ x, uEnd x * χ x ∂boxMeasure a b)) := by
  have hp := tendsto_ramp_pairing h hχ.continuous (R := fun r t => boxBVRamp ((T - t) / r))
    (fun r => contDiff_boxBVRamp.continuous.comp
      ((continuous_const.sub continuous_id).div_const r))
    (fun r t => by
      have := boxBVRamp_mem_Icc ((T - t) / r)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    (fun t ht => by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht.2)] with r hr
      exact boxBVRamp_eq_zero ((one_le_div hr.1).2 hr.2.le))
  have hp' := hp.const_sub (∫ x, uEnd x * χ x ∂boxMeasure a b)
  simp only [sub_zero] at hp'
  refine hp'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr
  exact (h.terminal_average_identity hr.1 hr.2.le hχ).symm

end HasBoxBV

end

end AnalysisBase.BoundedVariation
