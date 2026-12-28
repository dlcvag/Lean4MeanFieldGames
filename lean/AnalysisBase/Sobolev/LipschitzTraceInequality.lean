/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceChart
import AnalysisBase.Spec.Sobolev.LipschitzTrace

/-!
# The trace inequality for `C¹` functions on a bounded Lipschitz domain

For a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary and `1 ≤ p < ⊤` there is a constant `C`
with `∫_{∂Ω} |F|^p dH^n ≤ C ∫_Ω (|F|^p + |DF|^p)` for every `F` of class `C¹` on `ℝ^(n+1)`
(Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1, Step 3; Evans and Gariepy,
*Measure Theory and Fine Properties of Functions*, revised ed., §4.3, Theorem 4.6, proof, Step 3).

The frontier is compact and covered by finitely many half chart balls `B(x, r_x / 2)`. With a
smooth `η_x` equal to `1` on `B(x, r_x / 2)` and supported in `B(x, r_x)`,
`∫_{∂Ω} |F|^p ≤ ∑_x ∫_{∂Ω} |η_x F|^p`, and each term is bounded by the chart estimate
`exists_lintegral_frontier_le_of_fits` and the product rule.

## Main results

* `exists_lintegral_frontier_le`: the trace inequality, for the unnormalized `μH[n]`.
* `hausdorffMeasure_frontier_lt_top`, `isFiniteMeasure_boundaryMeasure`: `H^n(∂Ω) < ⊤`.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ}

/-- The Sobolev density of a product with a bounded smooth function. -/
theorem sobolevDensity_mul_le {η F : Ambient (n + 1) → ℝ} (hη : ContDiff ℝ 1 η)
    (hF : ContDiff ℝ 1 F) {M : ℝ} (hηM : ∀ z, |η z| ≤ M) (hDM : ∀ z, ‖fderiv ℝ η z‖ ≤ M)
    {p : ℝ} (hp : 1 ≤ p) (z : Ambient (n + 1)) :
    sobolevDensity (fun w => η w * F w) p z ≤
      (1 + 2 ^ (p - 1)) * ‖M‖ₑ ^ p * sobolevDensity F p z := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hM : 0 ≤ M := (abs_nonneg _).trans (hηM z)
  have hd : fderiv ℝ (fun w => η w * F w) z = η z • fderiv ℝ F z + F z • fderiv ℝ η z :=
    fderiv_mul (hη.differentiable one_ne_zero z) (hF.differentiable one_ne_zero z)
  have hη' : ‖η z‖ ≤ ‖M‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hM] using hηM z
  have hDη' : ‖fderiv ℝ η z‖ ≤ ‖M‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hM] using hDM z
  have h1 : ‖η z * F z‖ₑ ≤ ‖M‖ₑ * ‖F z‖ₑ := by
    rw [enorm_mul]
    exact mul_le_mul_left (enorm_le_enorm_of_norm_le hη') _
  have h2 : ‖fderiv ℝ (fun w => η w * F w) z‖ₑ ≤
      ‖M‖ₑ * ‖F z‖ₑ + ‖M‖ₑ * ‖fderiv ℝ F z‖ₑ := by
    rw [hd]
    refine (enorm_add_le _ _).trans ?_
    rw [enorm_smul, enorm_smul, add_comm]
    refine add_le_add ?_ (mul_le_mul_left (enorm_le_enorm_of_norm_le hη') _)
    rw [mul_comm]
    exact mul_le_mul_left (enorm_le_enorm_of_norm_le hDη') _
  have h2' : ‖fderiv ℝ (fun w => η w * F w) z‖ₑ ^ p ≤
      2 ^ (p - 1) * (‖M‖ₑ ^ p * (‖F z‖ₑ ^ p + ‖fderiv ℝ F z‖ₑ ^ p)) := by
    refine (ENNReal.rpow_le_rpow h2 hp0).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0]
    ring
  calc sobolevDensity (fun w => η w * F w) p z
      = ‖η z * F z‖ₑ ^ p + ‖fderiv ℝ (fun w => η w * F w) z‖ₑ ^ p := rfl
    _ ≤ ‖M‖ₑ ^ p * ‖F z‖ₑ ^ p +
          2 ^ (p - 1) * (‖M‖ₑ ^ p * (‖F z‖ₑ ^ p + ‖fderiv ℝ F z‖ₑ ^ p)) := by
        refine add_le_add ?_ h2'
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact ENNReal.rpow_le_rpow h1 hp0
    _ ≤ ‖M‖ₑ ^ p * (‖F z‖ₑ ^ p + ‖fderiv ℝ F z‖ₑ ^ p) +
          2 ^ (p - 1) * (‖M‖ₑ ^ p * (‖F z‖ₑ ^ p + ‖fderiv ℝ F z‖ₑ ^ p)) :=
        add_le_add_left (mul_le_mul_right le_self_add _) _
    _ = (1 + 2 ^ (p - 1)) * ‖M‖ₑ ^ p * sobolevDensity F p z := by
        rw [sobolevDensity]
        ring

/-- **The trace inequality for `C¹` functions** (Evans, §5.5, Theorem 1, Step 3): on a bounded
open set with Lipschitz boundary, for `1 ≤ p`, there is a finite `C` with
`∫_{∂Ω} |F|^p dμH[n] ≤ C ∫_Ω (|F|^p + |DF|^p)` for every `F` of class `C¹`. -/
theorem exists_lintegral_frontier_le {Ω : Set (Ambient (n + 1))} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Ambient (n + 1) → ℝ, ContDiff ℝ 1 F →
      ∫⁻ z in frontier Ω, ‖F z‖ₑ ^ p ∂μH[(n : ℝ)] ≤ C * ∫⁻ z in Ω, sobolevDensity F p z := by
  classical
  have hp0 : 0 < p := by linarith
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose c hc using fun x : frontier Ω => hΩ x x.2
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : frontier Ω => ball (x : Ambient (n + 1)) ((c x).radius / 2)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (half_pos (c ⟨y, hy⟩).radius_pos)⟩)
  -- Cut-offs and chart constants.
  have hcut : ∀ x : frontier Ω, ∃ η : Ambient (n + 1) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ ball (x : Ambient (n + 1)) (c x).radius ∧
      ∀ y ∈ closedBall (x : Ambient (n + 1)) ((c x).radius / 2), η y = 1 :=
    fun x => exists_smooth_one_on isClosed_closedBall isOpen_ball isBounded_ball
      (closedBall_subset_ball (half_lt_self (c x).radius_pos))
  choose η hηs hηc hηt hη1 using hcut
  have hbd : ∀ x : frontier Ω, ∃ M : ℝ, (∀ z, |η x z| ≤ M) ∧ ∀ z, ‖fderiv ℝ (η x) z‖ ≤ M := by
    intro x
    obtain ⟨M1, hM1⟩ := (hηs x).continuous.bounded_above_of_compact_support (hηc x)
    obtain ⟨M2, hM2⟩ := ((hηs x).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hηc x).fderiv (𝕜 := ℝ))
    refine ⟨max M1 M2, fun z => ?_, fun z => (hM2 z).trans (le_max_right _ _)⟩
    have := hM1 z
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose M hMη hMD using hbd
  have hloc := fun x : frontier Ω => exists_lintegral_frontier_le_of_fits hΩo (hc x) hp
  choose C hCtop hC using hloc
  refine ⟨∑ x ∈ t, C x * ((1 + 2 ^ (p - 1)) * ‖M x‖ₑ ^ p),
    ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (hCtop x)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top⟩)
        (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)), fun F hF => ?_⟩
  have hηF : ∀ x : frontier Ω, ContDiff ℝ 1 fun w => η x w * F w :=
    fun x => ((hηs x).of_le (by simp)).mul hF
  -- Pointwise on the frontier, `|F|^p ≤ ∑ |η_x F|^p`.
  have hpt : ∀ z ∈ frontier Ω, ‖F z‖ₑ ^ p ≤ ∑ x ∈ t, ‖η x z * F z‖ₑ ^ p := by
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
    have : η x z = 1 := hη1 x z (ball_subset_closedBall hzx)
    calc ‖F z‖ₑ ^ p = ‖η x z * F z‖ₑ ^ p := by rw [this, one_mul]
      _ ≤ _ := Finset.single_le_sum (f := fun x => ‖η x z * F z‖ₑ ^ p) (fun _ _ => zero_le) hxt
  calc ∫⁻ z in frontier Ω, ‖F z‖ₑ ^ p ∂μH[(n : ℝ)]
      ≤ ∫⁻ z in frontier Ω, ∑ x ∈ t, ‖η x z * F z‖ₑ ^ p ∂μH[(n : ℝ)] :=
        setLIntegral_mono' isClosed_frontier.measurableSet hpt
    _ = ∑ x ∈ t, ∫⁻ z in frontier Ω, ‖η x z * F z‖ₑ ^ p ∂μH[(n : ℝ)] :=
        lintegral_finset_sum _ fun x _ => (hηF x).continuous.measurable.enorm.pow_const p
    _ ≤ ∑ x ∈ t, C x * ∫⁻ z in Ω, sobolevDensity (fun w => η x w * F w) p z :=
        Finset.sum_le_sum fun x _ => hC x _ (hηF x)
          ((tsupport_mul_subset_left).trans (hηt x))
    _ ≤ ∑ x ∈ t, C x * ∫⁻ z in Ω, (1 + 2 ^ (p - 1)) * ‖M x‖ₑ ^ p * sobolevDensity F p z :=
        Finset.sum_le_sum fun x _ => mul_le_mul_right (lintegral_mono fun z =>
          sobolevDensity_mul_le ((hηs x).of_le (by simp)) hF (hMη x) (hMD x) hp z) _
    _ = (∑ x ∈ t, C x * ((1 + 2 ^ (p - 1)) * ‖M x‖ₑ ^ p)) * ∫⁻ z in Ω, sobolevDensity F p z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
          ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top⟩)
          (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top))]
        ring

/-- **`H^n(∂Ω) < ⊤`** for a bounded open set with Lipschitz boundary: apply the trace inequality
to a smooth function equal to `1` near `closure Ω`. -/
theorem hausdorffMeasure_frontier_lt_top {Ω : Set (Ambient (n + 1))} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : HasLipschitzBoundary Ω) :
    μH[(n : ℝ)] (frontier Ω) < ⊤ := by
  obtain ⟨C, hC, hle⟩ := exists_lintegral_frontier_le hΩo hb hΩ le_rfl
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall 0
  obtain ⟨η, hηs, hηc, -, hη1⟩ := exists_smooth_one_on (isClosed_closure (s := Ω))
    (isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R + 1)) isBounded_ball
    (hR.trans (closedBall_subset_ball (by linarith)))
  have h := hle η (hηs.of_le (by simp))
  have hfr : ∫⁻ z in frontier Ω, ‖η z‖ₑ ^ (1 : ℝ) ∂μH[(n : ℝ)] = μH[(n : ℝ)] (frontier Ω) := by
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun z hz => ?_
    rw [hη1 z (frontier_subset_closure hz)]
    simp
  have hint : ∫⁻ z in Ω, sobolevDensity η 1 z < ⊤ := by
    obtain ⟨M1, hM1⟩ := hηs.continuous.bounded_above_of_compact_support hηc
    obtain ⟨M2, hM2⟩ := (hηs.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hηc.fderiv (𝕜 := ℝ))
    have hS : ∀ z, sobolevDensity η 1 z ≤ ENNReal.ofReal M1 + ENNReal.ofReal M2 := fun z => by
      simp only [sobolevDensity, ENNReal.rpow_one, ← ofReal_norm]
      exact add_le_add (ENNReal.ofReal_le_ofReal (hM1 z)) (ENNReal.ofReal_le_ofReal (hM2 z))
    calc ∫⁻ z in Ω, sobolevDensity η 1 z
        ≤ ∫⁻ _ in Ω, (ENNReal.ofReal M1 + ENNReal.ofReal M2) := lintegral_mono hS
      _ = (ENNReal.ofReal M1 + ENNReal.ofReal M2) * volume Ω := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩) hb.measure_lt_top
  rw [hfr] at h
  exact h.trans_lt (ENNReal.mul_lt_top hC.lt_top hint)

/-- The surface measure of a bounded open set with Lipschitz boundary is finite. -/
theorem isFiniteMeasure_boundaryMeasure {Ω : Set (Ambient (n + 1))} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : HasLipschitzBoundary Ω) :
    IsFiniteMeasure (boundaryMeasure Ω) := by
  refine ⟨?_⟩
  rw [boundaryMeasure, surfaceHausdorff, Measure.restrict_apply_univ, Measure.smul_apply,
    smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top measure_ball_lt_top.ne (by simp))
    (hausdorffMeasure_frontier_lt_top hΩo hb hΩ)

/-- Integrals for the surface measure are integrals over the frontier for `μH[n]`, times the
normalizing constant `ω_n / 2^n`. -/
theorem lintegral_boundaryMeasure (Ω : Set (Ambient (n + 1))) (f : Ambient (n + 1) → ℝ≥0∞) :
    ∫⁻ z, f z ∂boundaryMeasure Ω =
      (volume (ball (0 : Ambient n) 1) / 2 ^ n) * ∫⁻ z in frontier Ω, f z ∂μH[(n : ℝ)] := by
  rw [boundaryMeasure, surfaceHausdorff, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]

/-- The normalizing constant `ω_n / 2^n` is finite. -/
theorem surfaceConst_ne_top (n : ℕ) : volume (ball (0 : Ambient n) 1) / 2 ^ n ≠ ⊤ :=
  ENNReal.div_ne_top measure_ball_lt_top.ne (by simp)

/-- **The trace inequality for the surface measure** (Evans, §5.5, Theorem 1, Step 3). -/
theorem exists_lintegral_boundaryMeasure_le {Ω : Set (Ambient (n + 1))} (hΩo : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Ambient (n + 1) → ℝ, ContDiff ℝ 1 F →
      ∫⁻ z, ‖F z‖ₑ ^ p ∂boundaryMeasure Ω ≤ C * ∫⁻ z in Ω, sobolevDensity F p z := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_frontier_le hΩo hb hΩ hp
  refine ⟨(volume (ball (0 : Ambient n) 1) / 2 ^ n) * C,
    ENNReal.mul_ne_top (surfaceConst_ne_top n) hC, fun F hF => ?_⟩
  rw [lintegral_boundaryMeasure, mul_assoc]
  exact mul_le_mul_right (h F hF) _

end AnalysisBase.Sobolev
