/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualityConstruction
import AnalysisBase.Lp.DualitySaturation

/-!
# Duality of Lp on finite measure spaces

Every continuous linear functional on real Lp, for 1 < p < ∞ and a finite measure,
is integration against an Lq function of the same norm. The proof combines Radon–Nikodym
construction, bounded simple approximation, saturation, and Mathlib's continuous Lp pairing.

Source: `LpSpaces/LpSpaces/LpDuality*.lean` (Diogo Gomes, Apache 2.0) and
`StationaryMFG/Periodic/LpDuality*.lean` (Diogo Gomes, Apache 2.0). This file is modified from it
(refactored onto Mathlib). Source commit: `LpSpaces` commits `4bdceb6`, `cfb69d2`, `32f41af` and
`6f5670a` (all 2026-04-26) for the `LpDuality*.lean` files, and `StationaryMFG` commit `e191c98`
(2026-05-10) for `Periodic/LpDuality.lean`. See `NOTICE.md`.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- Extend an integrable representer's identity from simple functions to bounded Lp functions. -/
private theorem eq_integral_of_bounded_simple
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (φ : Lp ℝ p μ →L[ℝ] ℝ) (g : α → ℝ) (hg : Integrable g μ)
    (hsimple : ∀ s : Lp.simpleFunc ℝ p μ,
      φ (s : Lp ℝ p μ) = ∫ x, (s : Lp ℝ p μ) x * g x ∂μ)
    (h : Lp ℝ p μ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ M) :
    φ h = ∫ x, h x * g x ∂μ := by
  have hmeas : Measurable (h : α → ℝ) := (Lp.stronglyMeasurable h).measurable
  have hzero : (0 : ℝ) ∈ Metric.closedBall 0 M := by simpa using hM
  let s : ℕ → SimpleFunc α ℝ :=
    SimpleFunc.approxOn h hmeas (Metric.closedBall 0 M) 0 hzero
  have hs_bound (n : ℕ) (x : α) : ‖s n x‖ ≤ M := by
    have := SimpleFunc.approxOn_mem hmeas hzero n x
    simpa only [Metric.mem_closedBall, dist_zero_right] using this
  have hs_mem (n : ℕ) : MemLp (s n) p μ :=
    SimpleFunc.memLp_approxOn hmeas (Lp.memLp h) hzero MemLp.zero n
  have hclosure : ∀ᵐ x ∂μ, h x ∈ closure (Metric.closedBall 0 M) := by
    filter_upwards [hbound] with x hx
    exact subset_closure (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hs_pointwise : ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (h x)) := by
    filter_upwards [hclosure] with x hx
    exact SimpleFunc.tendsto_approxOn hmeas hzero hx
  have hs_norm : Tendsto (fun n => eLpNorm (⇑(s n) - (h : α → ℝ)) p μ)
      atTop (𝓝 0) := by
    apply SimpleFunc.tendsto_approxOn_Lp_eLpNorm hmeas hzero hp_top hclosure
    simpa only [sub_zero, MemLp] using Lp.memLp h
  have hs_Lp : Tendsto (fun n => (hs_mem n).toLp (s n)) atTop (𝓝 h) := by
    have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => (s n : α → ℝ)) hs_mem (h : α → ℝ) (Lp.memLp h)).2 hs_norm
    simpa only [Lp.toLp_coeFn] using hlim
  have hs_phi : Tendsto (fun n => φ ((hs_mem n).toLp (s n))) atTop (𝓝 (φ h)) :=
    (φ.continuous.tendsto h).comp hs_Lp
  have hs_integral : Tendsto (fun n => ∫ x, s n x * g x ∂μ)
      atTop (𝓝 (∫ x, h x * g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => M * ‖g x‖)
    · intro n
      exact (s n).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · exact hg.norm.const_mul M
    · intro n
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hs_bound n x) (norm_nonneg _)
    · filter_upwards [hs_pointwise] with x hx
      exact hx.mul_const (g x)
  have hs_eq (n : ℕ) : φ ((hs_mem n).toLp (s n)) = ∫ x, s n x * g x ∂μ := by
    have hsimple_n := hsimple (SimpleFunc.toLp (s n) (hs_mem n))
    rw [Lp.simpleFunc.toLp_eq_toLp] at hsimple_n
    rw [hsimple_n]
    exact integral_congr_ae ((MemLp.coeFn_toLp (hs_mem n)).mul ae_eq_rfl)
  exact tendsto_nhds_unique hs_phi (hs_integral.congr (fun n => (hs_eq n).symm))

/-- Hölder's inequality bounds the norm of the functional induced by an Lq function. -/
private theorem norm_lpPairing_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : Lp ℝ q μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have hb := L1.norm_integral_le ((ContinuousLinearMap.mul ℝ ℝ).holder 1 g f)
  rw [L1.integral_eq' ℝ] at hb
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).holder 1 g f‖ := hb
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖g‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖g‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    _ = ‖g‖ * ‖f‖ := by rw [one_mul]

/-- **Riesz representation for `Lᵖ`** on a finite measure space, for `1 < p < ∞`: every continuous
linear functional is integration against a function in the conjugate space, with the same norm. -/
theorem exists_representer_of_finiteMeasure {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ = ‖φ‖ ∧ ∀ f : Lp ℝ p μ, φ f = ∫ x, g x * f x ∂μ := by
  obtain ⟨g, hg, hsimple⟩ := exists_integrable_representer_simple hp_top φ
  have hbounded (h : Lp ℝ p μ) (M : ℝ) (hbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ M) :
      φ h = ∫ x, h x * g x ∂μ := by
    apply eq_integral_of_bounded_simple hp_top φ g hg hsimple h |M| (abs_nonneg M)
    exact hbound.mono fun x hx => hx.trans (le_abs_self M)
  obtain ⟨hgq, hgnorm⟩ :=
    representer_memLp_and_norm_le (q := q) hp hp_top φ g hg.aestronglyMeasurable hbounded
  let gq : Lp ℝ q μ := hgq.toLp g
  let ψ : Lp ℝ p μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p gq
  have hφψ : φ = ψ := by
    apply DFunLike.ext'
    apply (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) hp_top).equalizer
      φ.continuous ψ.continuous
    funext s
    change φ (s : Lp ℝ p μ) = ψ (s : Lp ℝ p μ)
    rw [hsimple]
    dsimp only [ψ]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hgq.coeFn_toLp] with x hx
    change (s : Lp ℝ p μ) x * g x = gq x * (s : Lp ℝ p μ) x
    rw [show gq x = g x from hx, mul_comm]
  refine ⟨gq, le_antisymm ?_ ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hgq.coeFn_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg φ) hgnorm
  · rw [hφψ]
    exact norm_lpPairing_le gq
  · intro f
    rw [hφψ]
    exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral gq f

end AnalysisBase.Lp
