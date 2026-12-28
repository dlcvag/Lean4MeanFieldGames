/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceLine

/-!
# The primitive along `α` of a vertical slice kernel

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1: the trace of
`⟨α, u⟩` is defined by vertical slices for every `α`, while Lemma 1.1 slices along `α`. To compare
the two, the vertical slice average `y ↦ ∫ f(a y + t, y) ρ_δ'(t) dt` is written as the pairing of
`f` with `Θ(s, y) = ψ(y) ρ_δ'(s - a y)`. This module builds the primitive of `Θ` along `α`,
`Φ_T(p) = - ∫₀ᵀ Θ(p + r α) dr`, a continuous function with compact support whose derivative along
`α` is `Θ - Θ(· + Tα)` (`hasDerivAt_vertPrim`), so that `TraceDataDir.green_lineDeriv` applies to
it.

* `vertTest a δ ψ`: `Θ`.
* `vertPrim a α δ ψ T`: `Φ_T`.
* `abs_vertPrim_le`: `|Φ_T| ≤ B C₀ / (α₀ - C |α'|)` when `|ψ| ≤ B`.
* `vertPrim_eq_zero_of_lt`: `Φ_T` vanishes above the strip
  `{0 < s - a y ≤ δ}`.
* `vertTest_translate_eq_zero`: for `T` large, `Θ(p + Tα) = 0` on the region above the graph.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ}

/-- The vertical slice test function `Θ(s, y) = ψ(y) ρ_δ'(s - a y)`. -/
def vertTest (a : E d → ℝ) (δ : ℝ) (ψ : E d → ℝ) (q : ℝ × E d) : ℝ :=
  ψ q.2 * deriv (traceRamp δ) (q.1 - a q.2)

/-- The primitive along `α` of `Θ`: `Φ_T(p) = - ∫₀ᵀ Θ(p + r α) dr`. -/
def vertPrim (a : E d → ℝ) (α : ℝ × E d) (δ : ℝ) (ψ : E d → ℝ) (T : ℝ) (p : ℝ × E d) : ℝ :=
  -∫ r in (0 : ℝ)..T, vertTest a δ ψ (p + r • α)

theorem continuous_deriv_traceRamp (δ : ℝ) : Continuous (deriv (traceRamp δ)) :=
  contDiff_traceRamp.continuous_deriv (by simp)

theorem continuous_vertTest (ha : Continuous a) {δ : ℝ} {ψ : E d → ℝ} (hψ : Continuous ψ) :
    Continuous (vertTest a δ ψ) :=
  (hψ.comp continuous_snd).mul
    ((continuous_deriv_traceRamp δ).comp (continuous_fst.sub (ha.comp continuous_snd)))

theorem vertTest_ne_zero {δ : ℝ} {ψ : E d → ℝ} {q : ℝ × E d} (hδ : 0 < δ)
    (h : vertTest a δ ψ q ≠ 0) : ψ q.2 ≠ 0 ∧ q.1 - a q.2 ∈ Icc (δ / 2) δ := by
  refine ⟨left_ne_zero_of_mul h, ?_⟩
  by_contra hn
  exact right_ne_zero_of_mul h (deriv_traceRamp_eq_zero hδ hn)

theorem hasCompactSupport_vertTest (ha : Continuous a) {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (vertTest a δ ψ) := by
  obtain ⟨A, hA⟩ := hψ.exists_bound_of_continuousOn ha.continuousOn
  refine HasCompactSupport.intro (K := Icc (-(A + δ)) (A + δ) ×ˢ tsupport ψ)
    (isCompact_Icc.prod hψ) fun q hq => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := vertTest_ne_zero hδ hne
  apply hq
  refine ⟨?_, subset_tsupport _ h1⟩
  have h3 := hA q.2 (subset_tsupport _ h1)
  rw [Real.norm_eq_abs, abs_le] at h3
  rw [mem_Icc]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem abs_vertTest_le {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} {B : ℝ} (hB : ∀ y, |ψ y| ≤ B)
    (q : ℝ × E d) : |vertTest a δ ψ q| ≤ B * (traceConst / δ) := by
  unfold vertTest
  rw [abs_mul]
  exact mul_le_mul (hB _) (abs_deriv_traceRamp_le _ hδ) (abs_nonneg _)
    ((abs_nonneg _).trans (hB 0))

theorem continuous_vertPrim (ha : Continuous a) {δ : ℝ} {ψ : E d → ℝ} (hψ : Continuous ψ)
    (T : ℝ) : Continuous (vertPrim a α δ ψ T) := by
  unfold vertPrim
  refine Continuous.neg ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p r => vertTest a δ ψ (p + r • α)) ?_ 0 T
  exact (continuous_vertTest ha hψ).comp
    (continuous_fst.add (continuous_snd.smul continuous_const))

theorem hasCompactSupport_vertPrim (ha : Continuous a) {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ}
    (hψ : HasCompactSupport ψ) {T : ℝ} (hT : 0 ≤ T) :
    HasCompactSupport (vertPrim a α δ ψ T) := by
  have hΘ := hasCompactSupport_vertTest ha hδ hψ
  refine HasCompactSupport.intro (K := (fun z : (ℝ × E d) × ℝ => z.1 - z.2 • α) ''
    (tsupport (vertTest a δ ψ) ×ˢ Icc 0 T)) ((hΘ.prod isCompact_Icc).image
      (continuous_fst.sub (continuous_snd.smul continuous_const))) fun p hp => ?_
  unfold vertPrim
  rw [neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
    (by simp)
  rw [uIcc_of_le hT] at hr
  by_contra hne
  apply hp
  exact ⟨(p + r • α, r), ⟨subset_tsupport _ hne, hr⟩, by simp⟩

theorem hasDerivAt_vertPrim (ha : Continuous a) {δ : ℝ} {ψ : E d → ℝ} (hψ : Continuous ψ)
    (T : ℝ) (p : ℝ × E d) :
    HasDerivAt (fun r : ℝ => vertPrim a α δ ψ T (p + r • α))
      (vertTest a δ ψ p - vertTest a δ ψ (p + T • α)) 0 := by
  set Θ := vertTest a δ ψ with hΘ
  have hc : Continuous (fun u : ℝ => Θ (p + u • α)) :=
    (continuous_vertTest ha hψ).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hJ : ∀ x : ℝ, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, Θ (p + v • α))
      (Θ (p + x • α)) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have e : ∀ r : ℝ, vertPrim a α δ ψ T (p + r • α) =
      -((∫ v in (0 : ℝ)..(r + T), Θ (p + v • α)) - ∫ v in (0 : ℝ)..r, Θ (p + v • α)) := by
    intro r
    unfold vertPrim
    congr 1
    have h1 := intervalIntegral.integral_comp_add_left (fun v : ℝ => Θ (p + v • α)) (a := 0)
      (b := T) r
    have h2 := intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable (μ := volume) 0 (r + T)) (hc.intervalIntegrable (μ := volume) 0 r)
    rw [h2]
    simp only [add_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [add_smul, add_assoc]
    rfl
  have h3 := (((hJ (0 + T)).comp_add_const 0 T).sub (hJ 0)).neg
  rw [show (fun r : ℝ => vertPrim a α δ ψ T (p + r • α)) =
    fun r => -((∫ v in (0 : ℝ)..(r + T), Θ (p + v • α)) - ∫ v in (0 : ℝ)..r, Θ (p + v • α)) from
    funext e]
  convert h3 using 1
  simp

/-- Along `α` the height above the graph grows at least at the rate `α₀ - C ‖α'‖`. -/
theorem vert_height_ge (ha : LipschitzWith C a) (p : ℝ × E d) {r : ℝ} (hr : 0 ≤ r) :
    p.1 - a p.2 + r * (α.1 - C * ‖α.2‖) ≤ (p + r • α).1 - a (p + r • α).2 := by
  have h1 : a (p + r • α).2 ≤ a p.2 + C * (r * ‖α.2‖) := by
    have := ha.dist_le_mul (p + r • α).2 p.2
    rw [Real.dist_eq, dist_eq_norm] at this
    have e : (p + r • α).2 - p.2 = r • α.2 := by simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at this
    have := (le_abs_self _).trans this
    linarith
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  linarith

theorem abs_sub_le_of_vertTest_ne_zero (ha : LipschitzWith C a) (hw : 0 < α.1 - C * ‖α.2‖)
    {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} (p : ℝ × E d) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : vertTest a δ ψ (p + r • α) ≠ 0) (h' : vertTest a δ ψ (p + r' • α) ≠ 0) :
    |r' - r| ≤ δ / (2 * (α.1 - C * ‖α.2‖)) := by
  have key : ∀ {s s' : ℝ}, 0 ≤ s → s ≤ s' → vertTest a δ ψ (p + s • α) ≠ 0 →
      vertTest a δ ψ (p + s' • α) ≠ 0 → s' - s ≤ δ / (2 * (α.1 - C * ‖α.2‖)) := by
    intro s s' hs hss' hv hv'
    have h1 := (vertTest_ne_zero hδ hv).2
    have h2 := (vertTest_ne_zero hδ hv').2
    have h3 := vert_height_ge (α := α) ha (p + s • α) (r := s' - s) (by linarith)
    have e : p + s • α + (s' - s) • α = p + s' • α := by
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [e] at h3
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  rcases le_total r r' with hrr | hrr
  · rw [abs_of_nonneg (by linarith)]
    exact key hr hrr h h'
  · rw [abs_of_nonpos (by linarith)]
    have := key hr' hrr h' h
    linarith

/-- **The primitive is bounded**: `|Φ_T| ≤ B C₀ / (α₀ - C |α'|)` if `|ψ| ≤ B`. -/
theorem abs_vertPrim_le (ha : LipschitzWith C a) (hw : 0 < α.1 - C * ‖α.2‖) {δ : ℝ}
    (hδ : 0 < δ) {ψ : E d → ℝ} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) {T : ℝ}
    (hT : 0 ≤ T) (p : ℝ × E d) :
    |vertPrim a α δ ψ T p| ≤ B * traceConst / (α.1 - C * ‖α.2‖) := by
  set w := α.1 - C * ‖α.2‖ with hwdef
  set L := δ / (2 * w) with hL
  set M := B * (traceConst / δ) with hM
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := mul_nonneg hB0 (div_nonneg traceConst_nonneg hδ.le)
  have hc : Continuous (fun u : ℝ => vertTest a δ ψ (p + u • α)) :=
    (continuous_vertTest ha.continuous hψ).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hbd : B * traceConst / w = M * (2 * L) := by
    rw [hM, hL]; field_simp
  rw [hbd]
  unfold vertPrim
  rw [abs_neg]
  by_cases hex : ∃ r₀ ∈ Icc (0 : ℝ) T, vertTest a δ ψ (p + r₀ • α) ≠ 0
  · obtain ⟨r₀, hr₀, hne⟩ := hex
    have hL0 : 0 ≤ L := by positivity
    have hind : Integrable ((Icc (r₀ - L) (r₀ + L)).indicator (fun _ : ℝ => M)) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    calc |∫ r in (0 : ℝ)..T, vertTest a δ ψ (p + r • α)|
        ≤ ∫ r in (0 : ℝ)..T, |vertTest a δ ψ (p + r • α)| :=
          intervalIntegral.abs_integral_le_integral_abs hT
      _ ≤ ∫ r in (0 : ℝ)..T, (Icc (r₀ - L) (r₀ + L)).indicator (fun _ : ℝ => M) r := by
          refine intervalIntegral.integral_mono_on hT (hc.abs.intervalIntegrable 0 T)
            hind.intervalIntegrable fun r hr => ?_
          by_cases hv : vertTest a δ ψ (p + r • α) = 0
          · rw [hv, abs_zero]; exact indicator_nonneg (fun _ _ => hM0) _
          · have := abs_sub_le_of_vertTest_ne_zero ha hw hδ p hr₀.1 hr.1 hne hv
            rw [abs_le] at this
            rw [indicator_of_mem (by constructor <;> linarith [this.1, this.2])]
            exact abs_vertTest_le hδ hB _
      _ ≤ ∫ r, (Icc (r₀ - L) (r₀ + L)).indicator (fun _ : ℝ => M) r := by
          rw [intervalIntegral.integral_of_le hT]
          exact setIntegral_le_integral hind (Eventually.of_forall fun r =>
            indicator_nonneg (fun _ _ => hM0) _)
      _ = M * (2 * L) := by
          rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
  · push Not at hex
    have : ∫ r in (0 : ℝ)..T, vertTest a δ ψ (p + r • α) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
        (by simp)
      rw [uIcc_of_le hT] at hr
      exact hex r hr
    rw [this, abs_zero]
    positivity

/-- Above the strip `{0 < s - a y ≤ δ}` the primitive vanishes. -/
theorem vertPrim_eq_zero_of_lt (ha : LipschitzWith C a) (hw : 0 < α.1 - C * ‖α.2‖) {δ : ℝ}
    (hδ : 0 < δ) {ψ : E d → ℝ} {T : ℝ} (hT : 0 ≤ T) {p : ℝ × E d} (hp : δ < p.1 - a p.2) :
    vertPrim a α δ ψ T p = 0 := by
  unfold vertPrim
  rw [neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
    (by simp)
  rw [uIcc_of_le hT] at hr
  have h := vert_height_ge (α := α) ha p hr.1
  have h2 : 0 ≤ r * (α.1 - C * ‖α.2‖) := mul_nonneg hr.1 hw.le
  unfold vertTest
  rw [deriv_traceRamp_eq_zero hδ (fun hmem => by linarith [hmem.2]), mul_zero]

/-- The test function vanishes far along `α` above the graph. -/
theorem vertTest_translate_eq_zero (ha : LipschitzWith C a) (hw : 0 < α.1 - C * ‖α.2‖)
    {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} {T : ℝ} (hT : δ ≤ T * (α.1 - C * ‖α.2‖))
    {p : ℝ × E d} (hp : a p.2 < p.1) : vertTest a δ ψ (p + T • α) = 0 := by
  have hT0 : 0 ≤ T := by
    by_contra hn
    have hn := not_le.1 hn
    nlinarith
  have h := vert_height_ge (α := α) ha p hT0
  unfold vertTest
  rw [deriv_traceRamp_eq_zero hδ (fun hmem => by linarith [hmem.2]), mul_zero]

end

end AnalysisBase.BoundedVariation
