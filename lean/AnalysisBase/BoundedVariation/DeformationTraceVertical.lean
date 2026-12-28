/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceSheet
import AnalysisBase.BoundedVariation.DeformationTraceVertTest
import AnalysisBase.BoundedVariation.DeformationTraceTranslate

/-!
# Vertical slices against slanted slices: the pairing identity

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1. Let `f` satisfy
`TraceDataDir C α a f μ` with trace `g` along `α`, and let `ψ` be continuous with compact support,
`Θ(s, y) = ψ(y) ρ_δ'(s - a y)` (`vertTest`) and `g̃(s, y) = g(y - s β)`, `β = α₀⁻¹ α'`, the trace
`g` read along the lines of direction `α`. Green's formula for the primitive of `Θ` along `α`
(`TraceDataDir.green_lineDeriv`) gives the pairing identity (`TraceDataDir.integral_vertTest`)

`∫ f Θ - ∫ g̃ Θ = - ∫ Φ dμ`,

with `|Φ| ≤ B C₀ / (α₀ - C ‖α'‖)` supported in the strip `{0 < s - a y ≤ δ}`. The left side is the
pairing of `ψ` with the difference between the vertical slice average of `f` and the vertical slice
average of the trace read along `α`.

* `vertTest_graphPoint_ne_zero`: on the line of direction `α` through a graph point, `Θ` lives in
  `0 < r ≤ δ / (α₀ - C ‖α'‖)`.
* `TraceDataDir.integral_vertTest`: the pairing identity.
* `TraceDataDir.abs_jordanIntegral_vertPrim_le`: the bound of `∫ Φ dμ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- The trace `g` of `f` read along the lines of direction `α`: `g̃(s, y) = g(y - s β)`. -/
def shearTrace (α : ℝ × E d) (g : E d → ℝ) (p : ℝ × E d) : ℝ := g (p.2 - p.1 • dirSlope α)

/-- A function of a fibre variable times a continuous function with compact support is
integrable. -/
theorem integrable_snd_mul_compact {g : E d → ℝ} (hg : Integrable g) {F : ℝ × E d → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable (fun q : ℝ × E d => g q.2 * F q) := by
  obtain ⟨R, hR0, hR⟩ := hFc.exists_pos_le_norm
  obtain ⟨M, hM⟩ := hF.norm.bounded_above_of_compact_support hFc.norm
  have hI : Integrable (fun q : ℝ × E d =>
      (Icc (-R) R).indicator (fun _ => (1 : ℝ)) q.1 * |g q.2|) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).mul_prod hg.abs
  refine (hI.mul_const M).mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact (hg.aestronglyMeasurable.comp_snd).mul hF.aestronglyMeasurable
  · by_cases hq : R ≤ ‖q‖
    · rw [hR q hq]; simp only [mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
        ((abs_nonneg _).trans (by simpa using hM 0))
    · have h1 : q.1 ∈ Icc (-R) R := by
        have := (norm_fst_le q).trans_lt (not_le.1 hq)
        rw [Real.norm_eq_abs, abs_lt] at this
        exact ⟨this.1.le, this.2.le⟩
      rw [indicator_of_mem h1, one_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using hM q) (abs_nonneg _)

/-- On the line of direction `α` through a graph point, `Θ` lives in
`0 < r ≤ δ / (α₀ - C ‖α'‖)`. -/
theorem vertTest_graphPoint_ne_zero (ha : LipschitzWith C a) (hw : 0 < α.1 - C * ‖α.2‖)
    {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} (y : E d) {r : ℝ}
    (h : vertTest a δ ψ ((a y, y) + r • α) ≠ 0) : 0 < r ∧ r ≤ δ / (α.1 - C * ‖α.2‖) := by
  have hmem := (vertTest_ne_zero hδ h).2
  by_cases hr : 0 ≤ r
  · have h1 := vert_height_ge (α := α) ha (a y, y) hr
    simp only [sub_self, zero_add] at h1
    refine ⟨?_, ?_⟩
    · rcases hr.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        subst heq
        have := hmem.1
        simp at this
        linarith
    · rw [le_div_iff₀ hw]
      linarith [hmem.2]
  · exfalso
    have hr' := not_le.1 hr
    have h1 := vert_height_ge (α := α) ha ((a y, y) + r • α) (r := -r) (by linarith)
    have e : (a y, y) + r • α + (-r) • α = (a y, y) := by simp
    rw [e] at h1
    simp only [sub_self] at h1
    have := mul_neg_of_neg_of_pos hr' hw
    nlinarith [hmem.1]

theorem TraceDataDir.integral_vertTest_line (h : TraceDataDir C α a f μ) {δ : ℝ} (hδ : 0 < δ)
    {ψ : E d → ℝ} (y' : E d) :
    ∫ r in (0 : ℝ)..(δ / (α.1 - C * ‖α.2‖)), vertTest a δ ψ (h.sheetPoint y' + r • α) =
      α.1⁻¹ * ∫ s, vertTest a δ ψ (untilt (dirSlope α) (s, y')) := by
  have hα := h.pos
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  set T := δ / (α.1 - C * ‖α.2‖) with hTdef
  have hT : 0 ≤ T := by positivity
  have hline : ∀ r : ℝ, h.sheetPoint y' + r • α =
      untilt (dirSlope α) (h.graph y' + α.1 * r, y') := by
    intro r
    have hb : (α.1 * r) • dirSlope α = r • α.2 := by
      rw [dirSlope, smul_smul, mul_assoc, mul_comm r, ← mul_assoc, mul_inv_cancel₀ hα.ne',
        one_mul]
    ext
    · simp [TraceDataDir.sheetPoint, untilt, mul_comm]
    · simp only [TraceDataDir.sheetPoint, untilt, Prod.snd_add, Prod.smul_snd, add_smul, ← hb]
      abel_nf
  have h1 : ∫ r in (0 : ℝ)..T, vertTest a δ ψ (h.sheetPoint y' + r • α) =
      ∫ r : ℝ, vertTest a δ ψ (h.sheetPoint y' + r • α) := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
    by_contra hne
    rw [TraceDataDir.sheetPoint_eq h y'] at hne
    obtain ⟨h1, h2⟩ := vertTest_graphPoint_ne_zero h.lipschitz hw hδ _ hne
    exact hr ⟨h1, h2⟩
  rw [h1]
  simp_rw [hline]
  have h2 : ∫ r : ℝ, vertTest a δ ψ (untilt (dirSlope α) (h.graph y' + α.1 * r, y')) =
      |α.1⁻¹| • ∫ s : ℝ, vertTest a δ ψ (untilt (dirSlope α) (h.graph y' + s, y')) :=
    Measure.integral_comp_mul_left (fun s => vertTest a δ ψ (untilt (dirSlope α)
      (h.graph y' + s, y'))) α.1
  rw [h2, integral_add_left_eq_self (fun s => vertTest a δ ψ (untilt (dirSlope α) (s, y')))
    (h.graph y'), abs_of_pos (inv_pos.2 hα), smul_eq_mul]

theorem integrable_shearTrace_mul {g : E d → ℝ} (hg : Integrable g) (α : ℝ × E d)
    {F : ℝ × E d → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable (fun p => shearTrace α g p * F p) := by
  set β := dirSlope α
  have hF' : Continuous (fun q => F (untilt β q)) := hF.comp (continuous_untilt β)
  have hFc' : HasCompactSupport (fun q => F (untilt β q)) :=
    hFc.comp_homeomorph (tiltHomeo β).symm
  have := (measurePreserving_tilt β).integrable_comp_of_integrable
    (integrable_snd_mul_compact hg hF' hFc')
  refine this.congr (Eventually.of_forall fun p => ?_)
  change g (tilt β p).2 * F (untilt β (tilt β p)) = g (p.2 - p.1 • β) * F p
  rw [untilt_tilt]
  rfl

/-- **The pairing identity.** For `ψ` continuous with compact support and
`Θ(s, y) = ψ(y) ρ_δ'(s - a y)`, `∫ f Θ + ∫ Φ dμ = ∫ g̃ Θ`, where `g̃(s, y) = g(y - s β)` and `Φ` is
the primitive of `Θ` along `α`. -/
theorem TraceDataDir.integral_vertTest (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    (∫ p, f p * vertTest a δ ψ p) +
        jordanIntegral μ (vertPrim a α δ ψ (δ / (α.1 - C * ‖α.2‖))) =
      ∫ p, shearTrace α g p * vertTest a δ ψ p := by
  have hα := h.pos
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  set T := δ / (α.1 - C * ‖α.2‖) with hTdef
  have hT : 0 ≤ T := by positivity
  have ha := h.lipschitz.continuous
  have hΘc := continuous_vertTest ha (δ := δ) hψ
  have hΘ0 := hasCompactSupport_vertTest ha hδ hψc
  have hΦc := continuous_vertPrim (α := α) ha (δ := δ) hψ T
  have hΦ0 := hasCompactSupport_vertPrim (α := α) ha hδ hψc hT
  have hTt : δ ≤ T * (α.1 - C * ‖α.2‖) := by
    rw [hTdef, div_mul_cancel₀ _ hw.ne']
  have hD : Continuous (fun p : ℝ × E d => vertTest a δ ψ p - vertTest a δ ψ (p + T • α)) :=
    hΘc.sub (hΘc.comp (continuous_id.add continuous_const))
  have hDc : HasCompactSupport
      (fun p : ℝ × E d => vertTest a δ ψ p - vertTest a δ ψ (p + T • α)) :=
    hΘ0.sub (hΘ0.comp_homeomorph (Homeomorph.addRight (T • α)))
  have key := h.green_lineDeriv hg hΦc hΦ0 hD hDc (hasDerivAt_vertPrim ha hψ T)
  have e1 : ∀ p : ℝ × E d, f p * (vertTest a δ ψ p - vertTest a δ ψ (p + T • α)) =
      f p * vertTest a δ ψ p := by
    intro p
    by_cases hp : f p = 0
    · simp [hp]
    · have : a p.2 < p.1 := by
        by_contra hn
        exact hp (h.zero_below p (not_lt.1 hn))
      rw [vertTest_translate_eq_zero (α := α) h.lipschitz hw hδ hTt this, sub_zero]
  simp_rw [e1] at key
  rw [key]
  -- the boundary term
  set β := dirSlope α with hβ
  have hbd : ∀ y' : E d, vertPrim a α δ ψ T (h.sheetPoint y') =
      -(α.1⁻¹ * ∫ s, vertTest a δ ψ (untilt β (s, y'))) := fun y' => by
    unfold vertPrim
    rw [h.integral_vertTest_line hδ y']
  have hΘhc : Continuous (fun q : ℝ × E d => vertTest a δ ψ (untilt β q)) :=
    hΘc.comp (continuous_untilt β)
  have hΘh0 : HasCompactSupport (fun q : ℝ × E d => vertTest a δ ψ (untilt β q)) :=
    hΘ0.comp_homeomorph (tiltHomeo β).symm
  have hint := integrable_snd_mul_compact hg.1 hΘhc hΘh0
  have hprod : ∫ q : ℝ × E d, g q.2 * vertTest a δ ψ (untilt β q) =
      ∫ y', g y' * ∫ s, vertTest a δ ψ (untilt β (s, y')) := by
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    simp only
    rw [integral_const_mul]
  have hsh : ∫ q : ℝ × E d, g q.2 * vertTest a δ ψ (untilt β q) =
      ∫ p, shearTrace α g p * vertTest a δ ψ p := by
    have hmp : MeasurePreserving (tiltMEquiv β).symm volume volume := measurePreserving_untilt β
    have := hmp.integral_comp' (fun p => shearTrace α g p * vertTest a δ ψ p)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [shearTrace, tiltMEquiv, tiltHomeo, untilt, β]
  rw [← hsh, hprod]
  simp_rw [hbd, mul_neg]
  rw [integral_neg]
  have : ∀ y' : E d, g y' * (α.1⁻¹ * ∫ s, vertTest a δ ψ (untilt β (s, y'))) =
      α.1⁻¹ * (g y' * ∫ s, vertTest a δ ψ (untilt β (s, y'))) := fun y' => by ring
  simp_rw [this]
  rw [integral_const_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

/-- **The mass of the primitive against `μ`.** If `|ψ| ≤ B`,
`|∫ Φ dμ| ≤ B C₀ / (α₀ - C ‖α'‖) · |μ|{0 < s - a y ≤ δ}`. -/
theorem TraceDataDir.abs_jordanIntegral_vertPrim_le (h : TraceDataDir C α a f μ) {δ : ℝ}
    (hδ : 0 < δ) {ψ : E d → ℝ} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) :
    |jordanIntegral μ (vertPrim a α δ ψ (δ / (α.1 - C * ‖α.2‖)))| ≤
      B * traceConst / (α.1 - C * ‖α.2‖) * μ.variation.real (aboveStrip a δ) := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have ha := h.lipschitz.continuous
  have hT : 0 ≤ δ / (α.1 - C * ‖α.2‖) := by positivity
  set T := δ / (α.1 - C * ‖α.2‖) with hTdef
  set Bφ := B * traceConst / (α.1 - C * ‖α.2‖) with hBφ
  have := isFiniteMeasure_variation_signed μ
  have hcont := continuous_vertPrim (α := α) ha (δ := δ) hψ T
  have hbd : ∀ p, |vertPrim a α δ ψ T p| ≤ Bφ := fun p =>
    abs_vertPrim_le h.lipschitz hw hδ hψ hB hT p
  have hint : ∀ ν : Measure (ℝ × E d), IsFiniteMeasure ν →
      Integrable (vertPrim a α δ ψ T) ν := by
    intro ν _
    exact (integrable_const Bφ).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbd p)
  exact abs_jordanIntegral_le_variation_of_support (measurableSet_aboveGraph ha)
    (measurableSet_aboveStrip ha δ) h.carried (hint _ inferInstance) (hint _ inferInstance)
    (C := Bφ) (ζ := vertPrim a α δ ψ T) fun z hz => by
      by_cases hzS : z ∈ aboveStrip a δ
      · rw [indicator_of_mem hzS]; exact hbd z
      · rw [indicator_of_notMem hzS]
        have : δ < z.1 - a z.2 := by
          by_contra hn
          exact hzS ⟨sub_pos.2 hz, not_lt.1 hn⟩
        rw [vertPrim_eq_zero_of_lt h.lipschitz hw hδ hT this, abs_zero]

/-- A function of the tilted base, read in the graph variable, is integrable if it is. -/
theorem TraceDataDir.integrable_comp_sheetBack (h : TraceDataDir C α a f μ) {G : E d → ℝ}
    (hG : Integrable G) : Integrable (fun y => G (sheetBack a α y)) := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have hI : Integrable (fun y => G (sheetBack a α y) * graphWeight a α y) :=
    (integrable_comp_sheetBase_iff h.lipschitz h.transversal h.pos
      (fun y => G (sheetBack a α y))).1 (by simpa [sheetBack_sheetBase h.lipschitz h.transversal]
        using hG)
  have hmeas : AEStronglyMeasurable (fun y => G (sheetBack a α y)) volume := by
    have := hI.aestronglyMeasurable.mul (measurable_graphWeight a α).inv.aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun y => ?_)
    have : graphWeight a α y ≠ 0 := (lt_of_lt_of_le hw (graphWeight_ge h.lipschitz y)).ne'
    simp [this]
  refine (hI.norm.const_mul (α.1 - C * ‖α.2‖)⁻¹).mono' hmeas (Eventually.of_forall fun y => ?_)
  have hwy := graphWeight_ge (α := α) h.lipschitz y
  have hwy0 : 0 < graphWeight a α y := lt_of_lt_of_le hw hwy
  have e : ‖G (sheetBack a α y) * graphWeight a α y‖ =
      ‖G (sheetBack a α y)‖ * graphWeight a α y := by
    rw [norm_mul, Real.norm_of_nonneg hwy0.le]
  rw [e, ← div_eq_inv_mul, le_div_iff₀ hw]
  exact mul_le_mul_of_nonneg_left hwy (norm_nonneg _)

/-- The trace in the graph variable is integrable. -/
theorem TraceDataDir.integrable_graphTrace' (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) : Integrable (graphTrace a α g) :=
  h.integrable_comp_sheetBack hg.1

/-- **The `L¹` norm of a function of the tilted base, read in the graph variable.** -/
theorem TraceDataDir.integral_abs_comp_sheetBack_le (h : TraceDataDir C α a f μ) (G : E d → ℝ) :
    ∫ y, |G (sheetBack a α y)| ≤ α.1 / (α.1 - C * ‖α.2‖) * ∫ y', |G y'| := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have key := integral_sheetBase h.lipschitz h.transversal h.pos
    (fun y => |G (sheetBack a α y)|)
  simp only [sheetBack_sheetBase h.lipschitz h.transversal] at key
  set F : E d → ℝ := fun y => |G (sheetBack a α y)| with hF
  rw [div_mul_eq_mul_div, le_div_iff₀ hw, key]
  have hw0 : ∀ y, 0 ≤ graphWeight a α y := fun y =>
    hw.le.trans (graphWeight_ge (α := α) h.lipschitz y)
  by_cases hI : Integrable F
  · have hFw : Integrable (fun y => F y * graphWeight a α y) := by
      refine (hI.mul_const (α.1 + C * ‖α.2‖)).mono'
        (hI.aestronglyMeasurable.mul (measurable_graphWeight a α).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      have hF0 : 0 ≤ F y := abs_nonneg _
      rw [norm_mul, Real.norm_of_nonneg (hw0 y), Real.norm_of_nonneg hF0]
      exact mul_le_mul_of_nonneg_left (graphWeight_le h.lipschitz y) hF0
    calc (∫ y, F y) * (α.1 - C * ‖α.2‖) = ∫ y, F y * (α.1 - C * ‖α.2‖) :=
          (integral_mul_const _ _).symm
      _ ≤ ∫ y, F y * graphWeight a α y :=
          integral_mono (hI.mul_const _) hFw fun y =>
            mul_le_mul_of_nonneg_left (graphWeight_ge (α := α) h.lipschitz y) (abs_nonneg _)
  · rw [integral_undef hI, zero_mul]
    exact integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hw0 y)

/-- The vertical slice average of the trace read along `α`:
`W(y) = ∫ g(ĝ-point of y - tβ) ρ_δ'(t) dt`. -/
def shearSliceAvg (a : E d → ℝ) (α : ℝ × E d) (g : E d → ℝ) (δ : ℝ) (y : E d) : ℝ :=
  ∫ t, g (sheetBack a α y - t • dirSlope α) * deriv (traceRamp δ) t

/-- **The pairing of `g̃` with `Θ` is the pairing of `ψ` with the vertical slice average of the
trace read along `α`.** -/
theorem TraceDataDir.integral_shearTrace_vertTest (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : Integrable g) {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) :
    Integrable (fun y => ψ y * shearSliceAvg a α g δ y) ∧
      ∫ p, shearTrace α g p * vertTest a δ ψ p = ∫ y, ψ y * shearSliceAvg a α g δ y := by
  have ha := h.lipschitz.continuous
  have hΘ0 := hasCompactSupport_vertTest ha hδ hψc
  obtain ⟨R, hR0, hR⟩ := hΘ0.exists_pos_le_norm
  set ind : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => (1 : ℝ)) with hind
  have hindi : Integrable ind :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hF₂ : Integrable (fun p : ℝ × E d => shearTrace α g p * ind p.1) := by
    have := (measurePreserving_tilt (dirSlope α)).integrable_comp_of_integrable
      (hindi.mul_prod hg)
    refine this.congr (Eventually.of_forall fun p => ?_)
    change ind (tilt (dirSlope α) p).1 * g (tilt (dirSlope α) p).2 =
      g (p.2 - p.1 • dirSlope α) * ind p.1
    simp only [tilt]
    ring
  have hFΘ : ∀ p : ℝ × E d, shearTrace α g p * ind p.1 * vertTest a δ ψ p =
      shearTrace α g p * vertTest a δ ψ p := by
    intro p
    by_cases hp : vertTest a δ ψ p = 0
    · simp [hp]
    · have h1 : ‖p‖ < R := by
        by_contra hn
        exact hp (hR p (not_lt.1 hn))
      have h2 : p.1 ∈ Icc (-R) R := by
        have := (norm_fst_le p).trans_lt h1
        rw [Real.norm_eq_abs, abs_lt] at this
        exact ⟨this.1.le, this.2.le⟩
      rw [hind, indicator_of_mem h2, mul_one]
  have hχ'b : ∀ t, |deriv (traceRamp δ) t| ≤ traceConst / δ := fun t =>
    abs_deriv_traceRamp_le t hδ
  have key := integral_mul_deriv_shear ha hF₂ (contDiff_traceRamp (δ := δ)) hχ'b ψ hψ hB
  have hpt : ∀ y, ψ y * sliceInt a (fun p => shearTrace α g p * ind p.1) (traceRamp δ) y =
      ψ y * shearSliceAvg a α g δ y := by
    intro y
    by_cases hy : ψ y = 0
    · simp [hy]
    · congr 1
      unfold sliceInt shearSliceAvg
      apply integral_congr_ae
      filter_upwards with t
      by_cases hk : deriv (traceRamp δ) t = 0
      · simp [hk]
      · have h1 : vertTest a δ ψ (a y + t, y) ≠ 0 := mul_ne_zero hy (by simpa using hk)
        have h2 : ‖((a y + t, y) : ℝ × E d)‖ < R := by
          by_contra hn
          exact h1 (hR _ (not_lt.1 hn))
        have h3 : (a y + t) ∈ Icc (-R) R := by
          have := (norm_fst_le ((a y + t, y) : ℝ × E d)).trans_lt h2
          rw [Real.norm_eq_abs, abs_lt] at this
          exact ⟨this.1.le, this.2.le⟩
        simp only [shearTrace, hind, indicator_of_mem h3, mul_one, sheetBack]
        congr 2
        rw [add_smul]; abel
  refine ⟨?_, ?_⟩
  · exact ((integrable_sliceInt ha hF₂ (contDiff_traceRamp (δ := δ)) hχ'b).bdd_mul
      hψ.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hB y)).congr
      (Eventually.of_forall hpt)
  · calc ∫ p, shearTrace α g p * vertTest a δ ψ p
        = ∫ p, shearTrace α g p * ind p.1 * vertTest a δ ψ p :=
          integral_congr_ae (Eventually.of_forall fun p => (hFΘ p).symm)
      _ = ∫ p : ℝ × E d, (shearTrace α g p * ind p.1) *
            (ψ p.2 * deriv (traceRamp δ) (p.1 - a p.2)) := rfl
      _ = ∫ y, ψ y * sliceInt a (fun p => shearTrace α g p * ind p.1) (traceRamp δ) y := key
      _ = _ := integral_congr_ae (Eventually.of_forall hpt)

/-- **Vertical slice averages against a test function.** Let `ψ` be continuous with compact
support, `|ψ| ≤ B`, and suppose `g` moves by at most `m` in `L¹` under the translations `t β`,
`t ∈ [δ/2, δ]`, `β = α₀⁻¹ α'`. Then, with `w = α₀ - C ‖α'‖`,
`|∫ ψ (T_δ f - ĝ)| ≤ B (C₀ / w · |μ|{0 < s - a y ≤ δ} + α₀ / w · m)`,
where `T_δ f` is the vertical slice average of `f` and `ĝ` the trace in the graph variable. -/
theorem TraceDataDir.abs_integral_mul_sub_le (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {δ : ℝ} (hδ : 0 < δ) {ψ : E d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) {m : ℝ}
    (hm : ∀ t ∈ Icc (δ / 2) δ, translateNorm g (t • dirSlope α) ≤ m) :
    |(∫ y, ψ y * sliceAvg a f δ y) - ∫ y, ψ y * graphTrace a α g y| ≤
      B * (traceConst / (α.1 - C * ‖α.2‖) * μ.variation.real (aboveStrip a δ) +
        α.1 / (α.1 - C * ‖α.2‖) * m) := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have ha := h.lipschitz.continuous
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hχ'b : ∀ t, |deriv (traceRamp δ) t| ≤ traceConst / δ := fun t =>
    abs_deriv_traceRamp_le t hδ
  have hbdψ : ∀ᵐ y : E d ∂volume, ‖ψ y‖ ≤ B := Eventually.of_forall fun y => by simpa using hB y
  -- the three integrals
  have I1 := h.integral_vertTest hg hδ hψ hψc
  have hfΘ : ∫ p, f p * vertTest a δ ψ p = ∫ y, ψ y * sliceAvg a f δ y :=
    integral_mul_deriv_shear ha h.integrable (contDiff_traceRamp (δ := δ)) hχ'b ψ hψ hB
  obtain ⟨hWi, hgΘ⟩ := h.integral_shearTrace_vertTest hg.1 hδ hψ hψc hB
  rw [hfΘ, hgΘ] at I1
  -- integrability
  have hĝ : Integrable (fun y => ψ y * graphTrace a α g y) :=
    (h.integrable_graphTrace' hg).bdd_mul hψ.aestronglyMeasurable hbdψ
  -- the kernel
  have hk : Integrable (deriv (traceRamp δ)) :=
    (continuous_deriv_traceRamp δ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Icc (δ / 2) δ) isCompact_Icc fun t ht =>
        deriv_traceRamp_eq_zero hδ ht)
  set β := dirSlope α with hβ
  set b : E d → ℝ := fun z => (∫ t, g (z - t • β) * deriv (traceRamp δ) t) - g z with hbdef
  have hb : ∫ z, |b z| ≤ m :=
    integral_abs_average_sub_le_of hg.1 β hk (fun t => deriv_traceRamp_nonneg hδ t)
      (integral_deriv_traceRamp hδ) (I := Icc (δ / 2) δ)
      (fun t ht => deriv_traceRamp_eq_zero hδ ht) hm
  have hbi : Integrable b :=
    (integrable_average hg.1 β hk).sub hg.1
  have hbsb : Integrable (fun y => b (sheetBack a α y)) := h.integrable_comp_sheetBack hbi
  have hsb := h.integral_abs_comp_sheetBack_le b
  have hJ := h.abs_jordanIntegral_vertPrim_le hδ hψ hB
  -- the difference
  have hdiff : ∀ y, shearSliceAvg a α g δ y - graphTrace a α g y = b (sheetBack a α y) :=
    fun y => rfl
  set J := jordanIntegral μ (vertPrim a α δ ψ (δ / (α.1 - C * ‖α.2‖))) with hJdef
  have e1 : (∫ y, ψ y * sliceAvg a f δ y) - ∫ y, ψ y * graphTrace a α g y =
      (∫ y, ψ y * b (sheetBack a α y)) - J := by
    have h2 : ∫ y, ψ y * b (sheetBack a α y) =
        (∫ y, ψ y * shearSliceAvg a α g δ y) - ∫ y, ψ y * graphTrace a α g y := by
      rw [← integral_sub hWi hĝ]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        beta_reduce; rw [← mul_sub, hdiff])
    rw [h2]
    linarith
  have hmain : |∫ y, ψ y * b (sheetBack a α y)| ≤
      B * (α.1 / (α.1 - C * ‖α.2‖) * m) := by
    calc |∫ y, ψ y * b (sheetBack a α y)| ≤ ∫ y, |ψ y * b (sheetBack a α y)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y => ψ y * b (sheetBack a α y))
      _ ≤ ∫ y, B * |b (sheetBack a α y)| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
            (hbsb.abs.const_mul B) (Eventually.of_forall fun y => ?_)
          beta_reduce
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hB y) (abs_nonneg _)
      _ = B * ∫ y, |b (sheetBack a α y)| := integral_const_mul _ _
      _ ≤ B * (α.1 / (α.1 - C * ‖α.2‖) * m) := by
          refine mul_le_mul_of_nonneg_left (hsb.trans ?_) hB0
          exact mul_le_mul_of_nonneg_left hb (div_nonneg h.pos.le hw.le)
  rw [e1]
  calc |(∫ y, ψ y * b (sheetBack a α y)) - J|
      ≤ |∫ y, ψ y * b (sheetBack a α y)| + |J| := abs_sub _ _
    _ ≤ B * (α.1 / (α.1 - C * ‖α.2‖) * m) +
          B * traceConst / (α.1 - C * ‖α.2‖) * μ.variation.real (aboveStrip a δ) :=
        add_le_add hmain hJ
    _ = _ := by ring

end

end AnalysisBase.BoundedVariation
