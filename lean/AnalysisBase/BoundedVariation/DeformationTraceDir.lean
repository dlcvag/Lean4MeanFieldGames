/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceTilt

/-!
# Lemma 1.1 of Temam and Strang along a transversal direction

Temam and Strang, *Functions of bounded deformation* (1980), Lemma 1.1, in one Lipschitz chart,
for a direction `α = (α₀, α')` with `C ‖α'‖ < α₀` (`TraceDataDir`): `f ∈ L¹` of the region above
the graph of the `C`-Lipschitz function `a`, vanishing outside a ball, with `∂_α f = μ` a finite
signed measure on the region. After the shear `tilt β`, `β = α₀⁻¹ α'`, the direction is vertical
and the results of `DeformationTraceSlice`, `DeformationTraceLimit`, `DeformationTraceGreen` and
`DeformationTraceContinuous` apply. The base of the slicing is the tilted base `y'`; the point of
the graph over `y'` is `sheetPoint h y' = (ã y', y' + ã y' β)`, and the slice of `f` at height
`t` over it is `f (sheetPoint h y' + t (1, β))`, a point on the line through it with direction
`α`.

* `TraceDataDir.exists_trace`: the slice averages converge in `L¹(dy')` (A, B).
* `TraceDataDir.integral_abs_sub_le`: the estimate (1.18).
* `TraceDataDir.green`: Green's formula (1.12),
  `∫ f ∂_αφ + ∫ φ dμ = - α₀ ∫ g(y') φ(sheetPoint y') dy'`.
* `TraceDataDir.trace_ae_eq_of_continuousOn`: the trace is the boundary value (D).
* `TraceDataDir.integral_trace_le`: the bound (1.19).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- The tilted graph of the data `h`. -/
def TraceDataDir.graph (h : TraceDataDir C α a f μ) : E d → ℝ :=
  tiltGraph h.lipschitz (dirSlope α) h.transversal

/-- The point of the graph of `a` over the tilted base point `y'`: `(ã y', y' + ã y' β)`. -/
def TraceDataDir.sheetPoint (h : TraceDataDir C α a f μ) (y' : E d) : ℝ × E d :=
  untilt (dirSlope α) (h.graph y', y')

/-- The trace of `f` along `α`: the `L¹(dy')` limit of the slice averages along the direction
`α`. -/
def IsDirTrace (h : TraceDataDir C α a f μ) (g : E d → ℝ) : Prop :=
  IsTrace h.graph (fun q => f (untilt (dirSlope α) q)) g

/-- **Existence of the trace along `α`** (parts (A) and (B) of Lemma 1.1). -/
theorem TraceDataDir.exists_trace (h : TraceDataDir C α a f μ) : ∃ g, IsDirTrace h g :=
  h.toTraceData.exists_trace

/-- **The estimate (1.18).** The slice averages `T_δ` along `α` satisfy
`∫ |T_δ - T_ε| dy' ≤ |α₀⁻¹ (tilt)_* μ|{0 < s - ã y' ≤ δ}` for `0 < ε ≤ δ`. -/
theorem TraceDataDir.integral_abs_sub_le (h : TraceDataDir C α a f μ) {ε δ : ℝ} (hε : 0 < ε)
    (hεδ : ε ≤ δ) :
    ∫ y, |sliceAvg h.graph (fun q => f (untilt (dirSlope α) q)) δ y -
      sliceAvg h.graph (fun q => f (untilt (dirSlope α) q)) ε y| ≤
      (α.1⁻¹ • μ.map (tiltMEquiv (dirSlope α))).variation.real (aboveStrip h.graph δ) :=
  h.toTraceData.integral_abs_sub_le hε hεδ

/-- The trace along `α` is unique almost everywhere. -/
theorem TraceDataDir.trace_ae_eq (h : TraceDataDir C α a f μ) {g₁ g₂ : E d → ℝ}
    (h₁ : IsDirTrace h g₁) (h₂ : IsDirTrace h g₂) : g₁ =ᵐ[volume] g₂ :=
  IsTrace.ae_eq h.toTraceData h₁ h₂

theorem fderiv_comp_untilt (β : E d) {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × E d) :
    fderiv ℝ (fun q => φ (untilt β q)) q (1, 0) = fderiv ℝ φ (untilt β q) (1, β) := by
  let L : (ℝ × E d) →L[ℝ] (ℝ × E d) :=
    (ContinuousLinearMap.fst ℝ ℝ (E d)).prod
      (ContinuousLinearMap.snd ℝ ℝ (E d) + (ContinuousLinearMap.fst ℝ ℝ (E d)).smulRight β)
  have hL : ∀ p, L p = untilt β p := fun p => by simp [L, untilt]
  have h1 : HasFDerivAt (fun q => φ (untilt β q)) ((fderiv ℝ φ (untilt β q)).comp L) q := by
    have := ((hφ.differentiable (by simp)) (L q)).hasFDerivAt.comp q L.hasFDerivAt
    simpa [Function.comp_def, hL] using this
  rw [h1.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  rw [hL]
  simp [untilt]

/-- **Green's formula (1.12) along `α`.** If `g` is the trace of `f` along `α`, then for `φ`
smooth with compact support in `ℝ × E d`,
`∫ f ∂_αφ + ∫ φ dμ = - α₀ ∫ g(y') φ(sheetPoint y') dy'`. -/
theorem TraceDataDir.green (h : TraceDataDir C α a f μ) {g : E d → ℝ} (hg : IsDirTrace h g)
    {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ p, f p * fderiv ℝ φ p α) + jordanIntegral μ φ =
      - (α.1 * ∫ y, g y * φ (h.sheetPoint y)) := by
  set β := dirSlope α with hβ
  have hα := h.pos
  set ψ : ℝ × E d → ℝ := fun q => φ (untilt β q) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (tiltHomeo β).symm
  have key := h.toTraceData.green hg hψs hψc
  have hα2 : α = α.1 • ((1 : ℝ), β) := by
    refine Prod.ext (by simp) ?_
    simp [hβ, dirSlope, smul_smul, hα.ne']
  obtain ⟨B, hB⟩ := hψs.continuous.norm.bounded_above_of_compact_support hψc.norm
  have hψb : ∀ q, |ψ q| ≤ B := fun q => by simpa using hB q
  have hψm : Measurable ψ := hψs.continuous.measurable
  -- the integral of `f ∂ψ`
  have ha : ∫ q, f (untilt β q) * fderiv ℝ ψ q (1, 0) =
      α.1⁻¹ * ∫ p, f p * fderiv ℝ φ p α := by
    have hmp : MeasurePreserving (tiltMEquiv β).symm volume volume := measurePreserving_untilt β
    have := hmp.integral_comp' (fun p => f p * fderiv ℝ φ p α)
    rw [show (∫ p, f p * fderiv ℝ φ p α) =
      ∫ q, f (untilt β q) * fderiv ℝ φ (untilt β q) α from this.symm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hlin : fderiv ℝ φ (untilt β q) α = α.1 * fderiv ℝ φ (untilt β q) (1, β) :=
      calc fderiv ℝ φ (untilt β q) α = fderiv ℝ φ (untilt β q) (α.1 • ((1 : ℝ), β)) := by
            rw [← hα2]
        _ = _ := by rw [map_smul, smul_eq_mul]
    rw [hψ, fderiv_comp_untilt β hφ q, hlin]
    field_simp
  -- the pairing with the measure
  have hb : jordanIntegral (α.1⁻¹ • μ.map (tiltMEquiv β)) ψ = α.1⁻¹ * jordanIntegral μ φ := by
    rw [jordanIntegral_smul _ _ hψm hψb, jordanIntegral_map_equiv' μ (tiltMEquiv β) hψm hψb]
    congr 1
    refine congrArg (jordanIntegral μ) (funext fun p => ?_)
    change ψ (tilt β p) = φ p
    simp [hψ, untilt_tilt]
  have key' : α.1⁻¹ * (∫ p, f p * fderiv ℝ φ p α) + α.1⁻¹ * jordanIntegral μ φ =
      - ∫ y, g y * φ (h.sheetPoint y) := by
    rw [← ha, ← hb]
    exact key
  field_simp at key' ⊢
  linarith

/-- **The trace along `α` is the boundary value** for `f` continuous up to the graph (part (D)). -/
theorem TraceDataDir.trace_ae_eq_of_continuousOn (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {F : ℝ × E d → ℝ} (hF : ContinuousOn F {p | a p.2 ≤ p.1})
    (hF0 : ∃ M, ∀ p : ℝ × E d, M < ‖p‖ → F p = 0)
    (hfF : ∀ p : ℝ × E d, a p.2 < p.1 → f p = F p) :
    g =ᵐ[volume] fun y => F (h.sheetPoint y) := by
  set β := dirSlope α with hβ
  have hlt := tiltGraph_lt_iff h.lipschitz β h.transversal
  have hfix := tiltGraph_fixed h.lipschitz β h.transversal
  have hF' : ContinuousOn (fun q => F (untilt β q)) {q : ℝ × E d | h.graph q.2 ≤ q.1} := by
    refine hF.comp (continuous_untilt β).continuousOn fun q hq => ?_
    change a (q.2 + q.1 • β) ≤ q.1
    rcases (show h.graph q.2 ≤ q.1 from hq).lt_or_eq with hlt' | heq
    · exact ((hlt q.2 q.1).2 hlt').le
    · have := hfix q.2
      rw [← heq]
      exact this.symm.le
  obtain ⟨M, hM⟩ := hF0
  have hF0' : ∃ M', ∀ q : ℝ × E d, M' < ‖q‖ → F (untilt β q) = 0 := by
    refine ⟨(1 + ‖β‖) * M, fun q hq => hM _ ?_⟩
    by_contra hn
    have h1 := norm_tilt_le β (untilt β q)
    rw [tilt_untilt] at h1
    have h2 : ‖untilt β q‖ ≤ M := not_lt.1 hn
    exact absurd hq (not_lt.2 (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))))
  exact h.toTraceData.trace_ae_eq_of_continuousOn hg hF' hF0' fun q hq =>
    hfF _ ((hlt q.2 q.1).2 hq)

/-- The variation of the tilted measure on a set is at most `α₀⁻¹` times the variation of `μ` on
its preimage. -/
theorem variation_real_tilt_le (μ : SignedMeasure (ℝ × E d)) (β : E d) (c : ℝ) {S : Set (ℝ × E d)}
    (hS : MeasurableSet S) :
    (c • μ.map (tiltMEquiv β)).variation.real S ≤ |c| * μ.variation.real (tilt β ⁻¹' S) := by
  haveI := isFiniteMeasure_variation_signed μ
  have hmeas : Measurable (tiltMEquiv β) := (tiltMEquiv β).measurable
  have h0 : (μ.map (tiltMEquiv β)).variation S ≤ μ.variation (tilt β ⁻¹' S) :=
    (VectorMeasure.variation_map_le S).trans (Measure.map_apply hmeas hS).le
  have h1 : (c • μ.map (tiltMEquiv β)).variation S ≤ ‖c‖₊ • μ.variation (tilt β ⁻¹' S) := by
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    exact smul_le_smul_of_nonneg_left h0 zero_le'
  have h2 : ‖c‖₊ • μ.variation (tilt β ⁻¹' S) ≠ ⊤ := by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have := ENNReal.toReal_mono h2 h1
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at this
  simpa [Measure.real, Real.norm_eq_abs] using this

/-- **The bound (1.19) along `α`.** For `δ > 0`,
`∫ |g| ≤ (C₀ / δ) ∫ |f| + α₀⁻¹ |μ|(tilt⁻¹ {0 < s - ã y' ≤ δ})`. -/
theorem TraceDataDir.integral_trace_le (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y, |g y| ≤ traceConst / δ * (∫ p, |f p|) +
      α.1⁻¹ * μ.variation.real (tilt (dirSlope α) ⁻¹' aboveStrip h.graph δ) := by
  have h1 := h.toTraceData.integral_trace_le hg hδ
  have hmp : MeasurePreserving (tiltMEquiv (dirSlope α)).symm volume volume :=
    measurePreserving_untilt _
  have h2 : ∫ q, |f (untilt (dirSlope α) q)| = ∫ p, |f p| :=
    hmp.integral_comp' (fun p => |f p|)
  have h3 := variation_real_tilt_le μ (dirSlope α) α.1⁻¹
    (measurableSet_aboveStrip
      (tiltGraph_lipschitz h.lipschitz _ h.transversal).choose_spec.continuous δ)
  rw [abs_of_pos (inv_pos.2 h.pos)] at h3
  rw [h2] at h1
  simp only [TraceDataDir.graph]
  exact h1.trans (by linarith [h3])

end

end AnalysisBase.BoundedVariation
