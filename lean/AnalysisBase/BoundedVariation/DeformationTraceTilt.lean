/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceTiltGraph
import AnalysisBase.BoundedVariation.DeformationTraceContinuous

/-!
# Transversal directions: reduction to the vertical case by a shear

Temam and Strang, *Functions of bounded deformation* (1980), Lemma 1.1, allows any direction
`α` with `α · ν ≥ p₁ > 0` on the graph (1.10). In the chart `ℝ × E d`, with the graph of a
`C`-Lipschitz `a`, the direction `α = (α₀, α')` is transversal when `C ‖α'‖ < α₀`. The shear
`tilt β`, `β = α₀⁻¹ α'`, makes `α` vertical and maps the region above the graph of `a` to the
region above the graph of a Lipschitz `ã` (`DeformationTraceTiltGraph`). This module transfers the
hypotheses: `TraceDataDir.toTraceData` is the `TraceData` of the tilted function `f ∘ untilt β` and
the tilted measure `α₀⁻¹ · (tilt β)_* μ`.

* `TraceDataDir`: the hypotheses along a direction `α`: `∫ f ∂_αφ = - ∫ φ dμ` on the region.
* `tiltGraph`: the tilted graph `ã`.
* `TraceDataDir.toTraceData`: the tilted data.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The pairing of a bounded measurable function with a signed measure is defined. -/
theorem integrable_signed_of_bounded {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α)
    {ζ : α → ℝ} (hζ : Measurable ζ) {B : ℝ} (hB : ∀ x, |ζ x| ≤ B) : μ.Integrable ζ := by
  haveI := isFiniteMeasure_variation_signed μ
  exact (integrable_const B).mono' hζ.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- The pairing is homogeneous in the measure. -/
theorem jordanIntegral_smul {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) (c : ℝ)
    {ζ : α → ℝ} (hζ : Measurable ζ) {B : ℝ} (hB : ∀ x, |ζ x| ≤ B) :
    jordanIntegral (c • μ) ζ = c * jordanIntegral μ ζ := by
  have h1 := integrable_signed_of_bounded μ hζ hB
  have h2 := h1.smul_vectorMeasure c
  rw [← integral_eq_jordanIntegral _ h2, ← integral_eq_jordanIntegral _ h1,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

/-- The pairing with the image of a signed measure under a measurable equivalence. -/
theorem jordanIntegral_map_equiv' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : SignedMeasure α) (e : α ≃ᵐ β) {ζ : β → ℝ} (hζ : Measurable ζ) {B : ℝ}
    (hB : ∀ x, |ζ x| ≤ B) : jordanIntegral (μ.map e) ζ = jordanIntegral μ (ζ ∘ e) :=
  jordanIntegral_map_equiv μ e (integrable_signed_of_bounded _ hζ hB)
    (integrable_signed_of_bounded _ (hζ.comp e.measurable) (fun x => hB (e x)))

/-- The slope `β = α₀⁻¹ α'` of a direction `α = (α₀, α')`. -/
def dirSlope (α : ℝ × E d) : E d := α.1⁻¹ • α.2

/-- **The hypotheses along a direction `α`.** `a` is `C`-Lipschitz, the direction `α = (α₀, α')`
is transversal, `C ‖α'‖ < α₀`, `f` is integrable, zero on and below the graph and outside a
ball, `μ` is a finite signed measure carried by the region above the graph, and `∂_α f = μ` on
the region against smooth test functions with compact support in the region. -/
structure TraceDataDir (C : ℝ≥0) (α : ℝ × E d) (a : E d → ℝ) (f : ℝ × E d → ℝ)
    (μ : SignedMeasure (ℝ × E d)) : Prop where
  pos : 0 < α.1
  lipschitz : LipschitzWith C a
  transversal : C * ‖dirSlope α‖₊ < 1
  integrable : Integrable f
  zero_below : ∀ p : ℝ × E d, p.1 ≤ a p.2 → f p = 0
  bounded : ∃ M : ℝ, ∀ p : ℝ × E d, M < ‖p‖ → f p = 0
  carried : ∀ A, MeasurableSet A → Disjoint A (aboveGraph a) → μ A = 0
  ibp : ∀ φ : ℝ × E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ aboveGraph a →
    ∫ p, f p * fderiv ℝ φ p α = - jordanIntegral μ φ

/-- The tilted graph `ã`, with `a (y' + s β) < s ↔ ã y' < s`. -/
def tiltGraph {C : ℝ≥0} {a : E d → ℝ} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) : E d → ℝ :=
  (exists_tiltGraph hC β hκ).choose

theorem tiltGraph_lipschitz {C : ℝ≥0} {a : E d → ℝ} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) : ∃ C' : ℝ≥0, LipschitzWith C' (tiltGraph hC β hκ) :=
  (exists_tiltGraph hC β hκ).choose_spec.1

theorem tiltGraph_lt_iff {C : ℝ≥0} {a : E d → ℝ} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) (y' : E d) (s : ℝ) :
    a (y' + s • β) < s ↔ tiltGraph hC β hκ y' < s :=
  (exists_tiltGraph hC β hκ).choose_spec.2.1 y' s

theorem tiltGraph_fixed {C : ℝ≥0} {a : E d → ℝ} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) (y' : E d) :
    tiltGraph hC β hκ y' = a (y' + tiltGraph hC β hκ y' • β) :=
  (exists_tiltGraph hC β hκ).choose_spec.2.2 y'

/-- The tilted region is the image of the region under the shear. -/
theorem tilt_mem_aboveGraph_iff {C : ℝ≥0} {a : E d → ℝ} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) (p : ℝ × E d) :
    tilt β p ∈ aboveGraph (tiltGraph hC β hκ) ↔ p ∈ aboveGraph a := by
  have := tiltGraph_lt_iff hC β hκ (p.2 - p.1 • β) p.1
  rw [sub_add_cancel] at this
  exact this.symm

/-- The shear as a continuous linear map. -/
def tiltCLM (β : E d) : (ℝ × E d) →L[ℝ] (ℝ × E d) :=
  (ContinuousLinearMap.fst ℝ ℝ (E d)).prod
    (ContinuousLinearMap.snd ℝ ℝ (E d) - (ContinuousLinearMap.fst ℝ ℝ (E d)).smulRight β)

theorem tiltCLM_apply (β : E d) (p : ℝ × E d) : tiltCLM β p = tilt β p := by
  simp [tiltCLM, tilt]

/-- **The tilted data.** -/
theorem TraceDataDir.toTraceData {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
    {μ : SignedMeasure (ℝ × E d)} (h : TraceDataDir C α a f μ) :
    TraceData (tiltGraph h.lipschitz (dirSlope α) h.transversal)
      (fun q => f (untilt (dirSlope α) q))
      (α.1⁻¹ • μ.map (tiltMEquiv (dirSlope α))) := by
  set β := dirSlope α with hβ
  set ã := tiltGraph h.lipschitz β h.transversal with hã
  have hα := h.pos
  have hlt := tiltGraph_lt_iff h.lipschitz β h.transversal
  have hmem := tilt_mem_aboveGraph_iff h.lipschitz β h.transversal
  refine ⟨tiltGraph_lipschitz h.lipschitz β h.transversal, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurePreserving_untilt β).integrable_comp_of_integrable h.integrable
  · intro q hq
    refine h.zero_below _ ?_
    by_contra hn
    exact absurd ((hlt q.2 q.1).1 (not_le.1 hn)) (not_lt.2 hq)
  · obtain ⟨M, hM⟩ := h.bounded
    refine ⟨(1 + ‖β‖) * M, fun q hq => hM _ ?_⟩
    by_contra hn
    have h1 := norm_tilt_le β (untilt β q)
    rw [tilt_untilt] at h1
    have h2 : ‖untilt β q‖ ≤ M := not_lt.1 hn
    have : ‖q‖ ≤ (1 + ‖β‖) * M :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact absurd hq (not_lt.2 this)
  · intro A hA hdisj
    have hmeas : Measurable (tiltMEquiv β) := (tiltMEquiv β).measurable
    change (α.1⁻¹ • μ.map (tiltMEquiv β)) A = 0
    rw [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hmeas hA]
    have : μ ((tiltMEquiv β) ⁻¹' A) = 0 := by
      refine h.carried _ (hmeas hA) ?_
      rw [Set.disjoint_left]
      intro p hp hpa
      exact (Set.disjoint_left.1 hdisj) hp ((hmem p).2 hpa)
    rw [this, smul_zero]
  · intro ψ hψ hψc hψt
    set φ : ℝ × E d → ℝ := fun p => ψ (tilt β p) with hφ
    have hlin : ContDiff ℝ ∞ (tilt β) :=
      contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul contDiff_const))
    have hφs : ContDiff ℝ ∞ φ := hψ.comp hlin
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph (tiltHomeo β)
    have hφt : tsupport φ ⊆ aboveGraph a := by
      have h1 : tsupport φ ⊆ tilt β ⁻¹' tsupport ψ :=
        closure_minimal (fun p hp => subset_tsupport _ (by simpa [hφ] using hp))
          ((isClosed_tsupport ψ).preimage (continuous_tilt β))
      intro p hp
      exact (hmem p).1 (hψt (h1 hp))
    have key := h.ibp φ hφs hφc hφt
    -- the derivative of `φ` along `α`
    have hder : ∀ p, fderiv ℝ φ p α = α.1 * fderiv ℝ ψ (tilt β p) (1, 0) := fun p => by
      have h1 : HasFDerivAt φ ((fderiv ℝ ψ (tilt β p)).comp (tiltCLM β)) p := by
        have := ((hψ.differentiable (by simp)) (tiltCLM β p)).hasFDerivAt.comp p
          (tiltCLM β).hasFDerivAt
        simpa [hφ, tiltCLM_apply, Function.comp_def] using this
      rw [h1.fderiv, ContinuousLinearMap.comp_apply]
      have h2 : tiltCLM β α = α.1 • ((1 : ℝ), (0 : E d)) := by
        rw [tiltCLM_apply]
        refine Prod.ext ?_ ?_
        · simp [tilt]
        · simp [tilt, hβ, dirSlope, smul_smul, hα.ne']
      rw [h2, map_smul, smul_eq_mul]
    -- bounds
    obtain ⟨B, hB⟩ := hψ.continuous.norm.bounded_above_of_compact_support hψc.norm
    have hψb : ∀ q, |ψ q| ≤ B := fun q => by simpa using hB q
    have hψm : Measurable ψ := hψ.continuous.measurable
    -- change of variables
    have hcv : ∫ q, f (untilt β q) * fderiv ℝ ψ q (1, 0) =
        ∫ p, f p * fderiv ℝ ψ (tilt β p) (1, 0) := by
      have hmp : MeasurePreserving (tiltMEquiv β) volume volume := measurePreserving_tilt β
      have := hmp.integral_comp' (fun q => f (untilt β q) * fderiv ℝ ψ q (1, 0))
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change f (untilt β (tilt β p)) * _ = _
      rw [untilt_tilt]
      rfl
    rw [hcv]
    have hcv2 : ∫ p, f p * fderiv ℝ ψ (tilt β p) (1, 0) = α.1⁻¹ * ∫ p, f p * fderiv ℝ φ p α := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [hder p]
      field_simp
    rw [hcv2, key, jordanIntegral_smul _ _ hψm hψb,
      jordanIntegral_map_equiv' μ (tiltMEquiv β) hψm hψb]
    change _ = -(α.1⁻¹ * jordanIntegral μ φ)
    ring

end

end AnalysisBase.BoundedVariation
