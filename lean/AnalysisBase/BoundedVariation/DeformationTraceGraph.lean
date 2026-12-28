/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceDir
import AnalysisBase.Domains.LipschitzGaussGreen

/-! # Gauss–Green above a Lipschitz graph, in the coordinates `ℝ × E d`

The Lipschitz Gauss–Green formula of `AnalysisBase.Domains` is stated for the model space
`WithLp 2 (ℝ × ℝ^n)`. Here it is transported to `ℝ × E d`, the space of the trace lemma
(`DeformationTraceDir`), and the vertical formula
`∫_{ã y < s} ∂ₛΨ = - ∫ Ψ(ã y, y) dy` is proved by Fubini and the fundamental theorem of calculus.

* `integral_aboveGraph_fderiv`: `∫_{a y < s} DF v = ∫ F(a y, y) (Da(y) v' - v₁) dy`.
* `integral_aboveGraph_vertical`: the vertical case, with no Lipschitz assumption.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **The Gauss–Green formula above a Lipschitz graph in `ℝ × E d`**: for `F` of class `C¹` with
compact support, `∫_{a y < s} DF v = ∫ F(a y, y) (Da(y) v' - v₁) dy`, with `v = (v₁, v')`. -/
theorem integral_aboveGraph_fderiv {a : E d → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a)
    {F : ℝ × E d → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (v : ℝ × E d) :
    ∫ p in aboveGraph a, fderiv ℝ F p v =
      ∫ y, F (a y, y) * (fderiv ℝ a y v.2 - v.1) := by
  set L : ChartSpace d ≃L[ℝ] ℝ × E d := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E d) with hL
  set F' : ChartSpace d → ℝ := fun x => F (L x) with hF'
  have hF's : ContDiff ℝ 1 F' := hF.comp L.contDiff
  have hF'c : HasCompactSupport F' := hFc.comp_homeomorph L.toHomeomorph
  have key := integral_graphRegion_fderiv ha hF's hF'c (WithLp.toLp 2 v)
  have hder : ∀ x : ChartSpace d, fderiv ℝ F' x (WithLp.toLp 2 v) = fderiv ℝ F (L x) v := by
    intro x
    have h1 : HasFDerivAt F' ((fderiv ℝ F (L x)).comp (L : ChartSpace d →L[ℝ] ℝ × E d)) x :=
      ((hF.differentiable (by simp)) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [h1.fderiv]
    rfl
  simp only [hder] at key
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ℝ × E d)) volume volume :=
    WithLp.volume_preserving_toLp ℝ (E d)
  have hpre : (MeasurableEquiv.toLp 2 (ℝ × E d)) ⁻¹' graphRegion a = aboveGraph a := rfl
  have := hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (ℝ × E d)).measurableEmbedding
    (fun x : ChartSpace d => fderiv ℝ F (L x) v) (graphRegion a)
  rw [hpre] at this
  rw [show (∫ p in aboveGraph a, fderiv ℝ F p v) =
    ∫ p in aboveGraph a, fderiv ℝ F (L ((MeasurableEquiv.toLp 2 (ℝ × E d)) p)) v from rfl,
    this, key]
  rfl

/-- A function of compact support vanishes on a vertical line far from the origin. -/
theorem exists_vertical_bound {Ψ : ℝ × E d → ℝ} (hΨc : HasCompactSupport Ψ) (c : ℝ) (y : E d) :
    ∃ M : ℝ, ∀ t : ℝ, M < |t| → Ψ (c + t, y) = 0 := by
  obtain ⟨R, hR⟩ := hΨc.isCompact.isBounded.subset_closedBall (0 : ℝ × E d)
  refine ⟨R + |c|, fun t ht => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := hR h
  rw [mem_closedBall_zero_iff] at h1
  have h2 : ‖(c + t, y)‖ ≥ |c + t| := by
    rw [Prod.norm_def]
    exact le_max_left _ _ |>.trans' (by simp)
  have h3 : |t| ≤ |c + t| + |c| := by
    calc |t| = |(c + t) - c| := by ring_nf
      _ ≤ |c + t| + |c| := abs_sub _ _
  linarith

/-- The fundamental theorem of calculus along a vertical line. -/
theorem integral_Ioi_fderiv_line {Ψ : ℝ × E d → ℝ} (hΨ : ContDiff ℝ 1 Ψ)
    (hΨc : HasCompactSupport Ψ) (c : ℝ) (y : E d) :
    ∫ t in Ioi (0 : ℝ), fderiv ℝ Ψ (c + t, y) (1, 0) = - Ψ (c, y) := by
  have hcont : Continuous fun p => fderiv ℝ Ψ p (1, 0) :=
    (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline : Continuous fun t : ℝ => ((c + t, y) : ℝ × E d) :=
    (continuous_const.add continuous_id).prodMk continuous_const
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Ψ (c + t, y)) (fderiv ℝ Ψ (c + t, y) (1, 0)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((c + t, y) : ℝ × E d)) ((1 : ℝ), (0 : E d)) t :=
      ((hasDerivAt_id t).const_add c).prodMk (hasDerivAt_const t y)
    exact ((hΨ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨M, hM⟩ := exists_vertical_bound hΨc c y
  have hz : ∀ t : ℝ, M < |t| → fderiv ℝ Ψ (c + t, y) (1, 0) = 0 := by
    intro t ht
    have hev : (fun s : ℝ => Ψ (c + s, y)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [this.mem_nhds ht] with s hs using hM s hs
    exact (hder t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hint : IntegrableOn (fun t : ℝ => fderiv ℝ Ψ (c + t, y) (1, 0)) (Ioi 0) := by
    have hc : Continuous fun t : ℝ => fderiv ℝ Ψ (c + t, y) (1, 0) := hcont.comp hline
    have hsp : HasCompactSupport fun t : ℝ => fderiv ℝ Ψ (c + t, y) (1, 0) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun t ht => hz t ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
      · exact lt_of_lt_of_le h (le_abs_self t)
    exact (hc.integrable_of_hasCompactSupport hsp).integrableOn
  have htend : Tendsto (fun t : ℝ => Ψ (c + t, y)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M] with t ht
    exact (hM t (lt_of_lt_of_le ht (le_abs_self t))).symm
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := fun t : ℝ => Ψ (c + t, y))
    (hder 0 |>.continuousAt.continuousWithinAt) (fun t _ => hder t) hint htend
  simpa using this

/-- **The vertical formula above a graph.** For `Ψ` of class `C¹` with compact support and a
continuous `b`, `∫_{b y < s} ∂ₛΨ = - ∫ Ψ(b y, y) dy`. -/
theorem integral_aboveGraph_vertical {b : E d → ℝ} (hb : Continuous b) {Ψ : ℝ × E d → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    ∫ p in aboveGraph b, fderiv ℝ Ψ p (1, 0) = - ∫ y, Ψ (b y, y) := by
  have hcont : Continuous fun p => fderiv ℝ Ψ p (1, 0) :=
    (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport fun p => fderiv ℝ Ψ p (1, 0) :=
    (hΨc.fderiv ℝ).comp_left (g := fun L : (ℝ × E d) →L[ℝ] ℝ => L (1, 0)) (by simp)
  have hint : Integrable fun p => (aboveGraph b).indicator (fun p => fderiv ℝ Ψ p (1, 0)) p :=
    ((hcont.integrable_of_hasCompactSupport hsupp).indicator (measurableSet_aboveGraph hb))
  rw [← integral_indicator (measurableSet_aboveGraph hb), integral_eq_integral_slices b hint,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_Ioi_fderiv_line hΨ hΨc (b y) y, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show (b y + t, y) ∈ aboveGraph b by simp [aboveGraph, ht]),
      indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
  · rw [indicator_of_notMem (show (b y + t, y) ∉ aboveGraph b by
        simp [aboveGraph]; linarith [not_lt.1 ht]),
      indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

end

end AnalysisBase.BoundedVariation
