/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzArea
import AnalysisBase.Spec.Domains.OutwardNormal
import AnalysisBase.Sobolev.LipschitzExtensionAux
import AnalysisBase.Sobolev.LipschitzTraceInequality
import AnalysisBase.Sobolev.LipschitzTraceTop

/-!
# The outward unit normal and the Gauss–Green theorem on bounded Lipschitz domains

On a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary there is a Borel outward unit normal `ν`
(`IsOutwardNormal`), unique almost everywhere on `∂Ω`, and `∫_Ω ∂_i φ = ∫_{∂Ω} φ ν_i dS` for every
`φ` of class `C¹` (Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2, Theorem 1, for
`C¹` boundaries; Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised
ed., §4.3, Theorem 4.6 and §5.8, Theorem 5.16 with the Remark after it, for Lipschitz ones).

The proof is elementary. Above the graph of `γ` the derivative in `y` of
`y ↦ ∫_{γ y}^∞ F(t, y) dt` has integral zero, which with the fundamental theorem of calculus on
vertical lines gives the formula on the region above the graph; the area formula turns the integral
in `y` into a surface integral. Two charts give the same normal almost everywhere, since both
represent the same volume integrals. A partition of unity gives the global formula.

## Main results

* `integral_graphRegion_fderiv`: the formula above a Lipschitz graph.
* `integral_fderiv_eq_of_fits`: the formula for functions supported in a chart ball.
* `exists_isOutwardNormal`, `IsOutwardNormal.ae_eq`, `IsOutwardNormal.ae_norm_eq_one`.
* `integral_fderiv_apply_eq_integral_boundaryMeasure`: `∫_Ω Dφ v = ∫_{∂Ω} φ ⟪ν, v⟫ dS`.
* `integral_fderiv_eq_integral_boundaryMeasure`: `∫_Ω ∂_i φ = ∫_{∂Ω} φ ν_i dS`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal Gradient InnerProductSpace Topology ContDiff Manifold

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

variable {n : ℕ}

/-! ### The normal of a chart -/

theorem norm_graphNormal (γ : Ambient n → ℝ) (y : Ambient n) : ‖graphNormal γ y‖ = 1 := by
  have h : ‖(WithLp.toLp 2 (-1, ∇ γ y) : ChartSpace n)‖ = √(1 + ‖∇ γ y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (-1, ∇ γ y) : ChartSpace n)),
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hpos : 0 < √(1 + ‖∇ γ y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [graphNormal, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, h,
    inv_mul_cancel₀ hpos.ne']

theorem LipschitzChart.norm_outwardNormal (c : LipschitzChart n) (x : Ambient (n + 1)) :
    ‖c.outwardNormal x‖ = 1 := by
  rw [LipschitzChart.outwardNormal, LinearIsometryEquiv.norm_map, norm_graphNormal]

theorem measurable_gradient (γ : Ambient n → ℝ) : Measurable (∇ γ) :=
  (InnerProductSpace.toDual ℝ (Ambient n)).symm.continuous.measurable.comp (measurable_fderiv ℝ γ)

theorem measurable_graphNormal (γ : Ambient n → ℝ) : Measurable (graphNormal γ) := by
  have h := measurable_gradient γ
  refine (((h.norm.pow_const 2).const_add 1).sqrt.inv).smul ?_
  exact (WithLp.measurable_toLp 2 (ℝ × Ambient n)).comp (measurable_const.prodMk h)

theorem LipschitzChart.measurable_outwardNormal (c : LipschitzChart n) :
    Measurable c.outwardNormal :=
  c.motion.linearIsometryEquiv.symm.continuous.measurable.comp
    ((measurable_graphNormal c.graph).comp
      ((WithLp.continuous_snd 2 ℝ (Ambient n)).comp c.motion.continuous).measurable)

/-- `⟪(-1, ∇γ)/J, w⟫ J = Dγ w' - w₁`. -/
theorem areaFactor_mul_inner_graphNormal (γ : Ambient n → ℝ) (y : Ambient n) (w : ChartSpace n) :
    areaFactor γ y * ⟪graphNormal γ y, w⟫_ℝ = fderiv ℝ γ y w.snd - w.fst := by
  have hpos : 0 < √(1 + ‖∇ γ y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [areaFactor_eq_sqrt_gradient, graphNormal, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul, WithLp.prod_inner_apply]
  change ⟪(-1 : ℝ), w.fst⟫_ℝ + ⟪∇ γ y, w.snd⟫_ℝ = _
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  simp
  ring

/-! ### The formula above a Lipschitz graph -/

/-- The point `(γ y + s, y)`, at height `s` above the graph. -/
def abovePoint (γ : Ambient n → ℝ) (s : ℝ) (y : Ambient n) : ChartSpace n :=
  WithLp.toLp 2 (γ y + s, y)

theorem continuous_abovePoint {γ : Ambient n → ℝ} (hγ : Continuous γ) :
    Continuous fun p : ℝ × Ambient n => abovePoint γ p.1 p.2 :=
  (WithLp.prod_continuous_toLp 2 ℝ (Ambient n)).comp
    (((hγ.comp continuous_snd).add continuous_fst).prodMk continuous_snd)

theorem abovePoint_eq_add (γ : Ambient n → ℝ) (s : ℝ) (y : Ambient n) :
    abovePoint γ s y = graphPoint γ y + s • WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [abovePoint, graphPoint]
  · simp [abovePoint, graphPoint]

theorem lipschitzWith_abovePoint {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) (s : ℝ) :
    LipschitzWith (1 + K) (abovePoint γ s) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [abovePoint_eq_add, abovePoint_eq_add, dist_add_right]
  exact (lipschitzWith_graphPoint hγ).dist_le_mul y z

/-- Fubini on the region above a graph, in the height `s` above the graph. -/
theorem integral_graphRegion_eq {γ : Ambient n → ℝ} (hγ : Continuous γ) {g : ChartSpace n → ℝ}
    (hg : Integrable g) :
    ∫ x in graphRegion γ, g x = ∫ y, ∫ s in Ioi (0 : ℝ), g (abovePoint γ s y) := by
  have hm : MeasurableSet (graphRegion γ) := (isOpen_graphRegion hγ).measurableSet
  have hmp := WithLp.volume_preserving_toLp ℝ (Ambient n)
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × Ambient n)) :=
    (MeasurableEquiv.toLp 2 (ℝ × Ambient n)).measurableEmbedding
  have hint : Integrable (fun p : ℝ × Ambient n =>
      (graphRegion γ).indicator g (WithLp.toLp 2 p)) :=
    (hmp.integrable_comp_emb hemb).2 (hg.indicator hm)
  rw [← integral_indicator hm, ← hmp.integral_comp hemb, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : (fun t : ℝ => (graphRegion γ).indicator g (WithLp.toLp 2 (t, y))) =
      (Ioi (γ y)).indicator fun t => g (WithLp.toLp 2 (t, y)) := by
    funext t
    by_cases ht : γ y < t
    · rw [indicator_of_mem (show t ∈ Ioi (γ y) from ht),
        indicator_of_mem (show (WithLp.toLp 2 (t, y) : ChartSpace n) ∈ graphRegion γ from ht)]
    · rw [indicator_of_notMem (show t ∉ Ioi (γ y) from ht),
        indicator_of_notMem (show (WithLp.toLp 2 (t, y) : ChartSpace n) ∉ graphRegion γ from ht)]
  change ∫ t, (graphRegion γ).indicator g (WithLp.toLp 2 (t, y)) =
    ∫ s in Ioi (0 : ℝ), g (abovePoint γ s y)
  rw [h1, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (γ y)).indicator fun t => g (WithLp.toLp 2 (t, y))) (γ y)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show γ y + s ∈ Ioi (γ y) by simpa using hs),
      indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    rfl
  · rw [indicator_of_notMem (show γ y + s ∉ Ioi (γ y) by simpa using hs),
      indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]

/-- The integral of a line derivative of a compactly supported Lipschitz function vanishes. -/
theorem integral_lineDeriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {H : E → ℝ} {C : ℝ≥0} (hH : LipschitzWith C H)
    (hc : HasCompactSupport H) (v : E) : ∫ x, lineDeriv ℝ H x v ∂μ = 0 := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ) (LipschitzWith.const (1 : ℝ)) hH hc
    (-v)
  have h0 : ∀ x : E, lineDeriv ℝ (fun _ : E => (1 : ℝ)) x (-v) = 0 := fun x => by
    simp [lineDeriv]
  simp only [h0, zero_mul, integral_zero, neg_neg, mul_one] at h
  exact h.symm

/-- **The Gauss–Green formula above a Lipschitz graph**: for `F` of class `C¹` with compact
support, `∫_{γ y < t} DF v = ∫ F(γ y, y) (Dγ y v' - v₁) dy`, `v = (v₁, v')`. -/
theorem integral_graphRegion_fderiv {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {F : ChartSpace n → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (v : ChartSpace n) :
    ∫ x in graphRegion γ, fderiv ℝ F x v =
      ∫ y, F (graphPoint γ y) * (fderiv ℝ γ y v.snd - v.fst) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hF one_ne_zero
  obtain ⟨R, hR0, hR⟩ := hFc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ChartSpace n)
  have hFz : ∀ x : ChartSpace n, R < ‖x‖ → F x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hx)
  set M : ℝ := |γ 0| + K * R with hM
  set S : ℝ := R + M + 1 with hS
  have hS0 : 0 < S := by
    have : 0 ≤ M := by positivity
    positivity
  have hγc := hγ.continuous
  have hsq : ∀ x : ChartSpace n, ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := fun x =>
    WithLp.prod_norm_sq_eq_of_L2 x
  have hsnd : ∀ x : ChartSpace n, ‖x.snd‖ ≤ ‖x‖ := fun x =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hfst : ∀ x : ChartSpace n, ‖x.fst‖ ≤ ‖x‖ := fun x =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hfar : ∀ y : Ambient n, R < ‖y‖ → ∀ s, R < ‖abovePoint γ s y‖ := fun y hy s =>
    hy.trans_le (hsnd (abovePoint γ s y))
  have htop : ∀ y : Ambient n, ∀ s, S ≤ s → R < ‖abovePoint γ s y‖ := by
    intro y s hs
    by_cases hy : R < ‖y‖
    · exact hfar y hy s
    have hγy : |γ y| ≤ M := by
      have h := hγ.dist_le_mul y 0
      rw [Real.dist_eq, dist_zero_right] at h
      have h2 : (K : ℝ) * ‖y‖ ≤ K * R := mul_le_mul_of_nonneg_left (not_lt.1 hy) K.2
      calc |γ y| = |(γ y - γ 0) + γ 0| := by rw [sub_add_cancel]
        _ ≤ |γ y - γ 0| + |γ 0| := abs_add_le _ _
        _ ≤ M := by rw [hM]; linarith
    have h1 : R < γ y + s := by
      have := neg_abs_le (γ y)
      linarith
    refine h1.trans_le ((le_abs_self _).trans ?_)
    exact hfst (abovePoint γ s y)
  have hDz : ∀ x : ChartSpace n, R < ‖x‖ → fderiv ℝ F x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR (tsupport_fderiv_subset ℝ h)
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hx)
  have hDc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hcontD : ∀ (y : Ambient n) (w : ChartSpace n),
      Continuous fun s : ℝ => fderiv ℝ F (abovePoint γ s y) w := fun y w =>
    (hDc.comp ((continuous_abovePoint hγc).comp (continuous_id.prodMk continuous_const))).clm_apply
      continuous_const
  have hcontF : ∀ y : Ambient n, Continuous fun s : ℝ => F (abovePoint γ s y) := fun y =>
    hF.continuous.comp ((continuous_abovePoint hγc).comp (continuous_id.prodMk continuous_const))
  set H : Ambient n → ℝ := fun y => ∫ s in Ioc 0 S, F (abovePoint γ s y) with hH
  have hHint : ∀ y, IntegrableOn (fun s => F (abovePoint γ s y)) (Ioc 0 S) := fun y =>
    (hcontF y).integrableOn_Ioc
  have hvol : volume.real (Ioc (0 : ℝ) S) = S := by
    rw [Real.volume_real_Ioc_of_le hS0.le, sub_zero]
  have hHlip : LipschitzWith (S.toNNReal * (L * (1 + K))) H := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, hH]
    dsimp only
    rw [← integral_sub (hHint y) (hHint z)]
    have hb : ∀ s ∈ Ioc (0 : ℝ) S, ‖F (abovePoint γ s y) - F (abovePoint γ s z)‖ ≤
        (L * (1 + K) : ℝ≥0) * dist y z := fun s _ => by
      rw [← dist_eq_norm]
      exact (hL.comp (lipschitzWith_abovePoint hγ s)).dist_le_mul y z
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hb).trans_eq ?_
    rw [hvol]
    push_cast
    rw [Real.coe_toNNReal S hS0.le]
    ring
  have hHc : HasCompactSupport H := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Ambient n) R) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    have : ∀ s, F (abovePoint γ s y) = 0 := fun s => hFz _ (hfar y hy s)
    simp [hH, this]
  set e₁ : ChartSpace n := WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n)) with he₁
  -- the integral of the vertical derivative
  have hvert : ∀ y, ∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) e₁ = -F (graphPoint γ y) := by
    intro y
    have hd : ∀ s : ℝ, HasDerivAt (fun s => F (abovePoint γ s y))
        (fderiv ℝ F (abovePoint γ s y) e₁) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => graphPoint γ y + s • e₁) e₁ s := by
        simpa using ((hasDerivAt_id s).smul_const e₁).const_add (graphPoint γ y)
      have h2 : (fun s : ℝ => abovePoint γ s y) = fun s => graphPoint γ y + s • e₁ :=
        funext fun s => abovePoint_eq_add γ s y
      rw [← h2] at h1
      exact ((hF.differentiable one_ne_zero) (abovePoint γ s y)).hasFDerivAt.comp_hasDerivAt s h1
    rw [← intervalIntegral.integral_of_le hS0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((hcontD y e₁).intervalIntegrable _ _), hFz _ (htop y S le_rfl), zero_sub]
    congr 2
    rw [abovePoint_eq_add, zero_smul, add_zero]
  -- the derivative of `H` where `γ` is differentiable
  have hder : ∀ᵐ y : Ambient n, lineDeriv ℝ H y v.snd =
      (∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) v) -
        F (graphPoint γ y) * (fderiv ℝ γ y v.snd - v.fst) := by
    filter_upwards [hγ.ae_differentiableAt] with y hy
    set a : ℝ := fderiv ℝ γ y v.snd with ha
    set w : ChartSpace n := WithLp.toLp 2 (a, v.snd) with hw
    have hline : HasDerivAt (fun t : ℝ => γ (y + t • v.snd)) a 0 :=
      hy.hasFDerivAt.hasLineDerivAt v.snd
    have hpt : ∀ s : ℝ, HasDerivAt (fun t : ℝ => abovePoint γ s (y + t • v.snd)) w 0 := by
      intro s
      have h2 : HasDerivAt (fun t : ℝ => y + t • v.snd) v.snd 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.snd).const_add y
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hline.add_const s).prodMk h2)
    have h0 : y + (0 : ℝ) • v.snd = y := by simp
    have hcomp : ∀ s : ℝ, HasDerivAt (fun t : ℝ => F (abovePoint γ s (y + t • v.snd)))
        (fderiv ℝ F (abovePoint γ s y) w) 0 := by
      intro s
      have h := ((hF.differentiable one_ne_zero)
        (abovePoint γ s (y + (0 : ℝ) • v.snd))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpt s)
      rwa [h0] at h
    have hlipt : ∀ s : ℝ, LipschitzWith (L * (1 + K) * ‖v.snd‖₊)
        (fun t : ℝ => F (abovePoint γ s (y + t • v.snd))) := by
      intro s
      have h1 : LipschitzWith ‖v.snd‖₊ (fun t : ℝ => y + t • v.snd) := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm, mul_comm, dist_eq_norm]
      exact (hL.comp (lipschitzWith_abovePoint hγ s)).comp h1
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume.restrict (Ioc (0 : ℝ) S)) (x₀ := (0 : ℝ)) (s := univ)
      (F := fun t s => F (abovePoint γ s (y + t • v.snd)))
      (F' := fun s => fderiv ℝ F (abovePoint γ s y) w)
      (bound := fun _ => (L * (1 + K) * ‖v.snd‖₊ : ℝ≥0))
      univ_mem
      (Eventually.of_forall fun t => (hcontF (y + t • v.snd)).aestronglyMeasurable)
      (by rw [h0]; exact hHint y)
      (hcontD y w).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        simpa only [Real.nnabs_of_nonneg, NNReal.coe_nonneg, Real.toNNReal_coe]
          using (hlipt s).lipschitzOnWith)
      (integrable_const _)
      (Eventually.of_forall hcomp)).2
    have hval : lineDeriv ℝ H y v.snd = ∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) w :=
      hmain.deriv
    have hwv : w = v + (a - v.fst) • e₁ := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [hw, he₁]
      · simp [hw, he₁]
    rw [hval, hwv]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [integral_add (hcontD y v).integrableOn_Ioc
      ((hcontD y e₁).integrableOn_Ioc.const_mul _), integral_const_mul, hvert]
    ring
  -- integrate
  have hDint : Integrable fun x => fderiv ℝ F x v :=
    (hDc.clm_apply continuous_const).integrable_of_hasCompactSupport (hFc.fderiv_apply ℝ v)
  have hinner : ∀ y, ∫ s in Ioi (0 : ℝ), fderiv ℝ F (abovePoint γ s y) v =
      ∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) v := by
    intro y
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun s hs => ?_)
    have hsS : S ≤ s := by
      by_contra h
      exact hs.2 ⟨hs.1, (not_le.1 h).le⟩
    rw [hDz _ (htop y s hsS)]
    rfl
  have hbint : Integrable fun y => F (graphPoint γ y) * (fderiv ℝ γ y v.snd - v.fst) := by
    have hFG : Integrable fun y => F (graphPoint γ y) := by
      refine (hF.continuous.comp (continuous_graphPoint hγc)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Ambient n) R) fun y hy => ?_
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hFz _ (hy.trans_le (hsnd (graphPoint γ y)))
    refine hFG.mul_bdd (c := K * ‖v.snd‖ + ‖v.fst‖)
      (((measurable_fderiv_apply_const ℝ γ v.snd).sub_const _).aestronglyMeasurable)
      (Eventually.of_forall fun y => (norm_sub_le _ _).trans (add_le_add ?_ le_rfl))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hγ) (norm_nonneg _))
  have hDHint : Integrable fun y => ∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) v := by
    have : Continuous fun y => ∫ s in Ioc 0 S, fderiv ℝ F (abovePoint γ s y) v := by
      have h2 : Continuous fun p : Ambient n × ℝ => fderiv ℝ F (abovePoint γ p.2 p.1) v :=
        (hDc.comp ((continuous_abovePoint hγc).comp continuous_swap)).clm_apply continuous_const
      simp_rw [← intervalIntegral.integral_of_le hS0.le]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 S
    refine this.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Ambient n) R) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    have : ∀ s, fderiv ℝ F (abovePoint γ s y) = 0 := fun s => hDz _ (hfar y hy s)
    simp [this]
  have hzero := integral_lineDeriv_eq_zero (μ := (volume : Measure (Ambient n))) hHlip hHc v.snd
  rw [integral_congr_ae hder, integral_sub hDHint hbint, sub_eq_zero] at hzero
  rw [integral_graphRegion_eq hγc hDint, ← hzero]
  exact integral_congr_ae (Eventually.of_forall hinner)

/-! ### Functions supported in a chart ball -/

/-- The surface measure on the part of the boundary in a chart ball, as an image measure. -/
theorem boundaryMeasure_restrict_ball_of_fits {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (h : c.Fits Ω x₀) :
    (boundaryMeasure Ω).restrict (ball x₀ c.radius) =
      ((volume.withDensity fun y => ENNReal.ofReal (areaFactor c.graph y)).map
        fun y => c.motion.symm (graphPoint c.graph y)).restrict (ball x₀ c.radius) := by
  have hX : Measurable fun y => c.motion.symm (graphPoint c.graph y) :=
    (c.motion.symm.continuous.comp (continuous_graphPoint c.lipschitz.continuous)).measurable
  refine Measure.ext fun A hA => ?_
  have hAB : MeasurableSet (A ∩ ball x₀ c.radius) := hA.inter measurableSet_ball
  have h1 := lintegral_boundaryMeasure_ball_of_fits h (g := A.indicator 1)
    (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA, Measure.restrict_apply hA] at h1
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, h1, Measure.map_apply hX hAB,
    withDensity_apply _ (hX hAB), ← lintegral_indicator (hX hAB)]
  refine lintegral_congr fun y => ?_
  rw [indicator_indicator, ← areaFactor_eq_sqrt_gradient]
  change (ball x₀ c.radius ∩ A).indicator 1 (c.motion.symm (graphPoint c.graph y)) *
    ENNReal.ofReal (areaFactor c.graph y) = _
  rw [inter_comm]
  by_cases hy : c.motion.symm (graphPoint c.graph y) ∈ A ∩ ball x₀ c.radius
  · rw [indicator_of_mem hy, indicator_of_mem
      (show y ∈ (fun y => c.motion.symm (graphPoint c.graph y)) ⁻¹' (A ∩ ball x₀ c.radius) from
        hy), Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hy, indicator_of_notMem
      (show y ∉ (fun y => c.motion.symm (graphPoint c.graph y)) ⁻¹' (A ∩ ball x₀ c.radius) from
        hy), zero_mul]

/-- The surface integral of a function vanishing outside a chart ball, in the chart. -/
theorem integral_boundaryMeasure_of_fits {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (h : c.Fits Ω x₀) {g : Ambient (n + 1) → ℝ} (hg : Measurable g)
    (hsupp : ∀ x ∉ ball x₀ c.radius, g x = 0) :
    ∫ x, g x ∂boundaryMeasure Ω =
      ∫ y, areaFactor c.graph y * g (c.motion.symm (graphPoint c.graph y)) := by
  have hX : Measurable fun y => c.motion.symm (graphPoint c.graph y) :=
    (c.motion.symm.continuous.comp (continuous_graphPoint c.lipschitz.continuous)).measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    boundaryMeasure_restrict_ball_of_fits h,
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    integral_map hX.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_areaFactor _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (zero_le_one.trans (one_le_areaFactor _ _))]

/-- **The Gauss–Green formula for functions supported in a chart ball**, with the normal of the
chart. -/
theorem integral_fderiv_eq_of_fits {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (h : c.Fits Ω x₀) {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball x₀ c.radius) (v : Ambient (n + 1)) :
    ∫ x in Ω, fderiv ℝ φ x v =
      ∫ x, φ x * ⟪c.outwardNormal x, v⟫_ℝ ∂boundaryMeasure Ω := by
  set e := c.motion with he
  set A := e.linearIsometryEquiv with hA
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ c.radius)
      ((subset_tsupport φ).trans (hsupp.trans ball_subset_closedBall))
  set F : ChartSpace n → ℝ := fun w => φ (e.symm w) with hFdef
  have hsymm : ∀ w, e.symm w = A.symm (w - e 0) := by
    intro w
    have h1 : e (e.symm w) = A (e.symm w) + e 0 :=
      congrFun (affineIsometryEquiv_eq e) (e.symm w)
    rw [e.apply_symm_apply] at h1
    rw [← eq_sub_of_add_eq h1.symm, A.symm_apply_apply]
  have hds : ∀ w, HasFDerivAt (fun w => e.symm w)
      (A.symm.toContinuousLinearEquiv : ChartSpace n →L[ℝ] Ambient (n + 1)) w := by
    intro w
    have : (fun w => e.symm w) = fun w => A.symm (w - e 0) := funext hsymm
    rw [this]
    exact A.symm.toContinuousLinearEquiv.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const (e 0))
  have hF : ContDiff ℝ 1 F := by
    refine hφ.comp ?_
    have : (e.symm : ChartSpace n → Ambient (n + 1)) =
        fun w => A.symm.toContinuousLinearEquiv (w - e 0) := funext hsymm
    rw [this]
    exact A.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hFc : HasCompactSupport F := hφc.comp_homeomorph e.symm.toHomeomorph
  have hDF : ∀ x, fderiv ℝ F (e x) (A v) = fderiv ℝ φ x v := by
    intro x
    have h1 : HasFDerivAt F ((fderiv ℝ φ x).comp
        (A.symm.toContinuousLinearEquiv : ChartSpace n →L[ℝ] Ambient (n + 1))) (e x) := by
      have h2 := ((hφ.differentiable one_ne_zero) (e.symm (e x))).hasFDerivAt.comp (e x) (hds (e x))
      rwa [e.symm_apply_apply] at h2
    rw [h1.fderiv]
    simp
  have hDφ0 : ∀ x ∉ ball x₀ c.radius, fderiv ℝ φ x v = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      fun h => hx (hsupp (tsupport_fderiv_subset ℝ h))]
    rfl
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving e volume volume := measurePreserving_affineIsometryEquiv e
  have hLHS : ∫ x in Ω, fderiv ℝ φ x v = ∫ w in graphRegion c.graph, fderiv ℝ F w (A v) := by
    have h1 : ∫ x in Ω, fderiv ℝ φ x v = ∫ x in Ω ∩ ball x₀ c.radius, fderiv ℝ φ x v := by
      rw [← setIntegral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball x₀ c.radius
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hDφ0 x hx
    have h2 : ∫ x in Ω ∩ ball x₀ c.radius, fderiv ℝ φ x v =
        ∫ w in e '' (Ω ∩ ball x₀ c.radius), fderiv ℝ F w (A v) := by
      rw [hmp.setIntegral_image_emb hemb]
      simp only [hDF]
    have h3 : ∫ w in graphRegion c.graph ∩ e '' ball x₀ c.radius, fderiv ℝ F w (A v) =
        ∫ w in graphRegion c.graph, fderiv ℝ F w (A v) := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_graphRegion c.continuous_graph).measurableSet inter_subset_left
        fun w hw => ?_).symm
      have hw' : e.symm w ∉ ball x₀ c.radius := fun h =>
        hw.2 ⟨hw.1, _, h, e.apply_symm_apply w⟩
      have := hDF (e.symm w)
      rw [e.apply_symm_apply] at this
      rw [this, hDφ0 _ hw']
    rw [h1, h2, h, h3]
  have hRHS : ∫ x, φ x * ⟪c.outwardNormal x, v⟫_ℝ ∂boundaryMeasure Ω =
      ∫ y, F (graphPoint c.graph y) * (fderiv ℝ c.graph y (A v).snd - (A v).fst) := by
    rw [integral_boundaryMeasure_of_fits h]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hn : ⟪c.outwardNormal (e.symm (graphPoint c.graph y)), v⟫_ℝ =
          ⟪graphNormal c.graph y, A v⟫_ℝ := by
        rw [LipschitzChart.outwardNormal, ← he, ← hA, e.apply_symm_apply,
          ← A.inner_map_map, A.apply_symm_apply]
        rfl
      dsimp only
      rw [← he, hn, ← areaFactor_mul_inner_graphNormal]
      change _ = φ (e.symm (graphPoint c.graph y)) * _
      ring
    · exact hφ.continuous.measurable.mul
        (c.measurable_outwardNormal.inner measurable_const)
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), zero_mul]
  rw [hLHS, hRHS]
  exact integral_graphRegion_fderiv c.lipschitz hF hFc (A v)

/-! ### The outward unit normal -/

variable {Ω : Opens (Ambient (n + 1))}

/-- Two fitting charts give the same normal almost everywhere on the part of the boundary lying in
both chart balls. -/
theorem LipschitzChart.Fits.ae_outwardNormal_eq
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {c d : LipschitzChart n} {x₀ z₀ : Ambient (n + 1)}
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x₀) (hd : d.Fits (Ω : Set (Ambient (n + 1))) z₀) :
    ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
      x ∈ ball x₀ c.radius → x ∈ ball z₀ d.radius → c.outwardNormal x = d.outwardNormal x := by
  have := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  set σ := boundaryMeasure (Ω : Set (Ambient (n + 1))) with hσ
  set U : Set (Ambient (n + 1)) := ball x₀ c.radius ∩ ball z₀ d.radius with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hint : ∀ (a : LipschitzChart n) (i : Fin (n + 1)) (g : Ambient (n + 1) → ℝ),
      Continuous g → HasCompactSupport g →
      Integrable (fun x => g x * ⟪a.outwardNormal x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) σ := by
    intro a i g hg hgc
    refine (hg.integrable_of_hasCompactSupport hgc).mul_bdd (c := 1)
      (a.measurable_outwardNormal.inner measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [a.norm_outwardNormal, PiLp.norm_single, norm_one, mul_one]
  have hcoord : ∀ i : Fin (n + 1), ∀ᵐ x ∂σ, x ∈ U →
      ⟪c.outwardNormal x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ -
        ⟪d.outwardNormal x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by
    intro i
    have hbd : ∀ a : LipschitzChart n, Integrable
        (fun x => ⟪a.outwardNormal x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) σ := by
      intro a
      refine Integrable.of_bound
        (a.measurable_outwardNormal.inner measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [a.norm_outwardNormal, PiLp.norm_single, norm_one, mul_one]
    refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hbd c).sub (hbd d)).locallyIntegrable.locallyIntegrableOn U) fun g hg hgc hgU => ?_
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have h1 := integral_fderiv_eq_of_fits hc hg1 (hgU.trans inter_subset_left)
      (EuclideanSpace.single i (1 : ℝ))
    have h2 := integral_fderiv_eq_of_fits hd hg1 (hgU.trans inter_subset_right)
      (EuclideanSpace.single i (1 : ℝ))
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hint c i g hg1.continuous hgc) (hint d i g hg1.continuous hgc), ← hσ] at *
    rw [← h1, ← h2, sub_self]
  filter_upwards [ae_all_iff.2 hcoord] with x hx hxc hxd
  refine PiLp.ext fun i => ?_
  have := sub_eq_zero.1 (hx i ⟨hxc, hxd⟩)
  simpa [EuclideanSpace.inner_single_right] using this

/-- The normal given by the first chart of a list whose ball contains the point. -/
def listNormal (c : Ambient (n + 1) → LipschitzChart n) :
    List (Ambient (n + 1)) → Ambient (n + 1) → Ambient (n + 1)
  | [], _ => EuclideanSpace.single 0 1
  | a :: l, x =>
    open Classical in
    if x ∈ ball a (c a).radius then (c a).outwardNormal x else listNormal c l x

theorem measurable_listNormal (c : Ambient (n + 1) → LipschitzChart n)
    (l : List (Ambient (n + 1))) : Measurable (listNormal c l) := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact Measurable.ite measurableSet_ball (c a).measurable_outwardNormal ih

theorem norm_listNormal (c : Ambient (n + 1) → LipschitzChart n) (l : List (Ambient (n + 1)))
    (x : Ambient (n + 1)) : ‖listNormal c l x‖ = 1 := by
  induction l with
  | nil => simp [listNormal]
  | cons a l ih =>
    simp only [listNormal]
    split_ifs
    · exact (c a).norm_outwardNormal x
    · exact ih

theorem listNormal_eq {c : Ambient (n + 1) → LipschitzChart n} {l : List (Ambient (n + 1))}
    {x v : Ambient (n + 1)} (hex : ∃ a ∈ l, x ∈ ball a (c a).radius)
    (h : ∀ a ∈ l, x ∈ ball a (c a).radius → (c a).outwardNormal x = v) :
    listNormal c l x = v := by
  induction l with
  | nil => simp at hex
  | cons a l ih =>
    simp only [listNormal]
    split_ifs with ha
    · exact h a List.mem_cons_self ha
    · refine ih ?_ fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨b, hb, hxb⟩ := hex
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hxb ha
      · exact ⟨b, hb, hxb⟩

/-- **Existence of the outward unit normal** of a bounded open set with Lipschitz boundary: a Borel
field of unit vectors which in every fitting chart is `(-1, ∇γ) / √(1 + |∇γ|²)`, rotated back,
almost everywhere on the part of the boundary in the chart ball. -/
theorem exists_isOutwardNormal (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ ν : Ambient (n + 1) → Ambient (n + 1),
      IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν ∧ ∀ x, ‖ν x‖ = 1 := by
  classical
  obtain ⟨t, c, K, hc, hcov⟩ := exists_finite_chart_cover hb hΩ
  set c' : Ambient (n + 1) → LipschitzChart n := fun a =>
    if h : a ∈ frontier (Ω : Set (Ambient (n + 1))) then c ⟨a, h⟩
    else ⟨(splitFirst n).toAffineIsometryEquiv, 0, 0, 1, LipschitzWith.const 0, one_pos⟩ with hc'
  have hc'v : ∀ a : frontier (Ω : Set (Ambient (n + 1))), c' a = c a := fun a => by
    simp [hc', a.2]
  set l : List (Ambient (n + 1)) := t.toList.map Subtype.val with hl
  have hfit : ∀ a ∈ l, (c' a).Fits (Ω : Set (Ambient (n + 1))) a := by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
    rw [hc'v]
    exact (hc b (Finset.mem_toList.1 hb')).1
  refine ⟨listNormal c' l, ⟨measurable_listNormal c' l, fun d z₀ hd => ?_⟩, norm_listNormal c' l⟩
  have hae : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ∀ a ∈ l.toFinset,
      x ∈ ball a (c' a).radius → x ∈ ball z₀ d.radius →
        (c' a).outwardNormal x = d.outwardNormal x := by
    refine (eventually_all_finset _).2 fun a ha => ?_
    exact (hfit a (List.mem_toFinset.1 ha)).ae_outwardNormal_eq hb hΩ hd
  have hfr : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
      x ∈ frontier (Ω : Set (Ambient (n + 1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hae, hfr] with x hx hxf hxd
  refine listNormal_eq ?_ fun a ha hxa => hx a (List.mem_toFinset.2 ha) hxa hxd
  obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.1 (hcov hxf)
  refine ⟨b, List.mem_map.2 ⟨b, Finset.mem_toList.2 hbt, rfl⟩, ?_⟩
  rw [hc'v]
  exact hxb

/-- An outward unit normal has norm one almost everywhere on the boundary. -/
theorem IsOutwardNormal.ae_norm_eq_one (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν) :
    ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ‖ν x‖ = 1 := by
  obtain ⟨t, c, K, hc, hcov⟩ := exists_finite_chart_cover hb hΩ
  have hae : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ∀ a ∈ t,
      x ∈ ball (a : Ambient (n + 1)) (c a).radius → ν x = (c a).outwardNormal x :=
    (eventually_all_finset _).2 fun a ha => hν.2 (c a) a (hc a ha).1
  have hfr : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
      x ∈ frontier (Ω : Set (Ambient (n + 1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hae, hfr] with x hx hxf
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (hcov hxf)
  rw [hx a hat hxa, (c a).norm_outwardNormal]

/-- The outward unit normal is unique almost everywhere on the boundary. -/
theorem IsOutwardNormal.ae_eq (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν₁ ν₂ : Ambient (n + 1) → Ambient (n + 1)}
    (h₁ : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν₁)
    (h₂ : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν₂) :
    ν₁ =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] ν₂ := by
  obtain ⟨t, c, K, hc, hcov⟩ := exists_finite_chart_cover hb hΩ
  have hae : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ∀ a ∈ t,
      x ∈ ball (a : Ambient (n + 1)) (c a).radius → ν₁ x = ν₂ x := by
    refine (eventually_all_finset _).2 fun a ha => ?_
    filter_upwards [h₁.2 (c a) a (hc a ha).1, h₂.2 (c a) a (hc a ha).1] with x e1 e2 hx
    rw [e1 hx, e2 hx]
  have hfr : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
      x ∈ frontier (Ω : Set (Ambient (n + 1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hae, hfr] with x hx hxf
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (hcov hxf)
  exact hx a hat hxa

/-! ### The Gauss–Green theorem -/

/-- `φ ⟪ν, v⟫` is integrable on the boundary for continuous `φ` and an outward unit normal `ν`. -/
theorem IsOutwardNormal.integrable_mul_inner
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)
    {φ : Ambient (n + 1) → ℝ} (hφ : Continuous φ) (v : Ambient (n + 1)) :
    Integrable (fun x => φ x * ⟪ν x, v⟫_ℝ) (boundaryMeasure (Ω : Set (Ambient (n + 1)))) := by
  have := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  have hcomp : IsCompact (closure (Ω : Set (Ambient (n + 1)))) := hb.isCompact_closure
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound
    (hφ.measurable.mul (hν.1.inner measurable_const)).aestronglyMeasurable (M * ‖v‖) ?_
  have hcl : ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
      x ∈ closure (Ω : Set (Ambient (n + 1))) :=
    ae_boundaryMeasure_of_forall_mem_closure fun _ h => h
  filter_upwards [hν.ae_norm_eq_one hb hΩ, hcl] with x hx hxc
  rw [norm_mul]
  refine mul_le_mul (hM x hxc) ((norm_inner_le_norm _ _).trans_eq (by rw [hx, one_mul]))
    (norm_nonneg _) ((norm_nonneg _).trans (hM x hxc))

/-- **The Gauss–Green theorem on a bounded Lipschitz domain**, in a direction `v`:
`∫_Ω Dφ v = ∫_{∂Ω} φ ⟪ν, v⟫ dS` for `φ` of class `C¹` on `ℝ^(n+1)`. -/
theorem integral_fderiv_apply_eq_integral_boundaryMeasure
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (v : Ambient (n + 1)) :
    ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ φ x v =
      ∫ x, φ x * ⟪ν x, v⟫_ℝ ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  classical
  set σ := boundaryMeasure (Ω : Set (Ambient (n + 1))) with hσ
  have hcomp : IsCompact (closure (Ω : Set (Ambient (n + 1)))) := hb.isCompact_closure
  -- every point of the closure has a bounded neighbourhood on which the formula holds
  have hloc : ∀ z ∈ closure (Ω : Set (Ambient (n + 1))), ∃ U : Set (Ambient (n + 1)),
      IsOpen U ∧ Bornology.IsBounded U ∧ z ∈ U ∧ ∀ g : Ambient (n + 1) → ℝ, ContDiff ℝ 1 g →
        tsupport g ⊆ U → ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ g x v =
          ∫ x, g x * ⟪ν x, v⟫_ℝ ∂σ := by
    intro z hz
    by_cases hzΩ : z ∈ (Ω : Set (Ambient (n + 1)))
    · refine ⟨Ω, Ω.isOpen, hb, hzΩ, fun g hg hsupp => ?_⟩
      have hgc : HasCompactSupport g :=
        hcomp.of_isClosed_subset (isClosed_tsupport g) (hsupp.trans subset_closure)
      obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg one_ne_zero
      have h1 : ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ g x v = ∫ x, fderiv ℝ g x v := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ g)
          fun h => hx (hsupp (tsupport_fderiv_subset ℝ h))]
        rfl
      have h2 : ∫ x, fderiv ℝ g x v = 0 := by
        rw [← integral_lineDeriv_eq_zero (μ := (volume : Measure (Ambient (n + 1)))) hL hgc v]
        exact integral_congr_ae (Eventually.of_forall fun x =>
          (((hg.differentiable one_ne_zero) x).lineDeriv_eq_fderiv).symm)
      have h3 : ∫ x, g x * ⟪ν x, v⟫_ℝ ∂σ = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hfr : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (Ambient (n + 1))) :=
          ae_restrict_mem isClosed_frontier.measurableSet
        filter_upwards [hfr] with x hx
        rw [Ω.isOpen.frontier_eq] at hx
        rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hsupp h), zero_mul, Pi.zero_apply]
      rw [h1, h2, h3]
    · have hzf : z ∈ frontier (Ω : Set (Ambient (n + 1))) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hz, hzΩ⟩
      obtain ⟨c, hc⟩ := hΩ z hzf
      refine ⟨ball z c.radius, isOpen_ball, isBounded_ball, mem_ball_self c.radius_pos,
        fun g hg hsupp => ?_⟩
      rw [integral_fderiv_eq_of_fits hc hg hsupp v]
      refine integral_congr_ae ?_
      filter_upwards [hν.2 c z hc] with x hx
      by_cases hxb : x ∈ ball z c.radius
      · rw [hx hxb]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hxb (hsupp h), zero_mul, zero_mul]
  choose U hUo hUb hzU hU using fun z : closure (Ω : Set (Ambient (n + 1))) => hloc z z.2
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUo
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU _⟩)
  have hcov : closure (Ω : Set (Ambient (n + 1))) ⊆ ⋃ i : t, U i := fun z hz => by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Ambient (n + 1))) isClosed_closure (fun i : t => U i) (fun i => hUo _) hcov
  have hfs : ∀ i, ContDiff ℝ 1 (f i) := fun i =>
    ((f i).contMDiff.contDiff).of_le (by exact_mod_cast le_top)
  set g : t → Ambient (n + 1) → ℝ := fun i x => f i x * φ x with hg
  have hgs : ∀ i, ContDiff ℝ 1 (g i) := fun i => (hfs i).mul hφ
  have hgsupp : ∀ i, tsupport (g i) ⊆ U i := fun i => (tsupport_mul_subset_left).trans (hf i)
  have hgc : ∀ i, HasCompactSupport (g i) := fun i =>
    (hUb i).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      ((hgsupp i).trans subset_closure)
  have hsum : ∀ x ∈ closure (Ω : Set (Ambient (n + 1))), ∑ i, g i x = φ x := by
    intro x hx
    have h1 := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h1
    simp only [hg, ← Finset.sum_mul, h1, one_mul]
  have hD : ∀ x ∈ (Ω : Set (Ambient (n + 1))), fderiv ℝ φ x v = ∑ i, fderiv ℝ (g i) x v := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] fun y => ∑ i, g i y := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact (hsum y (subset_closure hy)).symm
    rw [hev.fderiv_eq, fderiv_fun_sum fun i _ => ((hgs i).differentiable one_ne_zero) x,
      sum_apply]
  have hint : ∀ i, IntegrableOn (fun x => fderiv ℝ (g i) x v) (Ω : Set (Ambient (n + 1))) :=
    fun i => (((hgs i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.integrable_of_hasCompactSupport ((hgc i).fderiv_apply ℝ v)).integrableOn
  rw [setIntegral_congr_fun Ω.isOpen.measurableSet hD, integral_finsetSum _ fun i _ => hint i]
  rw [Finset.sum_congr rfl fun (i : t) _ => hU i (g i) (hgs i) (hgsupp i),
    ← integral_finsetSum _ fun i _ => hν.integrable_mul_inner hb hΩ (hgs i).continuous v]
  refine integral_congr_ae ?_
  have hcl : ∀ᵐ x ∂σ, x ∈ closure (Ω : Set (Ambient (n + 1))) :=
    ae_boundaryMeasure_of_forall_mem_closure fun _ h => h
  filter_upwards [hcl] with x hx
  rw [← Finset.sum_mul, hsum x hx]

/-- **The Gauss–Green theorem on a bounded Lipschitz domain** (Evans, Appendix C.2, Theorem 1;
Evans and Gariepy, §5.8, Theorem 5.16): for `φ` of class `C¹` on `ℝ^(n+1)` and an outward unit
normal `ν`, `∂_i φ` is integrable on `Ω`, `φ ν_i` on `∂Ω`, and `∫_Ω ∂_i φ = ∫_{∂Ω} φ ν_i dS`. -/
theorem integral_fderiv_eq_integral_boundaryMeasure
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
        (Ω : Set (Ambient (n + 1))) ∧
      Integrable (fun x => φ x * ν x i) (boundaryMeasure (Ω : Set (Ambient (n + 1)))) ∧
      ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x, φ x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  have e : ∀ x, ⟪ν x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ν x i := fun x => by
    simp [EuclideanSpace.inner_single_right]
  refine ⟨?_, ?_, ?_⟩
  · exact (((hφ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
  · simpa only [e] using
      hν.integrable_mul_inner hb hΩ hφ.continuous (EuclideanSpace.single i (1 : ℝ))
  · simpa only [e] using integral_fderiv_apply_eq_integral_boundaryMeasure hb hΩ hν hφ
      (EuclideanSpace.single i (1 : ℝ))

end AnalysisBase.Domains
