/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTrace
import AnalysisBase.Sobolev.LipschitzTraceLines

/-!
# The trace as a limit of averages along vertical lines

Let `c` be a Lipschitz chart fitting `Ω` at `x ∈ ∂Ω`, with radius `r`. Over the base set
`Y = {y | (y, 0) ∈ B(x, r / 2)}` (in the coordinates `chartCoord c`), the strip
`S_h = {(y, s) | y ∈ Y, 0 < s ≤ h}` lies in `Ω` for `h ≤ r / 2`. For `u ∈ W^{1,p}(Ω)`,
`1 ≤ p < ⊤`, with trace `Tu`,

`∫_{S_h} |u(y, s) - Tu(y, 0)| ≤ h ∫_{S_h} |∇u|`        (`lintegral_strip_sub_trace_le`).

For a function of class `C¹` this is the fundamental theorem of calculus on each vertical line
(the computation of Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 2, proof,
Step 2); for `u ∈ W^{1,p}(Ω)` it follows by density, since both sides are continuous in `u`.
As `h → 0` the right side is `o(h)`: the average of `u` over the segment of length `h` above a
boundary point converges in `L¹` to the trace (`tendsto_lintegral_strip_gradient`).

This is what identifies the trace of continuous functions and of compositions.

## Main definitions

* `LipschitzChart.baseSet`, `LipschitzChart.strip`, `LipschitzChart.base`.

## Main results

* `lintegral_strip_eq`: integrals over the strip are iterated integrals along vertical lines.
* `lintegral_baseSet_le_boundaryMeasure`: `∫_Y g(y, 0) dy ≤ C ∫ g dσ`.
* `ae_boundaryMeasure_of_ae_baseSet`: an almost-everywhere statement on `Y` holds
  `σ`-almost everywhere on `∂Ω ∩ B(x, r / 2)`.
* `lintegral_strip_sub_trace_le`, `tendsto_lintegral_strip_gradient`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions Topology Gradient

namespace AnalysisBase.Domains.LipschitzChart

open AnalysisBase.Sobolev

variable {n : ℕ} (c : LipschitzChart n) (x : Ambient (n + 1))

/-- The base points `y` whose boundary point `(y, 0)` lies in `B(x, r / 2)`. -/
def baseSet : Set (Ambient n) := {y | c.chartCoord (y, 0) ∈ ball x (c.radius / 2)}

/-- The strip of height `h` above the base set. -/
def strip (h : ℝ) : Set (Ambient (n + 1)) := c.chartCoord '' (c.baseSet x ×ˢ Ioc 0 h)

/-- The boundary point below `w` on its vertical line. -/
def base (w : Ambient (n + 1)) : Ambient (n + 1) := c.chartCoord ((c.chartCoordInv w).1, 0)

variable {c x}

theorem isOpen_baseSet : IsOpen (c.baseSet x) :=
  isOpen_ball.preimage (c.continuous_chartCoord.comp (continuous_id.prodMk continuous_const))

theorem measurableSet_strip (h : ℝ) : MeasurableSet (c.strip x h) :=
  c.measurableEmbedding_chartCoord.measurableSet_image.2
    (isOpen_baseSet.measurableSet.prod measurableSet_Ioc)

theorem continuous_base : Continuous c.base :=
  c.continuous_chartCoord.comp ((continuous_fst.comp c.continuous_chartCoordInv).prodMk
    continuous_const)

@[simp]
theorem base_chartCoord (y : Ambient n) (s : ℝ) : c.base (c.chartCoord (y, s)) = c.chartCoord (y, 0)
    := by
  simp [base, chartCoordInv_chartCoord]

theorem strip_mono {h h' : ℝ} (hh : h ≤ h') : c.strip x h ⊆ c.strip x h' :=
  image_mono (prod_mono le_rfl (Ioc_subset_Ioc_right hh))

/-- For `h ≤ r / 2` the strip lies in `Ω ∩ B(x, r)`. -/
theorem strip_subset {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x) {h : ℝ}
    (hh : h ≤ c.radius / 2) : c.strip x h ⊆ Ω ∩ ball x c.radius := by
  rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
  have hB : c.chartCoord (y, s) ∈ ball x c.radius := by
    rw [mem_ball]
    calc dist (c.chartCoord (y, s)) x
        ≤ dist (c.chartCoord (y, s)) (c.chartCoord (y, 0)) + dist (c.chartCoord (y, 0)) x :=
          dist_triangle _ _ _
      _ < s + c.radius / 2 := by
          have hy' : dist (c.chartCoord (y, 0)) x < c.radius / 2 := hy
          rw [c.dist_chartCoord, sub_zero, abs_of_pos hs.1]
          linarith
      _ ≤ c.radius := by linarith [hs.2]
  exact ⟨(c.chartCoord_mem_iff hc hB).2 hs.1, hB⟩

/-- The boundary points over the base set lie on `∂Ω`. -/
theorem chartCoord_zero_mem_frontier {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x)
    {y : Ambient n} (hy : y ∈ c.baseSet x) : c.chartCoord (y, 0) ∈ frontier Ω := by
  have hB : c.chartCoord (y, 0) ∈ ball x c.radius :=
    ball_subset_ball (half_le_self c.radius_pos.le) hy
  have hmem : c.motion (c.chartCoord (y, 0)) ∈
      {y | y.fst = c.graph y.snd} ∩ c.motion '' ball x c.radius := by
    refine ⟨?_, _, hB, rfl⟩
    simp [chartCoord]
  rw [← hc.image_frontier_inter] at hmem
  obtain ⟨w, ⟨hw, -⟩, hwe⟩ := hmem
  rwa [c.motion.injective hwe] at hw

theorem isBounded_baseSet : Bornology.IsBounded (c.baseSet x) := by
  refine ((isCompact_closedBall x c.radius).image
    ((WithLp.continuous_snd 2 ℝ (Ambient n)).comp c.motion.continuous)).isBounded.subset ?_
  intro y hy
  refine ⟨c.chartCoord (y, 0), ball_subset_closedBall
    (ball_subset_ball (half_le_self c.radius_pos.le) hy), ?_⟩
  simp [chartCoord]

theorem volume_baseSet_lt_top : volume (c.baseSet x) < ⊤ := isBounded_baseSet.measure_lt_top

/-- Integrals over the strip are iterated integrals along vertical lines. -/
theorem lintegral_strip_eq {f : Ambient (n + 1) → ℝ≥0∞} (hf : Measurable f) (h : ℝ) :
    ∫⁻ w in c.strip x h, f w = ∫⁻ y in c.baseSet x, ∫⁻ s in Ioc 0 h, f (c.chartCoord (y, s)) := by
  rw [strip, ← c.measurePreserving_chartCoord.setLIntegral_comp_emb
    c.measurableEmbedding_chartCoord, Measure.volume_eq_prod]
  exact setLIntegral_prod _ (hf.comp c.continuous_chartCoord.measurable).aemeasurable

/-- An integrand depending only on the base point: `∫_{S_h} g(base w) dw = h ∫_Y g(y, 0) dy`. -/
theorem lintegral_strip_base {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g) {h : ℝ}
    (hh : 0 ≤ h) :
    ∫⁻ w in c.strip x h, g (c.base w) =
      ENNReal.ofReal h * ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0)) := by
  rw [lintegral_strip_eq (f := fun w => g (c.base w)) (hg.comp continuous_base.measurable)]
  simp only [base_chartCoord, setLIntegral_const, Real.volume_Ioc, sub_zero]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [mul_comm]

/-- The strip has finite volume. -/
theorem volume_strip_lt_top {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x) {h : ℝ}
    (hh : h ≤ c.radius / 2) : volume (c.strip x h) < ⊤ :=
  (measure_mono ((strip_subset hc hh).trans inter_subset_right)).trans_lt measure_ball_lt_top

/-- As `h → 0`, integrals over `S_h` of a function integrable on `S_{r/2}` tend to `0`. -/
theorem tendsto_lintegral_strip {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x)
    {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∫⁻ w in c.strip x (c.radius / 2), g w ≠ ⊤) :
    Tendsto (fun h => ∫⁻ w in c.strip x h, g w) (𝓝[>] 0) (𝓝 0) := by
  have hr : 0 < c.radius / 2 := half_pos c.radius_pos
  have h0 : (0 : ℝ≥0∞) = ∫⁻ w in c.strip x (c.radius / 2), (fun _ => (0 : ℝ≥0∞)) w := by simp
  have key := tendsto_lintegral_filter_of_dominated_convergence
    (μ := volume.restrict (c.strip x (c.radius / 2)))
    (l := 𝓝[>] (0 : ℝ)) (F := fun h => (c.strip x h).indicator g) (f := fun _ => 0) g
    (Eventually.of_forall fun h => hg.indicator (measurableSet_strip h))
    (Eventually.of_forall fun h => Eventually.of_forall fun w => indicator_le_self _ _ w)
    hfin ?_
  · rw [← h0] at key
    refine key.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with h hh
    rw [lintegral_indicator (measurableSet_strip h), Measure.restrict_restrict
      (measurableSet_strip h), inter_eq_left.2 (strip_mono hh.2.le)]
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hw : ∃ h, w ∈ c.strip x h
    · obtain ⟨h, ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩⟩ := hw
      filter_upwards [Ioo_mem_nhdsGT hs.1] with h' hh'
      rw [indicator_of_notMem]
      rintro ⟨⟨y', s'⟩, ⟨-, hs'⟩, he⟩
      have := congrArg c.chartCoordInv he
      rw [chartCoordInv_chartCoord, chartCoordInv_chartCoord] at this
      have hss : s' = s := congrArg Prod.snd this
      linarith [hh'.2, hs'.2]
    · push_neg at hw
      exact Eventually.of_forall fun h => (indicator_of_notMem (hw h) _).symm

end AnalysisBase.Domains.LipschitzChart

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains AnalysisBase.Domains.LipschitzChart

variable {n : ℕ}

/-- The weak gradient of a difference, almost everywhere. -/
theorem w1p_gradient_sub_ae {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : W1p volume Ω p) :
    (TauCeti.W1p.gradient (u - v) : Ambient (n + 1) → Ambient (n + 1))
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        ⇑(TauCeti.W1p.gradient u) - ⇑(TauCeti.W1p.gradient v) := by
  rw [TauCeti.W1p.gradient_sub]
  exact Lp.coeFn_sub _ _

/-- The triangle inequality for extended norms of differences. -/
theorem enorm_sub_le_enorm_sub_add_enorm_sub {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
  simpa [edist_eq_enorm_sub] using edist_triangle a b c

/-! ### From the base set to the boundary and back -/

theorem surfaceConst_ne_zero (n : ℕ) : volume (ball (0 : Ambient n) 1) / 2 ^ n ≠ 0 :=
  ENNReal.div_ne_zero.2 ⟨(measure_ball_pos volume _ one_pos).ne', by simp⟩

/-- `∫_Y g(y, 0) dy ≤ C ∫ g dσ` for measurable `g ≥ 0`, with `C` independent of `g`. -/
theorem exists_lintegral_baseSet_le_boundaryMeasure {Ω : Set (Ambient (n + 1))}
    {c : LipschitzChart n} {x : Ambient (n + 1)} (hc : c.Fits Ω x) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Ambient (n + 1) → ℝ≥0∞, Measurable g →
      ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0)) ≤ C * ∫⁻ z, g z ∂boundaryMeasure Ω := by
  obtain ⟨A, hA, hle⟩ := exists_map_graphPoint_volume_le n
  refine ⟨A * (volume (ball (0 : Ambient n) 1) / 2 ^ n)⁻¹, ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.2 (surfaceConst_ne_zero n)),
    fun g hg => ?_⟩
  set e := c.motion
  have hGm : Measurable (graphPoint c.graph) := (continuous_graphPoint c.continuous_graph).measurable
  set g' : Ambient (n + 1) → ℝ≥0∞ := (frontier Ω).indicator g
  have hg' : Measurable g' := hg.indicator isClosed_frontier.measurableSet
  have hmpH : MeasurePreserving e (μH[(n : ℝ)] : Measure (Ambient (n + 1)))
      (μH[(n : ℝ)] : Measure (ChartSpace n)) :=
    e.toIsometryEquiv.measurePreserving_hausdorffMeasure _
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  calc ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0))
      ≤ ∫⁻ y, g' (e.symm (graphPoint c.graph y)) := by
        have heq : ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0)) =
            ∫⁻ y in c.baseSet x, g' (e.symm (graphPoint c.graph y)) := by
          refine setLIntegral_congr_fun isOpen_baseSet.measurableSet fun y hy => ?_
          rw [← chartCoord_zero]
          exact (indicator_of_mem (chartCoord_zero_mem_frontier hc hy) g).symm
        rw [heq]
        exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, g' (e.symm w) ∂(volume : Measure (Ambient n)).map (graphPoint c.graph) := by
        rw [lintegral_map (f := fun w => g' (e.symm w)) (hg'.comp e.symm.continuous.measurable) hGm]
    _ ≤ ∫⁻ w, g' (e.symm w) ∂(A • (μH[(n : ℝ)] : Measure (ChartSpace n)).restrict
          (range (graphPoint c.graph))) := lintegral_mono' (hle _ c.continuous_graph) le_rfl
    _ ≤ A * ∫⁻ w, g' (e.symm w) ∂(μH[(n : ℝ)] : Measure (ChartSpace n)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = A * ∫⁻ z, g' z ∂(μH[(n : ℝ)] : Measure (Ambient (n + 1))) := by
        rw [← hmpH.lintegral_comp_emb hemb]
        simp
    _ = A * ((volume (ball (0 : Ambient n) 1) / 2 ^ n)⁻¹ * ∫⁻ z, g z ∂boundaryMeasure Ω) := by
        rw [lintegral_boundaryMeasure, ← mul_assoc (volume (ball (0 : Ambient n) 1) / 2 ^ n)⁻¹,
          ENNReal.inv_mul_cancel (surfaceConst_ne_zero n) (surfaceConst_ne_top n), one_mul,
          lintegral_indicator isClosed_frontier.measurableSet]
    _ = A * (volume (ball (0 : Ambient n) 1) / 2 ^ n)⁻¹ * ∫⁻ z, g z ∂boundaryMeasure Ω := by rw [mul_assoc]

/-- An almost-everywhere statement on the base set holds `σ`-almost everywhere on
`∂Ω ∩ B(x, r / 2)`. -/
theorem ae_boundaryMeasure_of_ae_baseSet {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x : Ambient (n + 1)} (hc : c.Fits Ω x) {P : Ambient (n + 1) → Prop}
    (h : ∀ᵐ y ∂(volume : Measure (Ambient n)).restrict (c.baseSet x), P (c.chartCoord (y, 0))) :
    ∀ᵐ z ∂boundaryMeasure Ω, z ∈ ball x (c.radius / 2) → P z := by
  obtain ⟨A, -, hle⟩ := exists_hausdorffMeasure_restrict_range_graphPoint_le n c.lip
  rw [ae_restrict_iff' isOpen_baseSet.measurableSet] at h
  set N := {y | ¬ (y ∈ c.baseSet x → P (c.chartCoord (y, 0)))}
  have hN : volume N = 0 := ae_iff.1 h
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  have hGm : Measurable (graphPoint c.graph) := (continuous_graphPoint c.continuous_graph).measurable
  set e := c.motion
  -- the bad set on the boundary is inside `e⁻¹ (graph over N')`
  have hsub : {z | ¬ (z ∈ ball x (c.radius / 2) → P z)} ∩ frontier Ω ⊆
      e ⁻¹' (graphPoint c.graph '' N') := by
    rintro z ⟨hz, hzf⟩
    simp only [mem_setOf_eq, not_imp] at hz
    have hzB : z ∈ ball x c.radius := ball_subset_ball (half_le_self c.radius_pos.le) hz.1
    have hmem : e z ∈ e '' (frontier Ω ∩ ball x c.radius) := ⟨z, ⟨hzf, hzB⟩, rfl⟩
    rw [hc.image_frontier_inter] at hmem
    set y := (e z).snd
    have hz' : c.chartCoord (y, 0) = z := by
      rw [chartCoord_zero, e.symm_apply_eq]
      apply WithLp.ofLp_injective 2
      exact Prod.ext hmem.1.symm rfl
    refine ⟨y, hNN' ?_, ?_⟩
    · simp only [N, mem_setOf_eq, not_imp]
      refine ⟨?_, ?_⟩
      · change c.chartCoord (y, 0) ∈ ball x (c.radius / 2)
        rw [hz']
        exact hz.1
      · rw [hz']
        exact hz.2
    · rw [← hz', chartCoord_zero, e.apply_symm_apply]
  have hμ : μH[(n : ℝ)] (e ⁻¹' (graphPoint c.graph '' N')) = 0 := by
    have hpre : (μH[(n : ℝ)] : Measure (Ambient (n + 1))) (e ⁻¹' (graphPoint c.graph '' N')) =
        μH[(n : ℝ)] (graphPoint c.graph '' N') :=
      e.toIsometryEquiv.hausdorffMeasure_preimage _ _
    rw [hpre]
    have h1 := (lipschitzWith_graphPoint c.lipschitz).hausdorffMeasure_image_le
      (d := (n : ℝ)) (Nat.cast_nonneg n) N'
    obtain ⟨κ, -, -, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume n
    rw [hκ, hN'0, mul_zero, mul_zero] at h1
    exact le_antisymm h1 bot_le
  rw [ae_iff, boundaryMeasure, Measure.restrict_apply' isClosed_frontier.measurableSet,
    surfaceHausdorff, Measure.smul_apply, smul_eq_mul]
  rw [measure_mono_null hsub hμ, mul_zero]

/-! ### `L¹` bounds by `Lᵖ` norms -/

/-- On a set of finite measure, the `L¹` integral of an `Lᵖ` function is controlled by its
`Lᵖ` norm. -/
theorem lintegral_enorm_le_of_measure_lt_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {S : Set α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z in S, ‖f z‖ₑ ∂μ ≤ μ S ^ (1 - 1 / p.toReal) * eLpNorm f p μ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict S) hp hf.restrict
  rw [eLpNorm_one_eq_lintegral_enorm hf.restrict, Measure.restrict_apply_univ, ENNReal.toReal_one,
    div_one] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _)

/-- The Hölder exponent `1 - 1 / p` is nonnegative for `1 ≤ p` (also for `p = ∞`, where it
is `1`). -/
theorem one_sub_one_div_toReal_nonneg {p : ℝ≥0∞} (hp1 : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have h1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp hp1
  have : 1 / p.toReal ≤ 1 := (div_le_one hpos).2 h1
  linarith

/-- `‖T v‖ₑ ≤ ‖T‖ₑ ‖v‖ₑ` for a continuous linear map. -/
theorem enorm_apply_le_enorm_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (v : E) : ‖T v‖ₑ ≤ ‖T‖ₑ * ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (T.le_opNorm v)

/-! ### The estimate along vertical lines -/

section Core

variable {c : LipschitzChart n} {x : Ambient (n + 1)}

/-- **The estimate for `C¹` functions**: `∫_{S_h} |F(w) - F(base w)| ≤ h ∫_{S_h} |DF|`, by the
fundamental theorem of calculus on each vertical line. -/
theorem lintegral_strip_sub_base_le_of_contDiff {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    {h : ℝ} (hh : 0 ≤ h) :
    ∫⁻ w in c.strip x h, ‖F w - F (c.base w)‖ₑ ≤
      ENNReal.ofReal h * ∫⁻ w in c.strip x h, ‖fderiv ℝ F w‖ₑ := by
  have hm1 : Measurable fun w => ‖F w - F (c.base w)‖ₑ :=
    (hF.continuous.sub (hF.continuous.comp continuous_base)).measurable.enorm
  have hm2 : Measurable fun w => ‖fderiv ℝ F w‖ₑ := (hF.continuous_fderiv one_ne_zero).measurable.enorm
  rw [lintegral_strip_eq hm1, lintegral_strip_eq hm2, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  calc ∫⁻ s in Ioc 0 h, ‖F (c.chartCoord (y, s)) - F (c.base (c.chartCoord (y, s)))‖ₑ
      ≤ ∫⁻ _ in Ioc 0 h, ∫⁻ t in Ioc 0 h, ‖fderiv ℝ F (c.chartCoord (y, t))‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        rw [base_chartCoord]
        have h1 := enorm_sub_le_lintegral_line hF (c.chartCoord (y, 0)) (chartUp c.motion)
          (norm_chartUp c.motion) hs.1.le
        rw [zero_smul, add_zero, ← c.chartCoord_eq_add] at h1
        refine h1.trans ?_
        calc ∫⁻ t in Ioc 0 s, ‖fderiv ℝ F (c.chartCoord (y, 0) + t • chartUp c.motion)‖ₑ
            = ∫⁻ t in Ioc 0 s, ‖fderiv ℝ F (c.chartCoord (y, t))‖ₑ := by
              simp_rw [← c.chartCoord_eq_add]
          _ ≤ ∫⁻ t in Ioc 0 h, ‖fderiv ℝ F (c.chartCoord (y, t))‖ₑ :=
              lintegral_mono_set (Ioc_subset_Ioc_right hs.2)
    _ = ENNReal.ofReal h * ∫⁻ t in Ioc 0 h, ‖fderiv ℝ F (c.chartCoord (y, t))‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

variable {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A sequence of test functions converging to `u` in `W^{1,p}(Ω)`. -/
theorem exists_seq_testToW1p_tendsto (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤) (u : W1p volume Ω p) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ),
      Tendsto (fun k => testToW1p Ω p (φ k)) atTop (𝓝 u) := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_testToW1p hb hΩ hp u)
  choose φ hφ using hs
  exact ⟨φ, by simpa only [hφ] using hlim⟩

set_option maxHeartbeats 4000000 in
-- a long proof with several `Lᵖ` coercions; it elaborates in one block
/-- **The trace is the limit of vertical averages**: for `u ∈ W^{1,p}(Ω)` and `0 ≤ h ≤ r / 2`,
`∫_{S_h} |u(w) - Tu(base w)| dw ≤ h ∫_{S_h} |∇u|`. -/
theorem lintegral_strip_sub_trace_le (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ c.radius / 2)
    (u : W1p volume Ω p) :
    ∫⁻ w in c.strip x h,
        ‖TauCeti.W1p.value u w - lipschitzTrace hb hΩ p u (c.base w)‖ₑ ≤
      ENNReal.ofReal h * ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ := by
  haveI := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  have hp1 : 1 ≤ p := Fact.out
  set S := c.strip x h
  have hSΩ : S ⊆ (Ω : Set (Ambient (n + 1))) := (strip_subset hc hh).trans inter_subset_left
  have hSm : MeasurableSet S := measurableSet_strip h
  set q := 1 - 1 / p.toReal
  set K1 := volume S ^ q
  have hK1 : K1 ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_sub_one_div_toReal_nonneg hp1)
      (volume_strip_lt_top hc hh).ne
  set K2 := (boundaryMeasure (Ω : Set (Ambient (n + 1)))) univ ^ q
  have hK2 : K2 ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_sub_one_div_toReal_nonneg hp1) (measure_ne_top (boundaryMeasure (Ω : Set (Ambient (n + 1)))) univ)
  obtain ⟨Cb, hCb, hbase⟩ := exists_lintegral_baseSet_le_boundaryMeasure hc
  -- `L¹` control on the strip by the `W^{1,p}` norm.
  have hvalS : ∀ v : W1p volume Ω p,
      ∫⁻ w in S, ‖TauCeti.W1p.value v w‖ₑ ≤ K1 * ‖v‖ₑ := by
    intro v
    have h1 := lintegral_enorm_le_of_measure_lt_top (μ := volume.restrict (Ω : Set _)) hp1
      (S := S) (Lp.aestronglyMeasurable (TauCeti.W1p.value v))
    rw [Measure.restrict_restrict hSm, inter_eq_left.2 hSΩ, Measure.restrict_apply hSm,
      inter_eq_left.2 hSΩ, ← Lp.enorm_def] at h1
    exact h1.trans (mul_le_mul_right (enorm_le_enorm_of_norm_le (TauCeti.W1p.norm_value_le v)) _)
  have hgradS : ∀ v : W1p volume Ω p,
      ∫⁻ w in S, ‖TauCeti.W1p.gradient v w‖ₑ ≤ K1 * ‖v‖ₑ := by
    intro v
    have h1 := lintegral_enorm_le_of_measure_lt_top (μ := volume.restrict (Ω : Set _)) hp1
      (S := S) (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v))
    rw [Measure.restrict_restrict hSm, inter_eq_left.2 hSΩ, Measure.restrict_apply hSm,
      inter_eq_left.2 hSΩ, ← Lp.enorm_def] at h1
    exact h1.trans (mul_le_mul_right (enorm_le_enorm_of_norm_le
      (TauCeti.W1p.norm_gradient_le v)) _)
  have htrσ : ∀ v : W1p volume Ω p, ∫⁻ z, ‖(lipschitzTrace hb hΩ p) v z‖ₑ ∂(boundaryMeasure (Ω : Set (Ambient (n + 1)))) ≤ K2 * (‖(lipschitzTrace hb hΩ p)‖ₑ * ‖v‖ₑ) := by
    intro v
    have h1 := lintegral_enorm_le_of_measure_lt_top (μ := (boundaryMeasure (Ω : Set (Ambient (n + 1))))) hp1 (S := univ)
      (Lp.aestronglyMeasurable ((lipschitzTrace hb hΩ p) v))
    rw [Measure.restrict_univ, ← Lp.enorm_def] at h1
    exact h1.trans (mul_le_mul_right (enorm_apply_le_enorm_mul (lipschitzTrace hb hΩ p) v) _)
  -- Approximation by test functions.
  obtain ⟨φ, hφ⟩ := exists_seq_testToW1p_tendsto hb hΩ hp u
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = ENNReal.ofReal h * ∫⁻ w in S, ‖TauCeti.W1p.gradient u w‖ₑ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞, M = K1 + ENNReal.ofReal h * K1 + ENNReal.ofReal h * (Cb * (K2 * ‖(lipschitzTrace hb hΩ p)‖ₑ)) := ⟨_, rfl⟩
  have hM : M ≠ ⊤ := by
    rw [hMdef]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hK1, ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hK1⟩, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hCb (ENNReal.mul_ne_top hK2 enorm_ne_top))⟩
  have hbound : ∀ k, ∫⁻ w in S, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ ≤
      a + M * ‖testToW1p Ω p (φ k) - u‖ₑ := by
    intro k
    generalize φ k = ψ
    have hψ1 : ContDiff ℝ 1 (ψ : Ambient (n + 1) → ℝ) := ψ.contDiff.of_le (by simp)
    have hψc : Continuous (ψ : Ambient (n + 1) → ℝ) := ψ.continuous
    have mv : Measurable (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) :=
      (Lp.stronglyMeasurable _).measurable
    have mt : Measurable ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ) := (Lp.stronglyMeasurable _).measurable
    have mb : Measurable c.base := continuous_base.measurable
    -- the three pieces
    have m1 : Measurable fun w => ‖TauCeti.W1p.value u w - ψ w‖ₑ :=
      (mv.sub hψc.measurable).enorm
    have m2 : Measurable fun w => ‖ψ w - ψ (c.base w)‖ₑ :=
      (hψc.measurable.sub (hψc.measurable.comp mb)).enorm
    have m3 : Measurable fun w => ‖ψ (c.base w) - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ :=
      ((hψc.measurable.sub mt).comp mb).enorm
    have hsplit : ∀ w, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ ≤
        ‖TauCeti.W1p.value u w - ψ w‖ₑ + ‖ψ w - ψ (c.base w)‖ₑ +
          ‖ψ (c.base w) - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ := by
      intro w
      refine (enorm_sub_le_enorm_sub_add_enorm_sub _ (ψ (c.base w)) _).trans ?_
      exact add_le_add_left (enorm_sub_le_enorm_sub_add_enorm_sub _ _ _) _
    -- piece 1
    have hI1 : ∫⁻ w in S, ‖TauCeti.W1p.value u w - ψ w‖ₑ ≤ K1 * ‖(testToW1p Ω p ψ) - u‖ₑ := by
      have hae : ∀ᵐ w ∂volume.restrict S,
          ‖TauCeti.W1p.value u w - ψ w‖ₑ = ‖TauCeti.W1p.value (u - (testToW1p Ω p ψ)) w‖ₑ := by
        refine ae_restrict_of_ae_restrict_of_subset hSΩ ?_
        filter_upwards [TauCeti.W1p.value_sub_ae u (testToW1p Ω p ψ), value_testToW1p_ae (p := p) ψ] with w h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [lintegral_congr_ae hae, ← enorm_neg ((testToW1p Ω p ψ) - u), neg_sub]
      exact hvalS (u - (testToW1p Ω p ψ))
    -- piece 2
    have hI2 : ∫⁻ w in S, ‖ψ w - ψ (c.base w)‖ₑ ≤
        ENNReal.ofReal h * ((∫⁻ w in S, ‖TauCeti.W1p.gradient u w‖ₑ) + K1 * ‖(testToW1p Ω p ψ) - u‖ₑ) := by
      refine (lintegral_strip_sub_base_le_of_contDiff hψ1 h0).trans (mul_le_mul_right ?_ _)
      have hae : ∀ᵐ w ∂volume.restrict S, ‖fderiv ℝ (ψ : Ambient (n + 1) → ℝ) w‖ₑ ≤
          ‖TauCeti.W1p.gradient u w‖ₑ + ‖TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u) w‖ₑ := by
        refine ae_restrict_of_ae_restrict_of_subset hSΩ ?_
        filter_upwards [w1p_gradient_sub_ae (testToW1p Ω p ψ) u, gradient_testToW1p_ae (p := p) ψ]
          with w h1 h2
        rw [h1, Pi.sub_apply, h2]
        have hn : ‖fderiv ℝ (ψ : Ambient (n + 1) → ℝ) w‖ₑ = ‖∇ (ψ : Ambient (n + 1) → ℝ) w‖ₑ := by
          rw [gradient, ← ofReal_norm, ← ofReal_norm,
            LinearIsometryEquiv.norm_map]
        rw [hn]
        calc ‖∇ (ψ : Ambient (n + 1) → ℝ) w‖ₑ
            = ‖TauCeti.W1p.gradient u w + (∇ (ψ : Ambient (n + 1) → ℝ) w -
                TauCeti.W1p.gradient u w)‖ₑ := by rw [add_sub_cancel]
          _ ≤ _ := enorm_add_le _ _
      calc ∫⁻ w in S, ‖fderiv ℝ (ψ : Ambient (n + 1) → ℝ) w‖ₑ
          ≤ ∫⁻ w in S, (‖TauCeti.W1p.gradient u w‖ₑ + ‖TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u) w‖ₑ) :=
            lintegral_mono_ae hae
        _ ≤ (∫⁻ w in S, ‖TauCeti.W1p.gradient u w‖ₑ) +
              ∫⁻ w in S, ‖TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u) w‖ₑ := by
            rw [lintegral_add_left ((Lp.stronglyMeasurable _).measurable.enorm)]
        _ ≤ _ := add_le_add_right (hgradS ((testToW1p Ω p ψ) - u)) _
    -- piece 3
    have hI3 : ∫⁻ w in S, ‖ψ (c.base w) - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ ≤
        ENNReal.ofReal h * (Cb * (K2 * (‖(lipschitzTrace hb hΩ p)‖ₑ * ‖(testToW1p Ω p ψ) - u‖ₑ))) := by
      rw [lintegral_strip_base (g := fun z => ‖ψ z - (lipschitzTrace hb hΩ p) u z‖ₑ)
        ((hψc.measurable.sub mt).enorm) h0]
      refine mul_le_mul_right ((hbase (fun z => ‖ψ z - (lipschitzTrace hb hΩ p) u z‖ₑ)
        ((hψc.measurable.sub mt).enorm)).trans
        (mul_le_mul_right ?_ _)) _
      have hae : ∀ᵐ z ∂(boundaryMeasure (Ω : Set (Ambient (n + 1)))), ‖ψ z - (lipschitzTrace hb hΩ p) u z‖ₑ = ‖(lipschitzTrace hb hΩ p) ((testToW1p Ω p ψ) - u) z‖ₑ := by
        filter_upwards [lipschitzTrace_testToW1p hb hΩ hp ψ, Lp.coeFn_sub ((lipschitzTrace hb hΩ p) (testToW1p Ω p ψ)) ((lipschitzTrace hb hΩ p) u)]
          with z h1 h2
        rw [map_sub, h2, Pi.sub_apply, h1]
      rw [lintegral_congr_ae hae]
      exact htrσ ((testToW1p Ω p ψ) - u)
    calc ∫⁻ w in S, ‖TauCeti.W1p.value u w - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ
        ≤ ∫⁻ w in S, (‖TauCeti.W1p.value u w - ψ w‖ₑ + ‖ψ w - ψ (c.base w)‖ₑ +
            ‖ψ (c.base w) - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ) := lintegral_mono hsplit
      _ = (∫⁻ w in S, ‖TauCeti.W1p.value u w - ψ w‖ₑ) + (∫⁻ w in S, ‖ψ w - ψ (c.base w)‖ₑ) +
            ∫⁻ w in S, ‖ψ (c.base w) - (lipschitzTrace hb hΩ p) u (c.base w)‖ₑ := by
          rw [lintegral_add_left (f := fun w => ‖TauCeti.W1p.value u w - ψ w‖ₑ +
            ‖ψ w - ψ (c.base w)‖ₑ) (m1.add m2), lintegral_add_left m1]
      _ ≤ K1 * ‖(testToW1p Ω p ψ) - u‖ₑ +
            ENNReal.ofReal h * ((∫⁻ w in S, ‖TauCeti.W1p.gradient u w‖ₑ) + K1 * ‖(testToW1p Ω p ψ) - u‖ₑ) +
            ENNReal.ofReal h * (Cb * (K2 * (‖(lipschitzTrace hb hΩ p)‖ₑ * ‖(testToW1p Ω p ψ) - u‖ₑ))) := add_le_add (add_le_add hI1 hI2) hI3
      _ = a + M * ‖(testToW1p Ω p ψ) - u‖ₑ := by
          rw [ha, hMdef]
          ring
  have hlim : Tendsto (fun k => a + M * ‖testToW1p Ω p (φ k) - u‖ₑ) atTop (𝓝 (a + M * 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hM))
    have := (hφ.sub_const u)
    rw [sub_self] at this
    have h2 := (continuous_enorm.tendsto 0).comp this
    rw [enorm_zero] at h2
    exact h2
  rw [mul_zero, add_zero] at hlim
  have hfin := ge_of_tendsto' hlim hbound
  rwa [ha] at hfin

/-- The right side of `lintegral_strip_sub_trace_le` divided by `h` tends to `0`. -/
theorem tendsto_lintegral_strip_gradient
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x) (hp1 : 1 ≤ p) (u : W1p volume Ω p) :
    Tendsto (fun h => ∫⁻ w in c.strip x h, ‖TauCeti.W1p.gradient u w‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_lintegral_strip hc ((Lp.stronglyMeasurable _).measurable.enorm) ?_
  have hS := strip_subset hc (le_refl (c.radius / 2))
  set S := c.strip x (c.radius / 2)
  have h1 := lintegral_enorm_le_of_measure_lt_top (μ := volume.restrict (Ω : Set _)) hp1
    (S := S) (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))
  rw [Measure.restrict_restrict (measurableSet_strip _), inter_eq_left.2
    (hS.trans inter_subset_left)] at h1
  refine (h1.trans_lt ?_).ne
  refine ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top _)
  rw [Measure.restrict_apply (measurableSet_strip _), inter_eq_left.2 (hS.trans inter_subset_left)]
  exact ENNReal.rpow_lt_top_of_nonneg (one_sub_one_div_toReal_nonneg hp1)
    (volume_strip_lt_top hc le_rfl).ne

end Core

end AnalysisBase.Sobolev
