/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzGraphMeasure
import AnalysisBase.Sobolev.BoxTrace
import AnalysisBase.Sobolev.LipschitzExtensionAux

/-!
# The trace inequality for `C¹` functions in one Lipschitz chart

Let `c` be a Lipschitz chart fitting `Ω` at `x` (`LipschitzChart.Fits`): its rigid motion `e`
maps `Ω ∩ B`, `B = ball x r`, onto the region above the graph of the Lipschitz function `φ`,
intersected with `e '' B`. For `F` of class `C¹` supported in `B` and `1 ≤ p < ⊤`,
`∫_{∂Ω} |F|^p dH^n ≤ C ∫_Ω (|F|^p + |DF|^p)`, with `C` depending on `p`, `n` and the Lipschitz
constant of `φ` only (Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1, Steps 1
and 2).

Evans flattens the boundary by `(t, y) ↦ (t - φ y, y)` and proves the flat estimate along the
normal lines; we do the same computation directly on the vertical lines `t ↦ (t, y)`, `t ≥ φ y`,
which the flattening maps to the normal lines of the half-space:

1. along each line, `|F(φ y, y)|^p ≤ 2^(p-1) ∫_{φ y}^{φ y + 1} (|F|^p + |∂ₜF|^p) dt`
   (`BoxTrace.interval_c1_endpoint_bound`, Brezis, Theorem 8.8, estimate (5));
2. integrating in `y` (Fubini), the right side is at most `2^(p-1) ∫_Ω (|F|^p + |DF|^p)`;
3. the Hausdorff measure on the graph is at most a constant times the image of Lebesgue measure
   under `y ↦ (φ y, y)` (`exists_hausdorffMeasure_restrict_range_graphPoint_le`).

## Main results

* `enorm_rpow_le_lintegral_Ioc`: the one-dimensional estimate of Step 1.
* `exists_lintegral_frontier_le_of_fits`: the local trace inequality.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

/-- Comparison of extended norms from comparison of norms. -/
theorem enorm_le_enorm_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a : E} {b : F} (h : ‖a‖ ≤ ‖b‖) : ‖a‖ₑ ≤ ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-! ### One dimension -/

/-- Step 1 along one line: for `g` of class `C¹` on `ℝ`, `1 ≤ p`,
`|g a|^p ≤ 2^(p-1) ∫_a^{a+1} (|g|^p + |g'|^p)`. -/
theorem enorm_rpow_le_lintegral_Ioc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {p : ℝ} (hp : 1 ≤ p)
    (a : ℝ) :
    ‖g a‖ₑ ^ p ≤ ENNReal.ofReal (2 ^ (p - 1)) *
      ∫⁻ t in Ioc a (a + 1), (‖g t‖ₑ ^ p + ‖deriv g t‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hab : a < a + 1 := by linarith
  have h := interval_c1_endpoint_bound hab hp hg.contDiffOn
  simp only [add_sub_cancel_left, inv_one, one_mul, Real.one_rpow] at h
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hi1 : IntegrableOn (fun t => |g t| ^ p) (Icc a (a + 1)) :=
    ((hgc.abs.rpow_const fun _ => Or.inr hp0).continuousOn).integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun t => |deriv g t| ^ p) (Icc a (a + 1)) :=
    ((hdc.abs.rpow_const fun _ => Or.inr hp0).continuousOn).integrableOn_compact isCompact_Icc
  have henorm : ∀ s : ℝ, ‖s‖ₑ ^ p = ENNReal.ofReal (|s| ^ p) := fun s => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg s) hp0]
  calc ‖g a‖ₑ ^ p = ENNReal.ofReal (|g a| ^ p) := henorm _
    _ ≤ ENNReal.ofReal (2 ^ (p - 1) * ((∫ t in Icc a (a + 1), |g t| ^ p) +
          ∫ t in Icc a (a + 1), |deriv g t| ^ p)) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal (∫ t in Icc a (a + 1), |g t| ^ p) +
          ENNReal.ofReal (∫ t in Icc a (a + 1), |deriv g t| ^ p)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
          (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)
          (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)]
    _ = ENNReal.ofReal (2 ^ (p - 1)) *
          ∫⁻ t in Ioc a (a + 1), (‖g t‖ₑ ^ p + ‖deriv g t‖ₑ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun _ => by positivity),
          ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => by positivity)]
        congr 1
        rw [setLIntegral_congr Ioc_ae_eq_Icc, lintegral_add_left (hgc.measurable.enorm.pow_const p)]
        simp only [henorm]

/-! ### Vertical lines in a chart -/

section Chart

variable {n : ℕ}

/-- The upward unit vector of a chart motion `e`: the preimage of the first coordinate vector. -/
def chartUp (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n) : Ambient (n + 1) :=
  e.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))

theorem norm_chartUp (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n) : ‖chartUp e‖ = 1 := by
  rw [chartUp, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

/-- The vertical line through `(0, y)` is a line with direction `chartUp e`. -/
theorem symm_toLp_eq (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n) (t : ℝ) (y : Ambient n) :
    e.symm (WithLp.toLp 2 (t, y)) = e.symm (WithLp.toLp 2 (0, y)) + t • chartUp e := by
  have h : (WithLp.toLp 2 (t, y) : ChartSpace n) =
      WithLp.toLp 2 (0, y) + t • WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp
  rw [h]
  have := e.symm.map_vadd (WithLp.toLp 2 (0, y))
    (t • (WithLp.toLp 2 ((1 : ℝ), (0 : Ambient n)) : ChartSpace n))
  rw [vadd_eq_add, vadd_eq_add] at this
  rw [add_comm (WithLp.toLp 2 (0, y) : ChartSpace n), this,
    add_comm (e.symm.linearIsometryEquiv _)]
  congr 1
  rw [chartUp, map_smul]
  rfl

/-- Restriction of a `C¹` function to a line and its derivative. -/
theorem contDiff_line {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (z v : Ambient (n + 1)) :
    ContDiff ℝ 1 fun t : ℝ => F (z + t • v) :=
  hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem deriv_line {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (z v : Ambient (n + 1))
    (t : ℝ) : deriv (fun s : ℝ => F (z + s • v)) t = fderiv ℝ F (z + t • v) v := by
  have hd : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F (z + t • v)) (z + t • v) :=
    (hF.differentiable one_ne_zero _).hasFDerivAt
  exact (hF'.comp_hasDerivAt t hd).deriv

theorem enorm_deriv_line_le {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    (z v : Ambient (n + 1)) (hv : ‖v‖ = 1) (t : ℝ) :
    ‖deriv (fun s : ℝ => F (z + s • v)) t‖ₑ ≤ ‖fderiv ℝ F (z + t • v)‖ₑ := by
  rw [deriv_line hF]
  have := (fderiv ℝ F (z + t • v)).le_opNorm v
  rw [hv, mul_one] at this
  exact enorm_le_enorm_of_norm_le this

/-- The function `|F|^p + |DF|^p`, the integrand of the Sobolev norm. -/
def sobolevDensity (F : Ambient (n + 1) → ℝ) (p : ℝ) (z : Ambient (n + 1)) : ℝ≥0∞ :=
  ‖F z‖ₑ ^ p + ‖fderiv ℝ F z‖ₑ ^ p

theorem measurable_sobolevDensity {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (p : ℝ) :
    Measurable (sobolevDensity F p) :=
  (hF.continuous.measurable.enorm.pow_const p).add
    ((hF.continuous_fderiv one_ne_zero).measurable.enorm.pow_const p)

theorem sobolevDensity_eq_zero_of_notMem {F : Ambient (n + 1) → ℝ} {p : ℝ} (hp : 0 < p)
    {z : Ambient (n + 1)} (hz : z ∉ tsupport F) : sobolevDensity F p z = 0 := by
  have h1 : F z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h2 : fderiv ℝ F z = 0 := fderiv_of_notMem_tsupport ℝ hz
  simp [sobolevDensity, h1, h2, ENNReal.zero_rpow_of_pos hp]

/-- **The trace inequality in one chart** (Evans, §5.5, Theorem 1, Steps 1 and 2). If the chart
`c` fits the open set `Ω` at `x` and `1 ≤ p`, there is a finite `C` such that for every `F` of
class `C¹` supported in the chart ball, `∫_{∂Ω} |F|^p dμH[n] ≤ C ∫_Ω (|F|^p + |DF|^p)`. -/
theorem exists_lintegral_frontier_le_of_fits {Ω : Set (Ambient (n + 1))} (hΩ : IsOpen Ω)
    {x : Ambient (n + 1)} {c : LipschitzChart n} (hc : c.Fits Ω x) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Ambient (n + 1) → ℝ, ContDiff ℝ 1 F →
      tsupport F ⊆ ball x c.radius →
      ∫⁻ z in frontier Ω, ‖F z‖ₑ ^ p ∂μH[(n : ℝ)] ≤ C * ∫⁻ z in Ω, sobolevDensity F p z := by
  obtain ⟨A, hA, hAle⟩ := exists_hausdorffMeasure_restrict_range_graphPoint_le n c.lip
  refine ⟨A * ENNReal.ofReal (2 ^ (p - 1)), ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,
    fun F hF hsupp => ?_⟩
  set e := c.motion with he
  set φ := c.graph with hφdef
  have hp0 : 0 < p := by linarith
  have hφc : Continuous φ := c.continuous_graph
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmpH : MeasurePreserving e (μH[(n : ℝ)] : Measure (Ambient (n + 1)))
      (μH[(n : ℝ)] : Measure (ChartSpace n)) :=
    e.toIsometryEquiv.measurePreserving_hausdorffMeasure _
  have hmpv : MeasurePreserving e (volume : Measure (Ambient (n + 1)))
      (volume : Measure (ChartSpace n)) := measurePreserving_affineIsometryEquiv e
  have hFm : Measurable fun w : ChartSpace n => ‖F (e.symm w)‖ₑ ^ p :=
    (hF.continuous.comp e.symm.continuous).measurable.enorm.pow_const p
  have hGm : Measurable (graphPoint φ) := (continuous_graphPoint hφc).measurable
  have hrange : MeasurableSet (range (graphPoint φ)) :=
    (isClosed_range_graphPoint hφc).measurableSet
  -- Step 3: from the frontier to the graph, then to the parameter space.
  have h1 : ∫⁻ z in frontier Ω, ‖F z‖ₑ ^ p ∂μH[(n : ℝ)] ≤
      ∫⁻ z in e ⁻¹' range (graphPoint φ), ‖F z‖ₑ ^ p ∂μH[(n : ℝ)] := by
    rw [← lintegral_indicator isClosed_frontier.measurableSet,
      ← lintegral_indicator (hrange.preimage e.continuous.measurable)]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ frontier Ω
    · by_cases hFz : F z = 0
      · rw [indicator_of_mem hz, hFz, enorm_zero, ENNReal.zero_rpow_of_pos hp0]
        exact zero_le
      · have hzB : z ∈ ball x c.radius := hsupp (subset_tsupport _ hFz)
        have hmem : e z ∈ e '' (frontier Ω ∩ ball x c.radius) := ⟨z, ⟨hz, hzB⟩, rfl⟩
        rw [hc.image_frontier_inter] at hmem
        have hz' : z ∈ e ⁻¹' range (graphPoint φ) := by
          rw [mem_preimage, range_graphPoint]
          exact hmem.1
        rw [indicator_of_mem hz, indicator_of_mem hz']
    · rw [indicator_of_notMem hz]
      exact zero_le
  have h2 : ∫⁻ z in e ⁻¹' range (graphPoint φ), ‖F z‖ₑ ^ p ∂μH[(n : ℝ)] =
      ∫⁻ w in range (graphPoint φ), ‖F (e.symm w)‖ₑ ^ p ∂μH[(n : ℝ)] := by
    rw [← hmpH.setLIntegral_comp_preimage_emb hemb]
    simp
  have h3 : ∫⁻ w in range (graphPoint φ), ‖F (e.symm w)‖ₑ ^ p ∂μH[(n : ℝ)] ≤
      A * ∫⁻ y, ‖F (e.symm (graphPoint φ y))‖ₑ ^ p := by
    calc ∫⁻ w in range (graphPoint φ), ‖F (e.symm w)‖ₑ ^ p ∂μH[(n : ℝ)]
        ≤ ∫⁻ w, ‖F (e.symm w)‖ₑ ^ p ∂(A • (volume : Measure (Ambient n)).map (graphPoint φ)) :=
          lintegral_mono' (hAle φ c.lipschitz) le_rfl
      _ = A * ∫⁻ y, ‖F (e.symm (graphPoint φ y))‖ₑ ^ p := by
          rw [lintegral_smul_measure, lintegral_map hFm hGm, smul_eq_mul]
  -- Step 1 on each vertical line.
  set S := sobolevDensity F p with hS
  have h4 : ∀ y : Ambient n, ‖F (e.symm (graphPoint φ y))‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1)) *
        ∫⁻ t in Ioc (φ y) (φ y + 1), S (e.symm (WithLp.toLp 2 (t, y))) := by
    intro y
    set z := e.symm (WithLp.toLp 2 (0, y))
    have hline : ∀ t : ℝ, e.symm (WithLp.toLp 2 (t, y)) = z + t • chartUp e :=
      fun t => symm_toLp_eq e t y
    have h := enorm_rpow_le_lintegral_Ioc (contDiff_line hF z (chartUp e)) hp (φ y)
    have hG : e.symm (graphPoint φ y) = z + φ y • chartUp e := hline (φ y)
    rw [hG]
    refine h.trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t _ => ?_) _)
    rw [hline t, hS, sobolevDensity]
    exact add_le_add_right (ENNReal.rpow_le_rpow
      (enorm_deriv_line_le hF z (chartUp e) (norm_chartUp e) t) hp0.le) _
  -- Step 2: the lines above the graph, near the chart, lie in `Ω`.
  set K : ChartSpace n → ℝ≥0∞ := (e '' Ω).indicator fun w => S (e.symm w) with hK
  have hΩe : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ
  have hKm : Measurable K :=
    ((measurable_sobolevDensity hF p).comp e.symm.continuous.measurable).indicator
      hΩe.measurableSet
  have h5 : ∀ y : Ambient n, ∫⁻ t in Ioc (φ y) (φ y + 1), S (e.symm (WithLp.toLp 2 (t, y))) ≤
      ∫⁻ t, K (WithLp.toLp 2 (t, y)) := by
    intro y
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Ioc (φ y) (φ y + 1)
    · rw [indicator_of_mem ht]
      by_cases h0 : S (e.symm (WithLp.toLp 2 (t, y))) = 0
      · rw [h0]
        exact zero_le
      · have hB : e.symm (WithLp.toLp 2 (t, y)) ∈ ball x c.radius := by
          by_contra hnot
          exact h0 (sobolevDensity_eq_zero_of_notMem hp0 fun h => hnot (hsupp h))
        have hmem : (WithLp.toLp 2 (t, y) : ChartSpace n) ∈
            graphRegion φ ∩ e '' ball x c.radius :=
          ⟨ht.1, e.symm (WithLp.toLp 2 (t, y)), hB, e.apply_symm_apply _⟩
        rw [← hc] at hmem
        have hmem' : (WithLp.toLp 2 (t, y) : ChartSpace n) ∈ e '' Ω :=
          image_mono inter_subset_left hmem
        rw [hK, indicator_of_mem hmem']
    · rw [indicator_of_notMem ht]
      exact zero_le
  have h6 : ∫⁻ y, ∫⁻ t, K (WithLp.toLp 2 (t, y)) = ∫⁻ w, K w := by
    rw [← (WithLp.volume_preserving_toLp ℝ (Ambient n)).lintegral_comp hKm]
    rw [Measure.volume_eq_prod]
    exact (lintegral_prod_symm (fun q => K (WithLp.toLp 2 q))
      (hKm.comp (WithLp.measurable_toLp 2 (ℝ × Ambient n))).aemeasurable).symm
  have h7 : ∫⁻ w, K w = ∫⁻ z in Ω, S z := by
    rw [hK, lintegral_indicator hΩe.measurableSet,
      ← hmpv.setLIntegral_comp_preimage_emb hemb, e.injective.preimage_image]
    simp
  calc ∫⁻ z in frontier Ω, ‖F z‖ₑ ^ p ∂μH[(n : ℝ)]
      ≤ A * ∫⁻ y, ‖F (e.symm (graphPoint φ y))‖ₑ ^ p := h1.trans (h2.le.trans h3)
    _ ≤ A * ∫⁻ y, ENNReal.ofReal (2 ^ (p - 1)) *
          ∫⁻ t in Ioc (φ y) (φ y + 1), S (e.symm (WithLp.toLp 2 (t, y))) :=
        mul_le_mul_right (lintegral_mono h4) _
    _ = A * (ENNReal.ofReal (2 ^ (p - 1)) *
          ∫⁻ y, ∫⁻ t in Ioc (φ y) (φ y + 1), S (e.symm (WithLp.toLp 2 (t, y)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ A * (ENNReal.ofReal (2 ^ (p - 1)) * ∫⁻ y, ∫⁻ t, K (WithLp.toLp 2 (t, y))) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono h5) _) _
    _ = A * ENNReal.ofReal (2 ^ (p - 1)) * ∫⁻ z in Ω, S z := by
        rw [h6, h7, mul_assoc]

end Chart

end AnalysisBase.Sobolev
