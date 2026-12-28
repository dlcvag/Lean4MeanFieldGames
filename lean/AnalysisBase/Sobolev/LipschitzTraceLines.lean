/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceChart

/-!
# Coordinates above a Lipschitz graph

For a Lipschitz chart `c` with motion `e` and graph `φ`, the map
`chartCoord c : ℝ^n × ℝ → ℝ^(n+1)`, `(y, s) ↦ e⁻¹ (φ y + s, y)`, is a homeomorphism preserving
Lebesgue measure: it is the inverse of the flattening `(t, y) ↦ (t - φ y, y)` of Evans, *Partial
Differential Equations*, 2nd ed., §5.4 and §5.5, read in the chart. The point `chartCoord c (y, s)`
lies at height `s` above the boundary point `chartCoord c (y, 0)`, on the vertical line through it.

## Main results

* `chartCoord`, `measurePreserving_chartCoord`, `chartCoord_add`.
* `chartCoord_mem_iff`: in a fitting chart, near `x`, `chartCoord c (y, s) ∈ Ω` iff `0 < s`.
* `enorm_sub_le_lintegral_line`: `|F(z + b v) - F(z + a v)| ≤ ∫_a^b |DF(z + t v)| dt` for
  `F` of class `C¹` and `‖v‖ = 1`.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ}

/-! ### The fundamental theorem of calculus along a line -/

/-- For `F` of class `C¹`, `‖v‖ = 1` and `a ≤ b`,
`|F(z + b v) - F(z + a v)| ≤ ∫_a^b ‖DF(z + t v)‖ dt`. -/
theorem enorm_sub_le_lintegral_line {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    (z v : Ambient (n + 1)) (hv : ‖v‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    ‖F (z + b • v) - F (z + a • v)‖ₑ ≤ ∫⁻ t in Ioc a b, ‖fderiv ℝ F (z + t • v)‖ₑ := by
  set g : ℝ → ℝ := fun t => F (z + t • v)
  have hg : ContDiff ℝ 1 g := contDiff_line hF z v
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hFTC : ∫ t in a..b, deriv g t = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hg.differentiable one_ne_zero) t).hasDerivAt) (hdc.intervalIntegrable a b)
  have hint : IntegrableOn (fun t => |deriv g t|) (Ioc a b) :=
    (hdc.abs.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  calc ‖F (z + b • v) - F (z + a • v)‖ₑ = ENNReal.ofReal ‖∫ t in a..b, deriv g t‖ := by
        rw [hFTC, ofReal_norm]
    _ ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv g t‖) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hab)
    _ = ∫⁻ t in Ioc a b, ‖deriv g t‖ₑ := by
        rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
          ((hdc.norm.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun _ => norm_nonneg _)]
        simp only [ofReal_norm]
    _ ≤ ∫⁻ t in Ioc a b, ‖fderiv ℝ F (z + t • v)‖ₑ :=
        lintegral_mono fun t => enorm_deriv_line_le hF z v hv t

end AnalysisBase.Sobolev

/-! ### Coordinates above the graph -/

namespace AnalysisBase.Domains.LipschitzChart

open AnalysisBase.Sobolev

variable {n : ℕ}

variable (c : LipschitzChart n)

/-- The point at height `s` above the boundary point over `y`: `e⁻¹ (φ y + s, y)`. -/
def chartCoord (q : Ambient n × ℝ) : Ambient (n + 1) :=
  c.motion.symm (WithLp.toLp 2 (c.graph q.1 + q.2, q.1))

/-- The inverse of `chartCoord`: `w ↦ ((e w).snd, (e w).fst - φ (e w).snd)`. -/
def chartCoordInv (w : Ambient (n + 1)) : Ambient n × ℝ :=
  ((c.motion w).snd, (c.motion w).fst - c.graph (c.motion w).snd)

theorem continuous_chartCoord : Continuous c.chartCoord :=
  c.motion.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ (Ambient n)).comp
    ((c.continuous_graph.comp continuous_fst |>.add continuous_snd).prodMk continuous_fst))

theorem continuous_chartCoordInv : Continuous c.chartCoordInv :=
  ((WithLp.continuous_snd 2 ℝ (Ambient n)).comp c.motion.continuous).prodMk
    (((WithLp.continuous_fst 2 ℝ (Ambient n)).comp c.motion.continuous).sub
      (c.continuous_graph.comp ((WithLp.continuous_snd 2 ℝ (Ambient n)).comp c.motion.continuous)))

theorem chartCoordInv_chartCoord (q : Ambient n × ℝ) : c.chartCoordInv (c.chartCoord q) = q := by
  simp [chartCoordInv, chartCoord]

theorem chartCoord_chartCoordInv (w : Ambient (n + 1)) : c.chartCoord (c.chartCoordInv w) = w := by
  rw [chartCoord, chartCoordInv, c.motion.symm_apply_eq]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ rfl
  simp

/-- `chartCoord` as a homeomorphism. -/
def chartCoordHomeomorph : Ambient n × ℝ ≃ₜ Ambient (n + 1) where
  toFun := c.chartCoord
  invFun := c.chartCoordInv
  left_inv := c.chartCoordInv_chartCoord
  right_inv := c.chartCoord_chartCoordInv
  continuous_toFun := c.continuous_chartCoord
  continuous_invFun := c.continuous_chartCoordInv

theorem measurableEmbedding_chartCoord : MeasurableEmbedding c.chartCoord :=
  c.chartCoordHomeomorph.measurableEmbedding

/-- `chartCoord` preserves Lebesgue measure: the shear `(y, s) ↦ (y, φ y + s)` does, by Fubini, and
so do the swap of factors, `WithLp.toLp` and the rigid motion. -/
theorem measurePreserving_chartCoord :
    MeasurePreserving c.chartCoord (volume : Measure (Ambient n × ℝ)) volume := by
  have hshear : MeasurePreserving (fun q : Ambient n × ℝ => (q.1, c.graph q.1 + q.2))
      ((volume : Measure (Ambient n)).prod (volume : Measure ℝ))
      ((volume : Measure (Ambient n)).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).skew_product (g := fun y s => c.graph y + s)
      ((c.continuous_graph.comp continuous_fst).add continuous_snd).measurable
      (Eventually.of_forall fun y => (measurePreserving_add_left volume (c.graph y)).map_eq)
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (Ambient n)))
    (ν := (volume : Measure ℝ)))
  have htoLp := WithLp.volume_preserving_toLp ℝ (Ambient n)
  have hm := measurePreserving_affineIsometryEquiv c.motion.symm
  have h := hm.comp (htoLp.comp (hswap.comp hshear))
  exact h

/-- The vertical line: `chartCoord c (y, s + t) = chartCoord c (y, s) + t • chartUp e`. -/
theorem chartCoord_add (y : Ambient n) (s t : ℝ) :
    c.chartCoord (y, s + t) = c.chartCoord (y, s) + t • chartUp c.motion := by
  rw [chartCoord, chartCoord, symm_toLp_eq, symm_toLp_eq c.motion (c.graph y + s), add_assoc,
    ← add_smul]
  congr 2
  ring

theorem chartCoord_eq_add (y : Ambient n) (s : ℝ) :
    c.chartCoord (y, s) = c.chartCoord (y, 0) + s • chartUp c.motion := by
  simpa using c.chartCoord_add y 0 s

/-- The boundary point over `y` is the graph point. -/
theorem chartCoord_zero (y : Ambient n) :
    c.chartCoord (y, 0) = c.motion.symm (graphPoint c.graph y) := by
  simp [chartCoord, graphPoint]

theorem dist_chartCoord (y : Ambient n) (s t : ℝ) :
    dist (c.chartCoord (y, s)) (c.chartCoord (y, t)) = |s - t| := by
  have h : c.chartCoord (y, s) = c.chartCoord (y, t) + (s - t) • chartUp c.motion := by
    rw [← c.chartCoord_add]
    congr 2
    ring
  rw [h, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_chartUp, mul_one, Real.norm_eq_abs]

/-- In a chart fitting `Ω` at `x`, a point `chartCoord c (y, s)` of the chart ball lies in `Ω`
exactly when `0 < s`. -/
theorem chartCoord_mem_iff {Ω : Set (Ambient (n + 1))} {x : Ambient (n + 1)} (hc : c.Fits Ω x)
    {y : Ambient n} {s : ℝ} (hB : c.chartCoord (y, s) ∈ ball x c.radius) :
    c.chartCoord (y, s) ∈ Ω ↔ 0 < s := by
  have hmem : c.motion (c.chartCoord (y, s)) ∈ c.motion '' ball x c.radius := ⟨_, hB, rfl⟩
  have hpt : c.motion (c.chartCoord (y, s)) = WithLp.toLp 2 (c.graph y + s, y) := by
    simp [chartCoord]
  constructor
  · intro hΩ
    have h1 : c.motion (c.chartCoord (y, s)) ∈ c.motion '' (Ω ∩ ball x c.radius) :=
      ⟨_, ⟨hΩ, hB⟩, rfl⟩
    rw [hc] at h1
    have h2 := h1.1
    rw [hpt] at h2
    change c.graph y < c.graph y + s at h2
    linarith
  · intro hs
    have h1 : c.motion (c.chartCoord (y, s)) ∈ graphRegion c.graph ∩ c.motion '' ball x c.radius
        := by
      refine ⟨?_, hmem⟩
      rw [hpt]
      change c.graph y < c.graph y + s
      linarith
    rw [← hc] at h1
    obtain ⟨w, ⟨hw, -⟩, hwe⟩ := h1
    rwa [c.motion.injective hwe] at hw

end AnalysisBase.Domains.LipschitzChart
