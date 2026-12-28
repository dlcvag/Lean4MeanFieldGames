/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzBoundary

/-!
# Hausdorff measure on the graph of a Lipschitz function

For a `K`-Lipschitz `φ : ℝ^n → ℝ`, the graph map `y ↦ (φ y, y)` into `ℝ × ℝ^n` is
`(1 + K)`-Lipschitz and has the `1`-Lipschitz projection `x ↦ x.snd` as a left inverse. By
Mathlib's bounds for Hausdorff measure under Lipschitz maps
(`LipschitzWith.hausdorffMeasure_image_le`), the `n`-dimensional Hausdorff measure on the graph and
the image of Lebesgue measure under the graph map are comparable, with constants depending on `K`
and `n` only. This is the form of the area formula used for traces (Evans, *Partial Differential
Equations*, 2nd ed., §5.5, Theorem 1, Step 2, "changing variables"; Evans and Gariepy, *Measure
Theory and Fine Properties of Functions*, revised ed., §4.3, Theorem 4.6, where the exact area
element `√(1 + |Dγ|²)` is not needed either).

## Main results

* `graphPoint φ y = (φ y, y)`, with `lipschitzWith_graphPoint`.
* `exists_hausdorffMeasure_eq_smul_volume`: on `ℝ^n`, `μH[n] = c • volume`, `0 < c < ⊤`.
* `hausdorffMeasure_restrict_range_graphPoint_le`: `μH[n]` on the graph is at most
  `C • map (graphPoint φ) volume`.
* `map_graphPoint_volume_le`: conversely `map (graphPoint φ) volume ≤ C • μH[n]` on the graph.
-/

noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

namespace AnalysisBase.Domains

variable {n : ℕ}

/-- The point `(φ y, y)` of the graph of `φ` in the model space `ℝ × ℝ^n`. -/
def graphPoint (φ : Ambient n → ℝ) (y : Ambient n) : ChartSpace n :=
  WithLp.toLp 2 (φ y, y)

@[simp]
theorem graphPoint_fst (φ : Ambient n → ℝ) (y : Ambient n) : (graphPoint φ y).fst = φ y := rfl

@[simp]
theorem graphPoint_snd (φ : Ambient n → ℝ) (y : Ambient n) : (graphPoint φ y).snd = y := rfl

theorem dist_graphPoint (φ : Ambient n → ℝ) (y z : Ambient n) :
    dist (graphPoint φ y) (graphPoint φ z) = √(dist (φ y) (φ z) ^ 2 + dist y z ^ 2) :=
  WithLp.prod_dist_eq_of_L2 _ _

/-- The graph map of a `K`-Lipschitz function is `(1 + K)`-Lipschitz. -/
theorem lipschitzWith_graphPoint {φ : Ambient n → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    LipschitzWith (1 + K) (graphPoint φ) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_graphPoint]
  have h1 : dist (φ y) (φ z) ≤ K * dist y z := hφ.dist_le_mul y z
  have h0 : 0 ≤ dist (φ y) (φ z) := dist_nonneg
  have hd : 0 ≤ dist y z := dist_nonneg
  have hK : (0 : ℝ) ≤ K := K.2
  refine Real.sqrt_le_iff.2 ⟨by push_cast; positivity, ?_⟩
  push_cast
  nlinarith [mul_nonneg hK hd, mul_nonneg (mul_nonneg hK hd) hd]

theorem continuous_graphPoint {φ : Ambient n → ℝ} (hφ : Continuous φ) :
    Continuous (graphPoint φ) :=
  (WithLp.prod_continuous_toLp 2 ℝ (Ambient n)).comp (hφ.prodMk continuous_id)

theorem graphPoint_injective (φ : Ambient n → ℝ) : Function.Injective (graphPoint φ) :=
  fun y z h => by simpa using congrArg (fun x : ChartSpace n => x.snd) h

/-- The range of the graph map is the graph. -/
theorem range_graphPoint (φ : Ambient n → ℝ) :
    range (graphPoint φ) = {x : ChartSpace n | x.fst = φ x.snd} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    refine ⟨x.snd, WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)⟩
    exact hx.symm

theorem isClosed_range_graphPoint {φ : Ambient n → ℝ} (hφ : Continuous φ) :
    IsClosed (range (graphPoint φ)) := by
  rw [range_graphPoint]
  exact isClosed_eq (WithLp.continuous_fst 2 ℝ (Ambient n))
    (hφ.comp (WithLp.continuous_snd 2 ℝ (Ambient n)))

/-- The projection to the last `n` coordinates is `1`-Lipschitz. -/
theorem lipschitzWith_snd : LipschitzWith 1 fun x : ChartSpace n => x.snd := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, WithLp.prod_dist_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- On `ℝ^n`, the `n`-dimensional Hausdorff measure is a finite positive multiple of Lebesgue
measure: both are additive Haar measures. -/
theorem exists_hausdorffMeasure_eq_smul_volume (n : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ s : Set (Ambient n), (μH[(n : ℝ)] : Measure (Ambient n)) s = c * volume s := by
  have hfin : finrank ℝ (Ambient n) = n := finrank_euclideanSpace_fin
  have : (μH[(n : ℝ)] : Measure (Ambient n)).IsAddHaarMeasure := by
    have := (inferInstance : (μH[(finrank ℝ (Ambient n) : ℝ)] :
      Measure (Ambient n)).IsAddHaarMeasure)
    rwa [hfin] at this
  have h := Measure.isAddLeftInvariant_eq_smul (μH[(n : ℝ)] : Measure (Ambient n))
    (volume : Measure (Ambient n))
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (μH[(n : ℝ)] : Measure (Ambient n)) (volume : Measure (Ambient n))
  refine ⟨(Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (Ambient n))
    (volume : Measure (Ambient n)) : ℝ≥0∞), by exact_mod_cast hpos.ne', ENNReal.coe_ne_top,
    fun s => ?_⟩
  conv_lhs => rw [h]
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- **Upper bound for Hausdorff measure on a Lipschitz graph.** There is a finite `C`, depending
on `K` and `n`, such that `μH[n] (S ∩ graph φ) ≤ C · volume {y | (φ y, y) ∈ S}`. -/
theorem exists_hausdorffMeasure_restrict_range_graphPoint_le (n : ℕ) (K : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Ambient n → ℝ, LipschitzWith K φ →
      (μH[(n : ℝ)] : Measure (ChartSpace n)).restrict (range (graphPoint φ)) ≤
        C • (volume : Measure (Ambient n)).map (graphPoint φ) := by
  obtain ⟨c, -, hctop, hc⟩ := exists_hausdorffMeasure_eq_smul_volume n
  refine ⟨((1 + K : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * c,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.coe_ne_top)
      hctop, fun φ hφ => ?_⟩
  have hG := lipschitzWith_graphPoint hφ
  have hGm : Measurable (graphPoint φ) := (continuous_graphPoint hφ.continuous).measurable
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.map_apply hGm hS, smul_eq_mul]
  have himg : S ∩ range (graphPoint φ) = graphPoint φ '' (graphPoint φ ⁻¹' S) := by
    rw [image_preimage_eq_inter_range]
  rw [himg]
  calc μH[(n : ℝ)] (graphPoint φ '' (graphPoint φ ⁻¹' S))
      ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (graphPoint φ ⁻¹' S) :=
        hG.hausdorffMeasure_image_le (Nat.cast_nonneg n) _
    _ = ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (n : ℝ) * c * volume (graphPoint φ ⁻¹' S) := by
        rw [hc, mul_assoc]

/-- **Lower bound for Hausdorff measure on a Lipschitz graph.** There is a finite `C`, depending
on `n` only, such that `volume {y | (φ y, y) ∈ S} ≤ C · μH[n] (S ∩ graph φ)`. -/
theorem exists_map_graphPoint_volume_le (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Ambient n → ℝ, Continuous φ →
      (volume : Measure (Ambient n)).map (graphPoint φ) ≤
        C • (μH[(n : ℝ)] : Measure (ChartSpace n)).restrict (range (graphPoint φ)) := by
  obtain ⟨c, hc0, hctop, hc⟩ := exists_hausdorffMeasure_eq_smul_volume n
  refine ⟨c⁻¹, ENNReal.inv_ne_top.2 hc0, fun φ hφ => ?_⟩
  have hGm : Measurable (graphPoint φ) := (continuous_graphPoint hφ).measurable
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hS, Measure.map_apply hGm hS, smul_eq_mul]
  have hproj : graphPoint φ ⁻¹' S = (fun x : ChartSpace n => x.snd) '' (S ∩ range (graphPoint φ))
      := by
    ext y
    constructor
    · intro hy
      exact ⟨graphPoint φ y, ⟨hy, y, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, z, rfl⟩, rfl⟩
      exact hxS
  have h1 : μH[(n : ℝ)] (graphPoint φ ⁻¹' S) ≤ μH[(n : ℝ)] (S ∩ range (graphPoint φ)) := by
    rw [hproj]
    have := (lipschitzWith_snd (n := n)).hausdorffMeasure_image_le (Nat.cast_nonneg n)
      (S ∩ range (graphPoint φ))
    simpa using this
  have h2 : volume (graphPoint φ ⁻¹' S) = c⁻¹ * μH[(n : ℝ)] (graphPoint φ ⁻¹' S) := by
    rw [hc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  rw [h2]
  exact mul_le_mul_right h1 _

end AnalysisBase.Domains
