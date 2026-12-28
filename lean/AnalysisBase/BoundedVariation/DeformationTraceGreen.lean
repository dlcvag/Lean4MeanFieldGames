/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceLimit

/-!
# Green's formula for the trace of Lemma 1.1

Temam and Strang, *Functions of bounded deformation* (1980), formula (1.12), in one chart. For
`TraceData a f μ`, a trace `g` of `f`, and `φ` smooth with compact support in `ℝ × E d`,
`∫ f ∂₁φ + ∫ φ dμ = - ∫ g(y) φ(a y, y) dy`
(`TraceData.green`). The region lies above the graph, so the outward normal points down and the
boundary term carries a minus sign. The proof applies `TraceData.ibp_shear` to `φ ρ_δ(s - a y)`,
and lets `δ → 0⁺`: the middle term `∫ f φ ρ_δ'(s - a y)` is within `L C₀ ∫_{strip δ} |f|` of
`∫ φ(a y, y) T_δ(y) dy`, which tends to `∫ φ(a y, y) g(y) dy`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {a : E d → ℝ} {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}

/-- The scales `1 / (k + 1)`. -/
def traceScale (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem traceScale_pos (k : ℕ) : 0 < traceScale k := by unfold traceScale; positivity

theorem tendsto_traceScale : Tendsto traceScale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall traceScale_pos⟩

/-- The ramps `ρ_δ(d)` converge to `1` for `d > 0` and are `0` for `d ≤ 0`. -/
theorem tendsto_traceRamp_scale {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => traceRamp (traceScale k) x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_traceScale.mono_right nhdsWithin_le_nhds).eventually
    (Iio_mem_nhds hx)] with k hk
  exact (traceRamp_of_ge (traceScale_pos k) (le_of_lt hk)).symm

theorem traceRamp_of_nonpos {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 0) : traceRamp δ x = 0 :=
  traceRamp_of_le hδ (by linarith)

/-- Bounds for a smooth compactly supported function and its vertical derivative. -/
theorem exists_bound_smooth_compact {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p, |φ p| ≤ B) ∧ (∀ p, |fderiv ℝ φ p (1, 0)| ≤ B) := by
  have h1 : Continuous fun p => fderiv ℝ φ p (1, 0) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B₁, hB₁⟩ := hφ.continuous.norm.bounded_above_of_compact_support hc.norm
  obtain ⟨B₂, hB₂⟩ := h1.norm.bounded_above_of_compact_support (hc.fderiv_apply ℝ (1, 0)).norm
  refine ⟨max B₁ B₂, (norm_nonneg _).trans ((hB₁ 0).trans (le_max_left _ _)), fun p => ?_,
    fun p => ?_⟩
  · have := hB₁ p
    simp only [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_left _ _)
  · have := hB₂ p
    simp only [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_right _ _)

/-- The mass of `|f|` on the strips `{0 < s - a y ≤ δ}` tends to `0` along the scales. -/
theorem tendsto_integral_strip_scale (ha : Continuous a) (hf : Integrable f) :
    Tendsto (fun k => ∫ p, (aboveStrip a (traceScale k)).indicator (fun p => |f p|) p) atTop
      (𝓝 0) := by
  have h0 : ∫ _ : ℝ × E d, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun p => |f p|) (fun k => ?_) hf.abs
    (fun k => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · exact hf.abs.aestronglyMeasurable.indicator (measurableSet_aboveStrip ha _)
  · by_cases hp : p ∈ aboveStrip a (traceScale k)
    · rw [indicator_of_mem hp]; simp
    · rw [indicator_of_notMem hp]; simp
  · by_cases hp : 0 < p.1 - a p.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_traceScale.mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds hp)] with k hk
      rw [indicator_of_notMem]
      intro hmem
      exact absurd hmem.2 (not_le.2 hk)
    · refine tendsto_const_nhds.congr (fun k => ?_)
      rw [indicator_of_notMem]
      intro hmem
      exact hp hmem.1

/-- The integrand `f · (X ρ)` with `X` bounded continuous is integrable. -/
theorem integrable_mul_bdd_cont {f : ℝ × E d → ℝ} (hf : Integrable f) {X : ℝ × E d → ℝ}
    (hX : Continuous X) {B : ℝ} (hB : ∀ p, |X p| ≤ B) : Integrable fun p => f p * X p :=
  hf.mul_bdd hX.aestronglyMeasurable (c := B) (ae_of_all _ fun p => by
    simpa [Real.norm_eq_abs] using hB p)

/-- **The identity at scale `δ`**, for a test function `φ` of compact support. -/
theorem TraceData.green_scale (h : TraceData a f μ) {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ p, f p * (fderiv ℝ φ p (1, 0) * traceRamp δ (p.1 - a p.2))) +
        (∫ p, f p * (φ p * deriv (traceRamp δ) (p.1 - a p.2))) =
      - jordanIntegral μ (fun p => φ p * traceRamp δ (p.1 - a p.2)) := by
  have ha := h.continuous
  obtain ⟨B, hB0, hφb, hφ'b⟩ := exists_bound_smooth_compact hφ hφc
  obtain ⟨R, hR0, hR⟩ := hφc.exists_pos_le_norm
  have hρ := contDiff_traceRamp (δ := δ)
  have hρc : Continuous (traceRamp δ) := hρ.continuous
  have hρ'c : Continuous (deriv (traceRamp δ)) := hρ.continuous_deriv (by simp)
  have hC0 := traceConst_nonneg
  set B' : ℝ := max B (max 1 (traceConst / δ)) with hB'
  have key := h.ibp_shear hφ hρ (c := δ / 2) (B := B') (M := R) (by positivity)
    (fun t ht => traceRamp_of_le hδ ht) (fun p => (hφb p).trans (le_max_left _ _))
    (fun p => (hφ'b p).trans (le_max_left _ _))
    (fun t => (abs_traceRamp_le δ t).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun t => (abs_deriv_traceRamp_le t hδ).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun p hp b _ => by rw [hR p (hp.le), zero_mul])
  have hcont1 : Continuous fun p : ℝ × E d => fderiv ℝ φ p (1, 0) * traceRamp δ (p.1 - a p.2) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hρc.comp (continuous_fst.sub (ha.comp continuous_snd)))
  have hcont2 : Continuous fun p : ℝ × E d => φ p * deriv (traceRamp δ) (p.1 - a p.2) :=
    hφ.continuous.mul (hρ'c.comp (continuous_fst.sub (ha.comp continuous_snd)))
  have i1 := integrable_mul_bdd_cont h.integrable hcont1 (B := B * 1) (fun p => by
    rw [abs_mul]
    exact mul_le_mul (hφ'b p) (abs_traceRamp_le δ _) (abs_nonneg _) hB0)
  have i2 := integrable_mul_bdd_cont h.integrable hcont2 (B := B * (traceConst / δ))
    (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hφb p) (abs_deriv_traceRamp_le _ hδ) (abs_nonneg _) hB0)
  rw [← integral_add i1 i2]
  simpa only [mul_add] using key

/-- **Green's formula (1.12) in one chart.** If `g` is the trace of `f` on the graph of `a`, then
for `φ` smooth with compact support in `ℝ × E d`,
`∫ f ∂₁φ + ∫ φ dμ = - ∫ g(y) φ(a y, y) dy`. -/
theorem TraceData.green (h : TraceData a f μ) {g : E d → ℝ} (hg : IsTrace a f g)
    {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ p, f p * fderiv ℝ φ p (1, 0)) + jordanIntegral μ φ = - ∫ y, g y * φ (a y, y) := by
  have ha := h.continuous
  obtain ⟨B, hB0, hφb, hφ'b⟩ := exists_bound_smooth_compact hφ hφc
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc (hφ.of_le (by simp))
    one_ne_zero
  have hC0 := traceConst_nonneg
  have hρc : ∀ δ, Continuous (traceRamp δ) := fun δ => contDiff_traceRamp.continuous
  have hdc : Continuous fun p : ℝ × E d => p.1 - a p.2 :=
    continuous_fst.sub (ha.comp continuous_snd)
  -- the first term
  have hA : Tendsto (fun k => ∫ p, f p * (fderiv ℝ φ p (1, 0) *
      traceRamp (traceScale k) (p.1 - a p.2))) atTop (𝓝 (∫ p, f p * fderiv ℝ φ p (1, 0))) := by
    have hc1 : Continuous fun p : ℝ × E d => fderiv ℝ φ p (1, 0) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine tendsto_integral_of_dominated_convergence (fun p => |f p| * B)
      (fun k => (h.integrable.aestronglyMeasurable.mul
        (hc1.mul ((hρc _).comp hdc)).aestronglyMeasurable))
      (h.integrable.abs.mul_const _) (fun k => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |fderiv ℝ φ p (1, 0)| * |traceRamp (traceScale k) (p.1 - a p.2)|
          ≤ B * 1 := mul_le_mul (hφ'b p) (abs_traceRamp_le _ _) (abs_nonneg _) hB0
        _ = B := mul_one _
    · by_cases hp : 0 < p.1 - a p.2
      · simpa using tendsto_const_nhds.mul
          (tendsto_const_nhds.mul (tendsto_traceRamp_scale hp))
      · rw [h.zero_below p (by linarith [not_lt.1 hp])]
        simp
  -- the pairing with `μ`
  have hJ : Tendsto (fun k => jordanIntegral μ (fun p => φ p *
      traceRamp (traceScale k) (p.1 - a p.2))) atTop (𝓝 (jordanIntegral μ φ)) := by
    have := tendsto_jordanIntegral μ (ζ := fun k p => φ p * traceRamp (traceScale k) (p.1 - a p.2))
      (ζ₀ := (aboveGraph a).indicator φ) (B := B)
      (fun k => (hφ.continuous.mul ((hρc _).comp hdc)).measurable) (fun k p => by
        rw [abs_mul]
        calc |φ p| * |traceRamp (traceScale k) (p.1 - a p.2)| ≤ B * 1 :=
              mul_le_mul (hφb p) (abs_traceRamp_le _ _) (abs_nonneg _) hB0
          _ = B := mul_one _) (fun p => by
        by_cases hp : p ∈ aboveGraph a
        · rw [indicator_of_mem hp]
          simpa using tendsto_const_nhds.mul (tendsto_traceRamp_scale (sub_pos.2 hp))
        · rw [indicator_of_notMem hp]
          refine tendsto_const_nhds.congr (fun k => ?_)
          rw [traceRamp_of_nonpos (traceScale_pos k) (by
            have : ¬ a p.2 < p.1 := hp
            linarith [not_lt.1 this]), mul_zero])
    rwa [jordanIntegral_congr (measurableSet_aboveGraph ha) h.carried
      (f := (aboveGraph a).indicator φ) (g := φ) (fun p hp => indicator_of_mem hp _)] at this
  -- the middle term
  have hΓc : Continuous fun y : E d => φ (a y, y) :=
    hφ.continuous.comp (ha.prodMk continuous_id)
  have hMt : Tendsto (fun k => ∫ p, f p * (φ p *
      deriv (traceRamp (traceScale k)) (p.1 - a p.2))) atTop (𝓝 (∫ y, g y * φ (a y, y))) := by
    have hN : ∀ k, ∫ p, f p * (φ (a p.2, p.2) * deriv (traceRamp (traceScale k)) (p.1 - a p.2)) =
        ∫ y, φ (a y, y) * sliceAvg a f (traceScale k) y := fun k =>
      integral_mul_deriv_shear ha h.integrable contDiff_traceRamp
        (fun t => abs_deriv_traceRamp_le t (traceScale_pos k)) (fun y => φ (a y, y)) hΓc
        (Bψ := B) (fun y => hφb _)
    have hdiff : ∀ k, |(∫ p, f p * (φ p * deriv (traceRamp (traceScale k)) (p.1 - a p.2))) -
        ∫ y, φ (a y, y) * sliceAvg a f (traceScale k) y| ≤
        L * traceConst * ∫ p, (aboveStrip a (traceScale k)).indicator (fun p => |f p|) p := by
      intro k
      have hδ := traceScale_pos k
      have hρ'c : Continuous (deriv (traceRamp (traceScale k))) :=
        contDiff_traceRamp.continuous_deriv (by simp)
      have I1 := integrable_mul_bdd_cont h.integrable
        (X := fun p : ℝ × E d => φ p * deriv (traceRamp (traceScale k)) (p.1 - a p.2))
        (hφ.continuous.mul (hρ'c.comp hdc)) (B := B * (traceConst / traceScale k)) (fun p => by
          rw [abs_mul]
          exact mul_le_mul (hφb p) (abs_deriv_traceRamp_le _ hδ) (abs_nonneg _) hB0)
      have I2 := integrable_mul_bdd_cont h.integrable
        (X := fun p : ℝ × E d => φ (a p.2, p.2) *
          deriv (traceRamp (traceScale k)) (p.1 - a p.2))
        ((hΓc.comp continuous_snd).mul (hρ'c.comp hdc)) (B := B * (traceConst / traceScale k))
        (fun p => by
          rw [abs_mul]
          exact mul_le_mul (hφb _) (abs_deriv_traceRamp_le _ hδ) (abs_nonneg _) hB0)
      rw [← hN k, ← integral_sub I1 I2, ← Real.norm_eq_abs]
      have hS : Integrable fun p => (aboveStrip a (traceScale k)).indicator (fun p => |f p|) p :=
        h.integrable.abs.indicator (measurableSet_aboveStrip ha _)
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hS.const_mul _) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      have hrw : f p * (φ p * deriv (traceRamp (traceScale k)) (p.1 - a p.2)) -
          f p * (φ (a p.2, p.2) * deriv (traceRamp (traceScale k)) (p.1 - a p.2)) =
          f p * (φ p - φ (a p.2, p.2)) * deriv (traceRamp (traceScale k)) (p.1 - a p.2) := by
        ring
      rw [hrw, abs_mul, abs_mul]
      by_cases hd : p.1 - a p.2 ∈ Icc (traceScale k / 2) (traceScale k)
      · have hpS : p ∈ aboveStrip a (traceScale k) :=
          ⟨by linarith [hd.1], hd.2⟩
        rw [indicator_of_mem hpS]
        have h0 : 0 ≤ p.1 - a p.2 := by linarith [hd.1]
        have hdist : dist p (a p.2, p.2) = p.1 - a p.2 := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg h0]
          exact max_eq_left h0
        have h1 : |φ p - φ (a p.2, p.2)| ≤ L * (p.1 - a p.2) := by
          have := hL.dist_le_mul p (a p.2, p.2)
          rwa [Real.dist_eq, hdist] at this
        have h2 := abs_deriv_traceRamp_le (p.1 - a p.2) hδ
        have h3 : |φ p - φ (a p.2, p.2)| * |deriv (traceRamp (traceScale k)) (p.1 - a p.2)| ≤
            L * traceConst := by
          calc _ ≤ (L * (p.1 - a p.2)) * (traceConst / traceScale k) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg L.2 h0)
            _ ≤ (L * traceScale k) * (traceConst / traceScale k) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd.2 L.2) (by positivity)
            _ = L * traceConst := by field_simp
        calc |f p| * |φ p - φ (a p.2, p.2)| * |deriv (traceRamp (traceScale k)) (p.1 - a p.2)|
            = |f p| * (|φ p - φ (a p.2, p.2)| *
                |deriv (traceRamp (traceScale k)) (p.1 - a p.2)|) := by ring
          _ ≤ |f p| * (L * traceConst) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = L * traceConst * |f p| := by ring
      · rw [deriv_traceRamp_eq_zero hδ hd]
        simp only [abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg L.2 hC0) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
    have hconv : ∀ k, |(∫ y, φ (a y, y) * sliceAvg a f (traceScale k) y) -
        ∫ y, g y * φ (a y, y)| ≤ B * ∫ y, |sliceAvg a f (traceScale k) y - g y| := by
      intro k
      have hT := h.integrable_sliceAvg (traceScale_pos k)
      have j1 : Integrable fun y => φ (a y, y) * sliceAvg a f (traceScale k) y :=
        hT.bdd_mul hΓc.aestronglyMeasurable (c := B) (ae_of_all _ fun y => by
          simpa [Real.norm_eq_abs] using hφb _)
      have j2 : Integrable fun y => g y * φ (a y, y) :=
        hg.1.mul_bdd hΓc.aestronglyMeasurable (c := B) (ae_of_all _ fun y => by
          simpa [Real.norm_eq_abs] using hφb _)
      rw [← integral_sub j1 j2, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hT.sub hg.1).abs.const_mul B)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      have : φ (a y, y) * sliceAvg a f (traceScale k) y - g y * φ (a y, y) =
          φ (a y, y) * (sliceAvg a f (traceScale k) y - g y) := by ring
      rw [this, abs_mul]
      exact mul_le_mul_of_nonneg_right (hφb _) (abs_nonneg _)
    have hS0 := tendsto_integral_strip_scale ha h.integrable
    have hD0 := hg.2.comp tendsto_traceScale
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      (((hS0.const_mul (L * traceConst)).add (hD0.const_mul B)).trans_eq (by simp))
    rw [Real.dist_eq]
    calc |(∫ p, f p * (φ p * deriv (traceRamp (traceScale k)) (p.1 - a p.2))) -
          ∫ y, g y * φ (a y, y)|
        ≤ |(∫ p, f p * (φ p * deriv (traceRamp (traceScale k)) (p.1 - a p.2))) -
            ∫ y, φ (a y, y) * sliceAvg a f (traceScale k) y| +
          |(∫ y, φ (a y, y) * sliceAvg a f (traceScale k) y) - ∫ y, g y * φ (a y, y)| := by
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          congr 1; ring
      _ ≤ _ := add_le_add (hdiff k) (hconv k)
  have hlim := hA.add hMt
  have hid := fun k => h.green_scale hφ hφc (traceScale_pos k)
  have := tendsto_nhds_unique hlim (hJ.neg.congr fun k => (hid k).symm)
  linarith

end

end AnalysisBase.BoundedVariation
