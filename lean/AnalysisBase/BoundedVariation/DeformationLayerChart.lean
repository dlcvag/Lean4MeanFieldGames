/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationLayerProfile
import AnalysisBase.BoundedVariation.DeformationTraceLocal
import AnalysisBase.Domains.LipschitzArea
import AnalysisBase.Sobolev.LipschitzMollify

/-! # The layer function of a Lipschitz chart

Let a Lipschitz chart `c` fit `Ω` at `x₀`, so that `Ω` is the region above the Lipschitz graph
`a = c.graph` in the chart ball. For `t > 0`, a `C¹` function `b` with `|b - a| ≤ t / 4` and
`Lip b ≤ Lip a` (a mollification of `a`) gives the `C¹` function `Z` on `ℝ^{n+1}` equal to
`layerFn b t` in the chart coordinates. It is `1` on `∂Ω` in the chart ball, takes values in
`[0, 1]`, and lives in a layer of thickness `5t/4` above the graph. This is the layer of
Gagliardo's extension (Temam and Strang, *Functions of bounded deformation* (1980), p. 12).

* `exists_graph_smoothing`: the smooth graph `b`.
* `exists_layer`: for a chart, there is a constant `K` such that for every `t > 0` the layer
  function `Z` satisfies `∫_{Ω ∩ ball} Z ≤ K t` and, for every nonnegative Lipschitz `g` vanishing
  off the chart ball, `∫_Ω g |∇Z| ≤ (1 + Lip a) (∫_{∂Ω} g dS + K Lip(g) t)`. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff Gradient

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- **A smooth graph close to a Lipschitz graph**, with the same Lipschitz constant. -/
theorem exists_graph_smoothing (c : LipschitzChart n) {t : ℝ} (ht : 0 < t) :
    ∃ b : E n → ℝ, ContDiff ℝ 1 b ∧ (∀ y, |b y - c.graph y| ≤ t / 4) ∧
      ∀ y v, |fderiv ℝ b y v| ≤ c.lip * ‖v‖ := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := AnalysisBase.Sobolev.exists_lipschitz_mollifiers
    (volume : Measure (E n)) c.lipschitz (fun k => 1 / ((k : ℝ) + 1)) (fun k => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < t / (4 * ((c.lip : ℝ) + 1)) by positivity)
  refine ⟨G k, hG1 k, fun y => ?_, hG3 k⟩
  refine (hG2 k y).trans ?_
  have hc : (0 : ℝ) ≤ c.lip := c.lip.2
  calc (c.lip : ℝ) * (1 / ((k : ℝ) + 1)) ≤ c.lip * (t / (4 * ((c.lip : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hk.le hc
    _ ≤ t / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- The chain rule along a chart direction, for `C¹` functions. -/
theorem fderiv_chartEquiv_comp_C1 (c : LipschitzChart n) {φ : E (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p α : ℝ × E n) :
    fderiv ℝ (fun q => φ (chartEquiv c q)) p α = fderiv ℝ φ (chartEquiv c p) (chartVec c α) := by
  have hd1 : DifferentiableAt ℝ (fun q => φ (chartEquiv c q)) p :=
    ((hφ.comp (contDiff_chartEquiv c)).differentiable (by simp)) p
  have hd2 : DifferentiableAt ℝ φ (chartEquiv c p) := (hφ.differentiable (by simp)) _
  rw [← hd1.lineDeriv_eq_fderiv, ← hd2.lineDeriv_eq_fderiv]
  unfold lineDeriv
  simp_rw [chartEquiv_line]

/-- The layer function, as a function on `ℝ^{n+1}`. -/
def layerAmbient (c : LipschitzChart n) (b : E n → ℝ) (t : ℝ) (x : E (n + 1)) : ℝ :=
  layerFn b t ((chartEquiv c).symm x)

theorem layerAmbient_chartEquiv (c : LipschitzChart n) (b : E n → ℝ) (t : ℝ) (p : ℝ × E n) :
    layerAmbient c b t (chartEquiv c p) = layerFn b t p := by
  simp [layerAmbient]

theorem contDiff_layerAmbient (c : LipschitzChart n) {b : E n → ℝ} (hb : ContDiff ℝ 1 b)
    (t : ℝ) : ContDiff ℝ 1 (layerAmbient c b t) :=
  (contDiff_layerFn hb t).comp (contDiff_chartEquiv_symm c)

/-- **The gradient of the layer function** at the point `chartEquiv c p`. -/
theorem norm_fderiv_layerAmbient_le (c : LipschitzChart n) {b : E n → ℝ} (hb : ContDiff ℝ 1 b)
    (hL : ∀ y v, |fderiv ℝ b y v| ≤ c.lip * ‖v‖) {t : ℝ} (ht : 0 < t) (p : ℝ × E n) :
    ‖fderiv ℝ (layerAmbient c b t) (chartEquiv c p)‖ ≤
      (1 + c.lip) * (layerTheta ((p.1 - b p.2) / t) / t) := by
  have hcomp : (fun q => layerAmbient c b t (chartEquiv c q)) = layerFn b t :=
    funext (layerAmbient_chartEquiv c b t)
  have hM : 0 ≤ (1 + (c.lip : ℝ)) * (layerTheta ((p.1 - b p.2) / t) / t) :=
    mul_nonneg (by positivity) (div_nonneg (layerTheta_nonneg _) ht.le)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w => ?_
  set U := c.motion.symm.linearIsometryEquiv
  set α : ℝ × E n := WithLp.ofLp (U.symm w) with hα
  have hdir : chartVec c α = w := by
    simp [chartVec, hα, U]
  have h1 := fderiv_chartEquiv_comp_C1 c (contDiff_layerAmbient c hb t) p α
  rw [hcomp, hdir] at h1
  have hnorm : ‖α‖ ≤ ‖w‖ := by
    refine (norm_le_norm_toLp α).trans ?_
    simp [hα]
  rw [Real.norm_eq_abs, ← h1]
  refine (abs_fderiv_layerFn_le hb (by positivity) hL ht p α).trans ?_
  have : 0 ≤ (1 + (c.lip : ℝ)) * (layerTheta ((p.1 - b p.2) / t) / t) := hM
  nlinarith

section Geometry

variable (c : LipschitzChart n)

theorem chartEquiv_sub (p q : ℝ × E n) :
    chartEquiv c p - chartEquiv c q =
      c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 (p - q)) := by
  rw [chartEquiv_eq, chartEquiv_eq, WithLp.toLp_sub, map_sub]
  abel

theorem dist_chartEquiv (p q : ℝ × E n) :
    dist (chartEquiv c p) (chartEquiv c q) = ‖WithLp.toLp 2 (p - q)‖ := by
  rw [dist_eq_norm, chartEquiv_sub, LinearIsometryEquiv.norm_map]

theorem dist_snd_le_dist_chartEquiv (p q : ℝ × E n) :
    dist p.2 q.2 ≤ dist (chartEquiv c p) (chartEquiv c q) := by
  rw [dist_chartEquiv, dist_eq_norm]
  exact (norm_snd_le (p - q)).trans (norm_le_norm_toLp _)

theorem dist_chartEquiv_vertical (s s' : ℝ) (y : E n) :
    dist (chartEquiv c (s, y)) (chartEquiv c (s', y)) = |s - s'| := by
  rw [dist_chartEquiv]
  have : ((s, y) - (s', y) : ℝ × E n) = (s - s', 0) := by simp
  rw [this]
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

variable {Ω : Set (E (n + 1))} {x₀ : E (n + 1)}

/-- Integrals over `Ω` of functions vanishing off the chart ball are bounded by integrals over the
region above the graph, in chart coordinates. -/
theorem lintegral_le_aboveGraph (hΩ : MeasurableSet Ω) (hfit : c.Fits Ω x₀)
    {h : E (n + 1) → ℝ≥0∞} (hm : Measurable h) (h0 : ∀ x ∉ ball x₀ c.radius, h x = 0) :
    ∫⁻ x in Ω, h x ≤ ∫⁻ p in aboveGraph c.graph, h (chartEquiv c p) := by
  have hinter := LipschitzChart.Fits.inter_ball hfit
  have hreg : MeasurableSet (chartRegion c) := (isOpen_chartRegion c).measurableSet
  calc ∫⁻ x in Ω, h x ≤ ∫⁻ x in chartRegion c, h x := by
        rw [← lintegral_indicator hΩ, ← lintegral_indicator hreg]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Ω
        · by_cases hb : x ∈ ball x₀ c.radius
          · have h1 : x ∈ chartRegion c ∩ ball x₀ c.radius := by
              rw [← hinter]
              exact ⟨hx, hb⟩
            rw [indicator_of_mem hx, indicator_of_mem h1.1]
          · rw [indicator_of_mem hx, h0 x hb]
            exact zero_le
        · simp [indicator_of_notMem hx]
    _ = ∫⁻ p in aboveGraph c.graph, h (chartEquiv c p) := by
        rw [← chartEquiv_preimage_chartRegion c]
        exact ((measurePreserving_chartEquiv c).setLIntegral_comp_preimage hreg hm).symm

/-- The ball in the graph variable that contains the projections of the chart ball. -/
def layerBase (c : LipschitzChart n) (x₀ : E (n + 1)) : Set (E n) :=
  ball ((chartEquiv c).symm x₀).2 c.radius

/-- The constant of the layer estimates. -/
def layerConst (c : LipschitzChart n) (x₀ : E (n + 1)) : ℝ :=
  5 / 4 * (volume (layerBase c x₀)).toReal

theorem layerConst_nonneg (c : LipschitzChart n) (x₀ : E (n + 1)) : 0 ≤ layerConst c x₀ := by
  unfold layerConst
  positivity

theorem mem_layerBase_of_mem_ball (c : LipschitzChart n) {x₀ : E (n + 1)} (p : ℝ × E n)
    (hp : chartEquiv c p ∈ ball x₀ c.radius) : p.2 ∈ layerBase c x₀ := by
  have h := dist_snd_le_dist_chartEquiv c p ((chartEquiv c).symm x₀)
  simp only [MeasurableEquiv.apply_symm_apply] at h
  rw [mem_ball] at hp
  exact lt_of_le_of_lt h hp

theorem lintegral_Iio_indicator_Ioi (a w : ℝ) (k : ℝ≥0∞) :
    ∫⁻ s in Ioi a, (Iio (a + w)).indicator (fun _ => k) s = k * ENNReal.ofReal w := by
  rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_const, Iio_inter_Ioi, Real.volume_Ioo]
  simp

theorem measure_layerBase_mul (c : LipschitzChart n) (x₀ : E (n + 1)) (w : ℝ) (hw : 0 ≤ w) :
    ∫⁻ y, (layerBase c x₀).indicator (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal w =
      ENNReal.ofReal (volume (layerBase c x₀)).toReal * ENNReal.ofReal w := by
  have hm : MeasurableSet (layerBase c x₀) := measurableSet_ball
  have hfin : volume (layerBase c x₀) ≠ ⊤ := measure_ball_lt_top.ne
  rw [lintegral_mul_const _ (measurable_const.indicator hm), lintegral_indicator_const hm,
    one_mul, ENNReal.ofReal_toReal hfin]

/-- **The layer has small volume.** -/
theorem lintegral_layerAmbient_le (hΩ : MeasurableSet Ω) (hfit : c.Fits Ω x₀) {b : E n → ℝ}
    (hb : ContDiff ℝ 1 b) {t : ℝ} (ht : 0 < t) (hab : ∀ y, |b y - c.graph y| ≤ t / 4) :
    ∫⁻ x in Ω ∩ ball x₀ c.radius, ENNReal.ofReal (layerAmbient c b t x) ≤
      ENNReal.ofReal (layerConst c x₀ * t) := by
  set Z := layerAmbient c b t with hZ
  have hZc : Continuous Z := (contDiff_layerAmbient c hb t).continuous
  have hfm : Measurable fun x => ENNReal.ofReal (Z x) :=
    ENNReal.measurable_ofReal.comp hZc.measurable
  set h : E (n + 1) → ℝ≥0∞ := (ball x₀ c.radius).indicator fun x => ENNReal.ofReal (Z x) with hh
  have hhm : Measurable h := hfm.indicator measurableSet_ball
  rw [Set.inter_comm, ← setLIntegral_indicator measurableSet_ball]
  refine (lintegral_le_aboveGraph c hΩ hfit hhm fun x hx => indicator_of_notMem hx _).trans ?_
  have ha : Continuous c.graph := c.lipschitz.continuous
  have hhm' : Measurable fun p => h (chartEquiv c p) :=
    hhm.comp (contDiff_chartEquiv c (k := 0)).continuous.measurable
  rw [lintegral_aboveGraph ha hhm']
  set w : ℝ := 5 * t / 4 with hw
  have hw0 : 0 ≤ w := by positivity
  set Ysl : E n → ℝ≥0∞ := (layerBase c x₀).indicator (fun _ => (1 : ℝ≥0∞)) with hYsl
  have key : ∀ y s, c.graph y < s →
      h (chartEquiv c (s, y)) ≤ (Iio (c.graph y + w)).indicator (fun _ => Ysl y) s := by
    intro y s _
    by_cases hball : chartEquiv c (s, y) ∈ ball x₀ c.radius
    · have hy : y ∈ layerBase c x₀ := mem_layerBase_of_mem_ball c (s, y) hball
      by_cases hs : s < c.graph y + w
      · rw [indicator_of_mem (show s ∈ Iio (c.graph y + w) from hs), hYsl, indicator_of_mem hy,
          hh, indicator_of_mem hball]
        simp only [hZ, layerAmbient_chartEquiv]
        exact ENNReal.ofReal_le_one.2 (layerFn_le_one _ _ _)
      · have h0 : layerFn b t (s, y) = 0 := by
          refine layerFn_eq_zero ht ?_
          have := (abs_le.1 (hab y)).2
          simp only
          linarith [not_lt.1 hs]
        rw [hh, indicator_of_mem hball]
        simp only [hZ, layerAmbient_chartEquiv, h0, ENNReal.ofReal_zero]
        exact zero_le
    · rw [hh, indicator_of_notMem hball]
      exact zero_le
  calc ∫⁻ y, ∫⁻ s in Ioi (c.graph y), h (chartEquiv c (s, y))
      ≤ ∫⁻ y, Ysl y * ENNReal.ofReal w := by
        refine lintegral_mono fun y => ?_
        calc ∫⁻ s in Ioi (c.graph y), h (chartEquiv c (s, y))
            ≤ ∫⁻ s in Ioi (c.graph y), (Iio (c.graph y + w)).indicator (fun _ => Ysl y) s :=
              setLIntegral_mono' measurableSet_Ioi fun s hs => key y s hs
          _ = Ysl y * ENNReal.ofReal w := lintegral_Iio_indicator_Ioi _ _ _
    _ = ENNReal.ofReal (volume (layerBase c x₀)).toReal * ENNReal.ofReal w :=
        measure_layerBase_mul c x₀ w hw0
    _ = ENNReal.ofReal (layerConst c x₀ * t) := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1
        simp only [layerConst, hw]
        ring

/-- The integral of a function over the graph variable is bounded by its integral on the
boundary. -/
theorem lintegral_graph_le_boundary (hfit : c.Fits Ω x₀) {g : E (n + 1) → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hgb : ∀ x ∉ ball x₀ c.radius, g x = 0) :
    ∫⁻ y, ENNReal.ofReal (g (chartEquiv c (c.graph y, y))) ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂Sobolev.boundaryMeasure Ω := by
  have hm : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg.measurable
  have h := lintegral_boundaryMeasure_ball_of_fits hfit hm
  refine le_trans ?_ (le_trans (le_of_eq h.symm) (setLIntegral_le_lintegral _ _))
  refine lintegral_mono fun y => ?_
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (√(1 + ‖∇ c.graph y‖ ^ 2)) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))
  refine le_trans ?_ (mul_le_mul_right hone _)
  rw [mul_one]
  by_cases hb : c.motion.symm (WithLp.toLp 2 (c.graph y, y)) ∈ ball x₀ c.radius
  · rw [indicator_of_mem hb]
    exact le_rfl
  · have : g (chartEquiv c (c.graph y, y)) = 0 := hgb _ hb
    rw [this]
    simp

/-- **The gradient of the layer, against a Lipschitz weight.** -/
theorem lintegral_layerGrad_le (hΩ : MeasurableSet Ω) (hfit : c.Fits Ω x₀) {b : E n → ℝ}
    (hb : ContDiff ℝ 1 b) (hL : ∀ y v, |fderiv ℝ b y v| ≤ c.lip * ‖v‖) {t : ℝ} (ht : 0 < t)
    (hab : ∀ y, |b y - c.graph y| ≤ t / 4) {Λ : ℝ≥0} {g : E (n + 1) → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg : LipschitzWith Λ g) (hgb : ∀ x ∉ ball x₀ c.radius, g x = 0) :
    ∫⁻ x in Ω, ENNReal.ofReal (g x * ‖fderiv ℝ (layerAmbient c b t) x‖) ≤
      ENNReal.ofReal (1 + c.lip) * (∫⁻ x, ENNReal.ofReal (g x) ∂Sobolev.boundaryMeasure Ω +
        ENNReal.ofReal (layerConst c x₀ * Λ * t)) := by
  set Z := layerAmbient c b t with hZ
  have hZ1 : ContDiff ℝ 1 Z := contDiff_layerAmbient c hb t
  have hgc : Continuous g := hg.continuous
  have hdZ : Continuous fun x => ‖fderiv ℝ Z x‖ := (hZ1.continuous_fderiv (by simp)).norm
  have hhm : Measurable fun x => ENNReal.ofReal (g x * ‖fderiv ℝ Z x‖) :=
    ENNReal.measurable_ofReal.comp (hgc.mul hdZ).measurable
  refine (lintegral_le_aboveGraph c hΩ hfit hhm fun x hx => by simp [hgb x hx]).trans ?_
  have hA : Continuous (chartEquiv c) := (contDiff_chartEquiv c (k := 0)).continuous
  have ha : Continuous c.graph := c.lipschitz.continuous
  have hbm : Measurable b := hb.continuous.measurable
  set w : ℝ := 5 * t / 4 with hw
  have hw0 : 0 ≤ w := by positivity
  set G : ℝ × E n → ℝ≥0∞ := fun p => ENNReal.ofReal (g (chartEquiv c p)) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (hgc.comp hA).measurable
  set Ysl : E n → ℝ≥0∞ := (layerBase c x₀).indicator (fun _ => (1 : ℝ≥0∞)) with hYsl
  set G₀ : E n → ℝ≥0∞ := fun y => ENNReal.ofReal (g (chartEquiv c (c.graph y, y))) +
    Ysl y * ENNReal.ofReal (Λ * w) with hG₀
  have hle : ∀ p ∈ aboveGraph c.graph, p.1 - b p.2 ∈ Icc (t / 2) t → G p ≤ G₀ p.2 := by
    intro p hp hpt
    by_cases hball : chartEquiv c p ∈ ball x₀ c.radius
    · have hy : p.2 ∈ layerBase c x₀ := mem_layerBase_of_mem_ball c p hball
      have hd : dist (chartEquiv c p) (chartEquiv c (c.graph p.2, p.2)) ≤ w := by
        have := dist_chartEquiv_vertical c p.1 (c.graph p.2) p.2
        rw [show ((p.1, p.2) : ℝ × E n) = p from rfl] at this
        rw [this, abs_of_pos (sub_pos.2 hp)]
        have h1 := (abs_le.1 (hab p.2)).2
        have h2 := hpt.2
        simp only [hw]
        linarith
      have h1 := hg.dist_le_mul (chartEquiv c p) (chartEquiv c (c.graph p.2, p.2))
      rw [Real.dist_eq] at h1
      have h3 := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg Λ)
      have h2 : g (chartEquiv c p) ≤ g (chartEquiv c (c.graph p.2, p.2)) + Λ * w := by
        have := (abs_le.1 (h1.trans h3)).2
        linarith
      simp only [hG₀, hG, hYsl]
      rw [indicator_of_mem hy, one_mul]
      exact (ENNReal.ofReal_le_ofReal h2).trans ENNReal.ofReal_add_le
    · have : g (chartEquiv c p) = 0 := hgb _ hball
      simp only [hG, this, ENNReal.ofReal_zero]
      exact zero_le
  have hpt : ∀ p ∈ aboveGraph c.graph, ENNReal.ofReal (g (chartEquiv c p) *
        ‖fderiv ℝ Z (chartEquiv c p)‖) ≤ ENNReal.ofReal (1 + c.lip) *
        (ENNReal.ofReal (layerTheta ((p.1 - b p.2) / t) / t) * G p) := by
    intro p _
    rw [show G p = ENNReal.ofReal (g (chartEquiv c p)) from rfl,
      ← ENNReal.ofReal_mul (div_nonneg (layerTheta_nonneg _) ht.le),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + c.lip)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := norm_fderiv_layerAmbient_le c hb hL ht p
    have h0 := hg0 (chartEquiv c p)
    calc g (chartEquiv c p) * ‖fderiv ℝ Z (chartEquiv c p)‖
        ≤ g (chartEquiv c p) * ((1 + c.lip) * (layerTheta ((p.1 - b p.2) / t) / t)) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  calc ∫⁻ p in aboveGraph c.graph, ENNReal.ofReal (g (chartEquiv c p) *
        ‖fderiv ℝ Z (chartEquiv c p)‖)
      ≤ ∫⁻ p in aboveGraph c.graph, ENNReal.ofReal (1 + c.lip) *
        (ENNReal.ofReal (layerTheta ((p.1 - b p.2) / t) / t) * G p) :=
        setLIntegral_mono' (isOpen_aboveGraph ha).measurableSet hpt
    _ = ENNReal.ofReal (1 + c.lip) * ∫⁻ p in aboveGraph c.graph,
        ENNReal.ofReal (layerTheta ((p.1 - b p.2) / t) / t) * G p := by
        rw [lintegral_const_mul]
        exact (ENNReal.measurable_ofReal.comp
          ((continuous_layerTheta.measurable.comp
            ((measurable_fst.sub (hbm.comp measurable_snd)).div_const t)).div_const t)).mul hGm
    _ ≤ ENNReal.ofReal (1 + c.lip) * ∫⁻ y, G₀ y :=
        mul_le_mul_right (lintegral_layer_le ha hbm ht hGm hle) _
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        have hm1 : Measurable fun y => ENNReal.ofReal (g (chartEquiv c (c.graph y, y))) :=
          ENNReal.measurable_ofReal.comp
            (hgc.comp (hA.comp (ha.prodMk continuous_id))).measurable
        rw [lintegral_add_left hm1]
        refine add_le_add (lintegral_graph_le_boundary c hfit hgc hg0 hgb) ?_
        rw [measure_layerBase_mul c x₀ (Λ * w) (by positivity), ← ENNReal.ofReal_mul
          ENNReal.toReal_nonneg]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        simp only [layerConst, hw]
        ring

/-- On the boundary in the chart ball the layer function is `1`. -/
theorem layerAmbient_eq_one (hfit : c.Fits Ω x₀) {b : E n → ℝ} {t : ℝ} (ht : 0 < t)
    (hab : ∀ y, |b y - c.graph y| ≤ t / 4) {x : E (n + 1)}
    (hx : x ∈ frontier Ω ∩ ball x₀ c.radius) : layerAmbient c b t x = 1 := by
  have h1 : c.motion x ∈ c.motion '' (frontier Ω ∩ ball x₀ c.radius) := ⟨x, hx, rfl⟩
  rw [LipschitzChart.Fits.image_frontier_inter hfit] at h1
  have h2 : ((chartEquiv c).symm x).1 = c.graph ((chartEquiv c).symm x).2 := h1.1
  show layerFn b t ((chartEquiv c).symm x) = 1
  refine layerFn_eq_one ht ?_
  have := (abs_le.1 (hab ((chartEquiv c).symm x).2)).1
  rw [h2]
  linarith

/-- **The layer of Gagliardo's extension in one chart.** There is a constant `K` such that for
every `t > 0` there is a `C¹` function `Z` with values in `[0, 1]`, equal to `1` on `∂Ω` in the
chart
ball, with `∫_{Ω ∩ ball} Z ≤ K t` and, for every nonnegative Lipschitz `g` vanishing off the chart
ball, `∫_Ω g |∇Z| ≤ (1 + Lip a) (∫_{∂Ω} g dS + K Lip(g) t)`. -/
theorem exists_layer (hΩ : MeasurableSet Ω) (hfit : c.Fits Ω x₀) {t : ℝ} (ht : 0 < t) :
    ∃ Z : E (n + 1) → ℝ, ContDiff ℝ 1 Z ∧ (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) ∧
      (∀ x ∈ frontier Ω ∩ ball x₀ c.radius, Z x = 1) ∧
      (∫⁻ x in Ω ∩ ball x₀ c.radius, ENNReal.ofReal (Z x) ≤
        ENNReal.ofReal (layerConst c x₀ * t)) ∧
      ∀ (Λ : ℝ≥0) (g : E (n + 1) → ℝ), (∀ x, 0 ≤ g x) → LipschitzWith Λ g →
        (∀ x ∉ ball x₀ c.radius, g x = 0) →
        ∫⁻ x in Ω, ENNReal.ofReal (g x * ‖fderiv ℝ Z x‖) ≤
          ENNReal.ofReal (1 + c.lip) * (∫⁻ x, ENNReal.ofReal (g x) ∂Sobolev.boundaryMeasure Ω +
            ENNReal.ofReal (layerConst c x₀ * Λ * t)) := by
  obtain ⟨b, hb, hab, hL⟩ := exists_graph_smoothing c ht
  refine ⟨layerAmbient c b t, contDiff_layerAmbient c hb t,
    fun x => ⟨layerFn_nonneg _ _ _, layerFn_le_one _ _ _⟩,
    fun x hx => layerAmbient_eq_one c hfit ht hab hx,
    lintegral_layerAmbient_le c hΩ hfit hb ht hab, ?_⟩
  intro Λ g hg0 hg hgb
  exact lintegral_layerGrad_le c hΩ hfit hb hL ht hab hg0 hg hgb

end Geometry

end

end AnalysisBase.BoundedVariation
