/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.ExpectedExitTime
import AnalysisBase.Stochastic.FirstExitTimeBasic
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.Generator
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic

/-! # Uniqueness for Kolmogorov's backward equation

Øksendal, *Stochastic Differential Equations*, Theorem 8.1.1 b): a bounded function `w(t, x)` of
class `C^{1,2}` with `∂w/∂t = A w` for `t > 0` and `w(0, x) = f(x)` is `E^x[f(X_t)]`.

**Proof.** For the generator, let `χ` be a smooth function with compact support and `0 ≤ χ ≤ 1` that
is `1` near `x`. Theorem 7.3.3 applies to `f χ`, with the value `L f(x)`, and to `χ`, with the value
`0`. If `|f| ≤ M`, then the rest, `E[f(X_t) (1 - χ(X_t))]`, is at most `M (χ(x) - E[χ(X_t)])` in
absolute value, and this is `o(t)`.

For the uniqueness, the first result turns the equation into `∂w/∂t = L w` for `t > 0`. Fix `T > 0`,
let `τ` be the first exit time of `X` from a ball around `x`, and let
`F(s) = E[w(T - min(s, τ), X_{min(s, τ)})]` for `0 ≤ s ≤ T`. The second derivatives of `w(t, ·)` are
not assumed to be continuous in `t`, so Itô's formula for functions of time and space is not used.
Instead, let `0 ≤ r < s < T`. Dynkin's formula for the single function `w(T - r, ·)`, at the times
`min(r, τ)` and `min(s, τ)`, shows that `F(s) - F(r)` is the expectation of a random variable. It is
`0` if `τ ≤ r`, and it is `w(T - u, X_u) - w(T - r, X_u) + ∫_r^u ∂w/∂t(T - r, X_v) dv`, with
`u = min(s, τ)`, if `τ > r`. By the mean value theorem in time and the continuity of `∂w/∂t`, this
is `o(s - r)` as `s ↓ r` on almost every path. For `s` near `r` its absolute value is at most a
constant times `s - r`, since `∂w/∂t` is bounded on compact subsets of `(0, ∞) × ℝⁿ`. So `F` has the
right derivative `0`, by dominated convergence. As `F` is continuous, it is constant, and
`w(T, x) = F(0) = F(T)`. Now let the radius of the ball tend to `∞`. Almost every path is bounded on
`[0, T]`, so `min(T, τ)` is `T` for all large radii, and `F(T)` tends to `E[w(0, X_T)] = E[f(X_T)]`.

## Main results

* `AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion_of_bounded`: a bounded `C²` function `f`
  is in the domain of the generator at every point, and `A f = L f`.
* `AnalysisBase.Stochastic.eq_integral_comp_of_kolmogorov_backward`: Theorem 8.1.1 b), a bounded
  solution `w` of `∂w/∂t = A w` for `t > 0` with `w(0, ·) = f` is `w(t, x) = E^x[f(X_t)]`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- The integral over `[0, t]` for `timeVolume 0 t` is the interval integral over `[0, t]` of
`v ↦ g v.toNNReal`. It is also a private lemma of `TimeIntegralPrimitive`. -/
private lemma integral_timeVolume_eq_intervalIntegral_toNNReal (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s, g s ∂(timeVolume 0 t) = ∫ v in (0 : ℝ)..t, g v.toNNReal := by
  have h := integral_timeVolume_eq_integral_Icc 0 t fun y ↦ g y.toNNReal
  simp only [Real.toNNReal_coe, NNReal.coe_zero] at h
  rw [h, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le t.2).symm

/-- **The increment along one path**: let `∂w/∂t = G` for `t > 0`, and let `z` be a path that is
stopped at the time `e`. If `G(T - v, z_a)` is within `ε` of `c` for all times `v` and `a ≤ e` in
`[r, s]`, then `w(T - u, z_u) - w(T - r, z_u) + ∫_0^u G(T - r, z_v) dv` at `u = min(s, e)` is within
`2 ε (s - r)` of its value at `u = min(r, e)`. -/
private lemma abs_increment_le {E : Type*} [TopologicalSpace E] {w G : ℝ → E → ℝ}
    (hw : ∀ t > 0, ∀ y, HasDerivAt (fun s ↦ w s y) (G t y) t) {T r s e c ε : ℝ} (hrs : r ≤ s)
    (hsT : s < T) (hε : 0 ≤ ε) {z : ℝ → E} (hGz : Continuous fun v ↦ G (T - r) (z v))
    (h : ∀ v ∈ Set.Icc r s, ∀ a ∈ Set.Icc r s, a ≤ e → |G (T - v) (z a) - c| ≤ ε) :
    |(w (T - min s e) (z (min s e)) - w (T - r) (z (min s e)) +
        ∫ v in (0 : ℝ)..min s e, G (T - r) (z v)) -
      (w (T - min r e) (z (min r e)) - w (T - r) (z (min r e)) +
        ∫ v in (0 : ℝ)..min r e, G (T - r) (z v))| ≤ 2 * ε * (s - r) := by
  rcases le_or_gt e r with her | hre
  · rw [min_eq_right her, min_eq_right (her.trans hrs), sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hε) (sub_nonneg.2 hrs)
  have hra : r ≤ min s e := le_min hrs hre.le
  have has : min s e ≤ s := min_le_left _ _
  have hae : min s e ≤ e := min_le_right _ _
  rw [min_eq_left hre.le]
  set a := min s e
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun v ↦ G (T - r) (z v)) volume p q := fun p q ↦
    hGz.intervalIntegrable p q
  -- the time integral
  have h3 : |(∫ v in r..a, G (T - r) (z v)) - c * (a - r)| ≤ ε * (a - r) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := a) (C := ε)
      (f := fun v ↦ G (T - r) (z v) - c) fun v hv ↦ by
        rw [Set.uIoc_of_le hra] at hv
        exact h r ⟨le_rfl, hrs⟩ v ⟨hv.1.le, hv.2.trans has⟩ (hv.2.trans hae)
    rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.2 hra),
      mul_comm (a - r) c] at h1
    exact h1
  -- the change of `w` in time, by the mean value theorem
  have h4 : |w (T - a) (z a) - w (T - r) (z a) + c * (a - r)| ≤ ε * (a - r) := by
    have h1 := (convex_Icc (T - a) (T - r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ w t (z a) - t * c) (f' := fun t ↦ G t (z a) - c) (C := ε) (x := T - r)
      (y := T - a)
      (fun t ht ↦ ((hw t (by linarith [ht.1]) (z a)).fun_sub
        (hasDerivAt_mul_const c)).hasDerivWithinAt)
      (fun t ht ↦ by
        have h2 := h (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ a ⟨hra, has⟩ hae
        rwa [sub_sub_cancel] at h2)
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have h5 : ‖T - a - (T - r)‖ = a - r := by
      rw [show T - a - (T - r) = -(a - r) by ring, norm_neg,
        Real.norm_of_nonneg (sub_nonneg.2 hra)]
    rw [h5, Real.norm_eq_abs] at h1
    convert h1 using 2
    ring
  have h5 : (∫ v in (0 : ℝ)..a, G (T - r) (z v)) - ∫ v in (0 : ℝ)..r, G (T - r) (z v) =
      ∫ v in r..a, G (T - r) (z v) := intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have h6 : ε * (a - r) ≤ ε * (s - r) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right has r) hε
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The time integral of a jointly measurable process up to a random time is a random variable, up
to a null set. -/
private lemma aestronglyMeasurable_intervalIntegral {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {Z : ℝ → Ω → E} (hZ : Measurable (Function.uncurry Z))
    {g : E → ℝ} (hg : Measurable g) {a : Ω → ℝ} (ha : AEMeasurable a P) :
    AEStronglyMeasurable (fun ω ↦ ∫ v in (0 : ℝ)..a ω, g (Z v ω)) P := by
  have key : ∀ a : Ω → ℝ, Measurable a →
      StronglyMeasurable fun ω ↦ ∫ v in (0 : ℝ)..a ω, g (Z v ω) := by
    intro a ha
    have h : (fun ω ↦ ∫ v in (0 : ℝ)..a ω, g (Z v ω)) =
        fun ω ↦ a ω * ∫ u in Set.Ioc (0 : ℝ) 1, g (Z (a ω * u) ω) := by
      ext ω
      have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun v ↦ g (Z v ω)) (a ω)
      rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one] at h1
      exact h1.symm
    have h2 : Measurable fun p : ℝ × Ω ↦ g (Z (a p.2 * p.1) p.2) :=
      hg.comp (hZ.comp (((ha.comp measurable_snd).mul measurable_fst).prodMk measurable_snd))
    rw [h]
    exact ha.stronglyMeasurable.mul h2.stronglyMeasurable.integral_prod_left'
  exact (key _ ha.measurable_mk).aestronglyMeasurable.congr
    (ha.ae_eq_mk.mono fun ω hω ↦ by simp only [hω])

/-- **The expectation `E[w(T - min(s, e), Z_{min(s, e)})]` doesn't depend on `s`**: let
`∂w/∂t = G` for `t > 0`, and let `Z` be a process with continuous paths started at `x` that stays in
the compact set `K` up to the random time `e`. If Dynkin's formula holds for each function
`w(T - r, ·)` at each time `min(s, e)`, with `G(T - r, ·)` in the time integral, then
`E[w(T - min(T, e), Z_{min(T, e)})] = w(T, x)`. -/
private lemma integral_comp_min_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {w G : ℝ → E → ℝ} {T M : ℝ} (hT : 0 < T) (hwc : Continuous (Function.uncurry w))
    (hwM : ∀ t y, |w t y| ≤ M) (hw : ∀ t > 0, ∀ y, HasDerivAt (fun s ↦ w s y) (G t y) t)
    (hG : ContinuousOn (Function.uncurry G) (Set.Ioi 0 ×ˢ Set.univ)) {K : Set E} (hK : IsCompact K)
    {e : Ω → ℝ} (he : AEMeasurable e P) (he0 : ∀ ω, 0 ≤ e ω) {Z : ℝ → Ω → E}
    (hZ : Measurable (Function.uncurry Z)) (hZc : ∀ᵐ ω ∂P, Continuous fun v ↦ Z v ω)
    (hZK : ∀ᵐ ω ∂P, ∀ v ∈ Set.Icc 0 (e ω), Z v ω ∈ K) {x : E} (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = x)
    (hD : ∀ r ∈ Set.Ico 0 T, ∀ s ∈ Set.Icc 0 T, ∫ ω, w (T - r) (Z (min s (e ω)) ω) ∂P =
      w (T - r) x + ∫ ω, (∫ v in (0 : ℝ)..min s (e ω), G (T - r) (Z v ω)) ∂P) :
    ∫ ω, w (T - min T (e ω)) (Z (min T (e ω)) ω) ∂P = w T x := by
  have hmin : ∀ s : ℝ, AEMeasurable (fun ω ↦ min s (e ω)) P := fun s ↦ aemeasurable_const.min he
  have hZm : ∀ s : ℝ, AEMeasurable (fun ω ↦ Z (min s (e ω)) ω) P := fun s ↦
    hZ.comp_aemeasurable ((hmin s).prodMk aemeasurable_id)
  have hm : ∀ s, AEStronglyMeasurable (fun ω ↦ w (T - min s (e ω)) (Z (min s (e ω)) ω)) P :=
    fun s ↦ (hwc.measurable.comp_aemeasurable
      ((aemeasurable_const.sub (hmin s)).prodMk (hZm s))).aestronglyMeasurable
  -- continuity in `s`
  have hFc : Continuous fun s ↦ ∫ ω, w (T - min s (e ω)) (Z (min s (e ω)) ω) ∂P := by
    refine continuous_of_dominated (bound := fun _ ↦ M) hm
      (fun s ↦ ae_of_all _ fun ω ↦ hwM _ _) (integrable_const M) ?_
    filter_upwards [hZc] with ω hω
    have h1 : Continuous fun s : ℝ ↦ min s (e ω) := continuous_id.min continuous_const
    exact hwc.comp ((continuous_const.sub h1).prodMk (hω.comp h1))
  have hF0 : ∫ ω, w (T - min 0 (e ω)) (Z (min 0 (e ω)) ω) ∂P = w T x := by
    have h0 : ∀ᵐ ω ∂P, w (T - min 0 (e ω)) (Z (min 0 (e ω)) ω) = w T x := by
      filter_upwards [hZ0] with ω hω
      rw [min_eq_left (he0 ω), sub_zero, hω]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  have hd : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt
      (fun s ↦ ∫ ω, w (T - min s (e ω)) (Z (min s (e ω)) ω) ∂P) 0 (Set.Ici r) r := by
    intro r hr
    have hTr : 0 < T - r := sub_pos.2 hr.2
    have hg : Continuous (G (T - r)) :=
      hG.comp_continuous (f := fun y ↦ (T - r, y)) (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hTr, trivial⟩
    have hwr : Continuous (w (T - r)) := hwc.comp (continuous_const.prodMk continuous_id)
    -- a bound of `G` near the time `T - r`, on `K`
    obtain ⟨s₁, hrs₁, hs₁T⟩ := exists_between hr.2
    obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ t ∈ Set.Icc (T - s₁) (T - r), ∀ y ∈ K, |G t y| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
        (hG.mono (Set.prod_mono (fun t (ht : t ∈ Set.Icc (T - s₁) (T - r)) ↦
          (sub_pos.2 hs₁T).trans_le ht.1) (Set.subset_univ K)))
      exact ⟨max C 0, le_max_right _ _, fun t ht y hy ↦
        (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)⟩
    set φ : ℝ → Ω → ℝ := fun s ω ↦ w (T - min s (e ω)) (Z (min s (e ω)) ω) -
      w (T - r) (Z (min s (e ω)) ω) + ∫ v in (0 : ℝ)..min s (e ω), G (T - r) (Z v ω)
    have hm2 : ∀ s, AEStronglyMeasurable (fun ω ↦ w (T - r) (Z (min s (e ω)) ω)) P := fun s ↦
      (hwr.measurable.comp_aemeasurable (hZm s)).aestronglyMeasurable
    have hm3 : ∀ s, AEStronglyMeasurable
        (fun ω ↦ ∫ v in (0 : ℝ)..min s (e ω), G (T - r) (Z v ω)) P := fun s ↦
      aestronglyMeasurable_intervalIntegral hZ hg.measurable (hmin s)
    have hi1 : ∀ s, Integrable (fun ω ↦ w (T - min s (e ω)) (Z (min s (e ω)) ω)) P := fun s ↦
      Integrable.of_bound (hm s) M (ae_of_all _ fun ω ↦ hwM _ _)
    have hi2 : ∀ s, Integrable (fun ω ↦ w (T - r) (Z (min s (e ω)) ω)) P := fun s ↦
      Integrable.of_bound (hm2 s) M (ae_of_all _ fun ω ↦ hwM _ _)
    have hi3 : ∀ s ∈ Set.Icc 0 T, Integrable
        (fun ω ↦ ∫ v in (0 : ℝ)..min s (e ω), G (T - r) (Z v ω)) P := by
      refine fun s hs ↦ Integrable.of_bound (hm3 s) (C * T) ?_
      filter_upwards [hZK] with ω hω
      have h1 : 0 ≤ min s (e ω) := le_min hs.1 (he0 ω)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun v hv ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le h1] at hv
        exact hC _ ⟨sub_le_sub_left hrs₁.le T, le_rfl⟩ _
          (hω v ⟨hv.1.le, hv.2.trans (min_le_right _ _)⟩)
      · rw [sub_zero, abs_of_nonneg h1]
        exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hs.2) hC0
    have hφi : ∀ s ∈ Set.Icc 0 T, Integrable (φ s) P := fun s hs ↦
      ((hi1 s).sub (hi2 s)).add (hi3 s hs)
    -- by Dynkin's formula, the function is `E[φ s]` up to a constant
    have hφ : ∀ s ∈ Set.Icc 0 T, ∫ ω, w (T - min s (e ω)) (Z (min s (e ω)) ω) ∂P =
        ∫ ω, φ s ω ∂P + w (T - r) x := by
      intro s hs
      have h1 : ∫ ω, φ s ω ∂P = ∫ ω, w (T - min s (e ω)) (Z (min s (e ω)) ω) ∂P -
          ∫ ω, w (T - r) (Z (min s (e ω)) ω) ∂P +
          ∫ ω, (∫ v in (0 : ℝ)..min s (e ω), G (T - r) (Z v ω)) ∂P := by
        rw [← integral_sub (hi1 s) (hi2 s)]
        exact integral_add ((hi1 s).sub (hi2 s)) (hi3 s hs)
      rw [h1, hD r hr s hs]
      ring
    have hq : ∀ {s ε d : ℝ}, r < s → |d| ≤ 2 * ε * (s - r) → ‖(s - r)⁻¹ * d‖ ≤ 2 * ε := by
      intro s ε d hs hd
      have h1 : 0 < s - r := sub_pos.2 hs
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos h1, inv_mul_le_iff₀ h1,
        mul_comm (s - r)]
      exact hd
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
    have hlim : Tendsto (fun s ↦ ∫ ω, (s - r)⁻¹ * (φ s ω - φ r ω) ∂P) (𝓝[>] r)
        (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * C) ?_ ?_
        (integrable_const _) ?_
      · exact Eventually.of_forall fun s ↦ ((((hm s).sub (hm2 s)).add (hm3 s)).sub
          (((hm r).sub (hm2 r)).add (hm3 r))).const_mul _
      · filter_upwards [Ioo_mem_nhdsGT hrs₁] with s hs
        filter_upwards [hZc, hZK] with ω hc hk
        refine hq hs.1 (abs_increment_le hw (c := 0) hs.1.le (hs.2.trans hs₁T) hC0
          (z := fun v ↦ Z v ω) (hg.comp hc) fun v hv a ha hae ↦ ?_)
        rw [sub_zero]
        exact hC _ ⟨by linarith [hv.2, hs.2], by linarith [hv.1]⟩ _
          (hk a ⟨hr.1.trans ha.1, hae⟩)
      · filter_upwards [hZc] with ω hc
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hGc : ContinuousAt (fun p : ℝ × ℝ ↦ G (T - p.1) (Z p.2 ω)) (r, r) := by
          have h1 : ContinuousAt (Function.uncurry G) (T - r, Z r ω) :=
            hG.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hTr, trivial⟩)
          have h2 : Continuous fun p : ℝ × ℝ ↦ (T - p.1, Z p.2 ω) :=
            (continuous_const.sub continuous_fst).prodMk (hc.comp continuous_snd)
          exact ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (T - p.1, Z p.2 ω)) (x := (r, r)) h1
            h2.continuousAt
        obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hGc (ε / 4) (by positivity)
        have hm : min (r + η) T > r := lt_min (by linarith) hr.2
        filter_upwards [Ioo_mem_nhdsGT hm] with s hs
        have hsη : s - r < η := by linarith [hs.2.trans_le (min_le_left _ _)]
        have h1 := hq hs.1 (abs_increment_le hw (c := G (T - r) (Z r ω)) (ε := ε / 4) (e := e ω)
          hs.1.le (hs.2.trans_le (min_le_right _ _)) (by positivity)
          (z := fun v ↦ Z v ω) (hg.comp hc) fun v hv a ha _ ↦ by
            have h2 : dist (v, a) (r, r) < η := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1),
                abs_of_nonneg (sub_nonneg.2 ha.1)]
              exact max_lt (by linarith [hv.2]) (by linarith [ha.2])
            exact (h h2).le)
        rw [dist_zero_right]
        exact h1.trans_lt (by linarith)
    rw [integral_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr.2] with s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hr.1.trans hs.1.le, hs.2.le⟩
    have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.le⟩
    rw [slope_def_field, hφ s hsT, hφ r hrT, integral_const_mul,
      integral_sub (hφi s hsT) (hφi r hrT)]
    ring
  exact (constant_of_has_deriv_right_zero hFc.continuousOn hd T ⟨hT.le, le_rfl⟩).trans hF0

/-- **The generator on bounded `C²` functions** (Øksendal, Theorem 7.3.3, for functions with no
compact support): let `X` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and
let `f` be a bounded `C²` function. Then `f ∈ D_A(x)` and `A f(x) = L f(x)`, the right side of
(7.3.3). -/
theorem hasGeneratorAt_of_isItoDiffusion_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfb : ∃ M, ∀ y, |f y| ≤ M) :
    HasGeneratorAt X P f x (diffusionOperator b σ f x) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hfb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  -- a cutoff function that is `1` near `x`
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχx⟩ : ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 χ ∧
      HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧ χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
    let φ : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨φ, φ.contDiff, φ.hasCompactSupport, fun y ↦ φ.nonneg, fun y ↦ φ.le_one,
      φ.eventuallyEq_one⟩
  have hx1 : χ x = 1 := hχx.eq_of_nhds
  have hint : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}, Continuous g → (∀ y, |g y| ≤ C) →
      ∀ t, Integrable (fun ω ↦ g (X t ω)) P := fun hg hC t ↦
    Integrable.of_bound (hg.measurable.comp hX.measurable.of_uncurry_left).aestronglyMeasurable
      _ (ae_of_all _ fun ω ↦ hC _)
  have hfχ : ContDiff ℝ 2 fun y ↦ f y * χ y := hf.mul hχ
  have hfχc : HasCompactSupport fun y ↦ f y * χ y := hχc.mul_left
  -- Theorem 7.3.3 for `f χ` and for `χ`
  have hG₁ := hasGeneratorAt_of_isItoDiffusion hX hfχ hfχc
  have hG₂ := hasGeneratorAt_of_isItoDiffusion hX hχ hχc
  have hL₁ : diffusionOperator b σ (fun y ↦ f y * χ y) x = diffusionOperator b σ f x :=
    diffusionOperator_congr (hχx.mono fun y hy ↦ by simp [hy])
  have hL₂ : diffusionOperator b σ χ x = 0 := by
    rw [diffusionOperator_congr hχx]
    simp [diffusionOperator]
  rw [hL₁] at hG₁
  rw [hL₂] at hG₂
  have hχb : ∀ y, |χ y| ≤ 1 := fun y ↦ (abs_of_nonneg (hχ0 y)).trans_le (hχ1 y)
  have hMχ : ∀ y, |f y * (1 - χ y)| ≤ M * (1 - χ y) := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ1 y))]
    exact mul_le_mul_of_nonneg_right (hM y) (sub_nonneg.2 (hχ1 y))
  have hi₁ : ∀ t, Integrable (fun ω ↦ f (X t ω) * χ (X t ω)) P :=
    hint hfχ.continuous (C := M * 1) fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul (hM y) (hχb y) (abs_nonneg _) hM0
  have hi₂ : ∀ t, Integrable (fun ω ↦ χ (X t ω)) P := hint hχ.continuous hχb
  have hi₃ : ∀ t, Integrable (fun ω ↦ f (X t ω) * (1 - χ (X t ω))) P :=
    hint (hf.continuous.mul (continuous_const.sub hχ.continuous)) (C := M) fun y ↦
      (hMχ y).trans (by nlinarith [hχ0 y])
  refine ⟨Eventually.of_forall (hint hf.continuous hM), ?_⟩
  -- the remainder `E[f (1 - χ)(X_t)] / t` tends to `0`
  have hrest : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) * (1 - χ (X t ω)) ∂P) / t) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 := hG₂.tendsto.const_mul (-M)
    rw [mul_zero] at h0
    refine squeeze_zero_norm (fun t ↦ ?_) h0
    rw [hx1, norm_div, Real.norm_of_nonneg (NNReal.coe_nonneg t), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (NNReal.coe_nonneg t)
    have h1 : ∫ ω, M * (1 - χ (X t ω)) ∂P = -M * (∫ ω, χ (X t ω) ∂P - 1) := by
      rw [integral_const_mul, integral_sub (integrable_const _) (hi₂ t), integral_const,
        probReal_univ, one_smul]
      ring
    rw [← h1]
    exact norm_integral_le_of_norm_le (((integrable_const _).sub (hi₂ t)).const_mul M)
      (ae_of_all _ fun ω ↦ hMχ _)
  have hsum := hG₁.tendsto.add hrest
  rw [add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  have h2 : ∫ ω, f (X t ω) ∂P =
      ∫ ω, f (X t ω) * χ (X t ω) ∂P + ∫ ω, f (X t ω) * (1 - χ (X t ω)) ∂P := by
    rw [← integral_add (hi₁ t) (hi₃ t)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring
  rw [h2, hx1, mul_one]
  ring

/-- **Uniqueness for Kolmogorov's backward equation** (Øksendal, Theorem 8.1.1 b)): let `X y` be
the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, with generator `A`. Let `w(t, y)`
be a bounded function on `[0, ∞) × ℝⁿ` that is continuous, with `w(t, ·)` in `C²` for `t > 0`, and
with `∂w/∂t` continuous on `(0, ∞) × ℝⁿ`. If `∂w/∂t = A w` for `t > 0` (8.1.3) and `w(0, y) = f(y)`
(8.1.4), then `w(t, x) = E^x[f(X_t)]`. -/
theorem eq_integral_comp_of_kolmogorov_backward {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn (Function.uncurry w) (Set.Ici 0 ×ˢ Set.univ))
    (hw₂ : ∀ t > 0, ContDiff ℝ 2 (w t))
    (hw₁ : ∀ t > 0, ∀ y, DifferentiableAt ℝ (fun s ↦ w s y) t)
    (hwt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ w s p.2) p.1)
      (Set.Ioi 0 ×ˢ Set.univ))
    (hwb : ∃ M, ∀ t ≥ 0, ∀ y, |w t y| ≤ M)
    (hwA : ∀ t > 0, ∀ y, HasGeneratorAt (X y) P (w t) y (deriv (fun s ↦ w s y) t))
    (hw0 : ∀ y, w 0 y = f y) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    w t x = ∫ ω, f (X x t ω) ∂P := by
  have := (hX x).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hwb
  rcases eq_or_ne t 0 with rfl | ht
  · have h : ∀ᵐ ω ∂P, f (X x 0 ω) = w 0 x :=
      (hX x).ae_eq_initial.mono fun ω hω ↦ by rw [hω, hw0]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul, NNReal.coe_zero]
  have hT : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have hXm : ∀ s, Measurable (X x s) := fun s ↦ (hX x).measurable.of_uncurry_left
  -- the extension of `w` by `w(0, ·)` to negative times
  obtain ⟨w', hw', hw'c, hw'M, hw'd⟩ : ∃ w' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ s, 0 ≤ s → w' s = w s) ∧ Continuous (Function.uncurry w') ∧ (∀ s y, |w' s y| ≤ M) ∧
      ∀ s > 0, ∀ y, HasDerivAt (fun r ↦ w' r y) (deriv (fun r ↦ w r y) s) s := by
    refine ⟨fun s ↦ w (max s 0), fun s hs ↦ by simp only [max_eq_left hs], ?_,
      fun s y ↦ hM _ (le_max_right _ _) y, fun s hs y ↦ ?_⟩
    · exact hwc.comp_continuous
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (max p.1 0, p.2))
        ((continuous_fst.max continuous_const).prodMk continuous_snd)
        fun p ↦ ⟨Set.mem_Ici.2 (le_max_right _ _), trivial⟩
    · refine (hw₁ s hs y).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs] with r hr
      simp only [max_eq_left (le_of_lt hr)]
  -- the equation is `∂w/∂t = L w`
  have hGL : ∀ s > 0, ∀ y, diffusionOperator b σ (w s) y = deriv (fun r ↦ w r y) s :=
    fun s hs y ↦ (hasGeneratorAt_of_isItoDiffusion_of_bounded (hX y) (hw₂ s hs)
      ⟨M, hM s hs.le⟩).unique (hwA s hs y)
  -- the first exit times `e k` from the balls of radius `k + 1`, cut off at `t`
  have he : ∀ (k : ℕ) ω, ∃ a : ℝ≥0, (a : WithTop ℝ≥0) = min (t : WithTop ℝ≥0)
      (firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω) := fun k ω ↦
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  choose e he using he
  have hk : ∀ k : ℕ, x ∈ Metric.ball x ((k : ℝ) + 1) := fun k ↦
    Metric.mem_ball_self (by positivity)
  have huntop : ∀ (k : ℕ) (s : ℝ≥0), s ≤ t → ∀ ω, (min (s : WithTop ℝ≥0)
      (firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω)).untopA =
        min s (e k ω) := fun k s hs ω ↦ by
    have h1 : min (s : WithTop ℝ≥0)
        (firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω) =
        ((min s (e k ω) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_min, he, ← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hs)]
    rw [h1]
    exact WithTop.untopD_coe _ _
  have hem : ∀ k, AEMeasurable (fun ω ↦ (e k ω : ℝ)) P := fun k ↦ by
    have h1 : AEMeasurable (fun ω ↦ (min (t : WithTop ℝ≥0)
        (firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω)).untopA) P :=
      WithTop.measurable_untopA.comp_aemeasurable (aemeasurable_const.min
        (aemeasurable_firstExitTime hXm (hX x).ae_continuous measurableSet_ball 0))
    have h2 : (fun ω ↦ (min (t : WithTop ℝ≥0)
        (firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω)).untopA) = e k := by
      ext1 ω
      rw [← he]
      exact WithTop.untopD_coe _ _
    rw [h2] at h1
    exact measurable_coe_nnreal_real.comp_aemeasurable h1
  have hZ : Measurable (Function.uncurry fun (v : ℝ) ω ↦ X x v.toNNReal ω) :=
    (hX x).measurable.comp (measurable_real_toNNReal.prodMap measurable_id)
  -- the formula up to the time `e k`
  have key : ∀ k, ∫ ω, w' (t - min (t : ℝ) (e k ω)) (X x (min (t : ℝ) (e k ω)).toNNReal ω) ∂P =
      w t x := fun k ↦ by
    rw [← hw' t hT.le]
    refine integral_comp_min_eq hT hw'c hw'M hw'd hwt
      (isCompact_closedBall x ((k : ℝ) + 1)) (hem k) (fun ω ↦ (e k ω).2)
      (Z := fun v ω ↦ X x v.toNNReal ω) hZ ?_ ?_ ?_ ?_
    · exact (hX x).ae_continuous.mono fun ω hω ↦ hω.comp continuous_real_toNNReal
    · filter_upwards [(hX x).ae_mem_closure_of_le_firstExitTime (hk k)] with ω hω v hv
      refine Metric.closure_ball_subset_closedBall (hω _ ?_)
      have h1 : v.toNNReal ≤ e k ω := Real.toNNReal_le_iff_le_coe.2 hv.2
      exact (WithTop.coe_le_coe.2 h1).trans ((he k ω).le.trans (min_le_right _ _))
    · exact (hX x).ae_eq_initial.mono fun ω hω ↦ by simpa using hω
    · intro r hr s hs
      lift s to ℝ≥0 using hs.1
      have hr' : 0 < (t : ℝ) - r := sub_pos.2 hr.2
      have h := integral_comp_min_firstExitTime_eq (hX x) measurableSet_ball Metric.isBounded_ball
        (hk k) (hw₂ _ hr') s
      simp only [huntop k s (NNReal.coe_le_coe.1 hs.2), hGL _ hr',
        integral_timeVolume_eq_intervalIntegral_toNNReal] at h
      rw [hw' _ hr'.le]
      simpa only [← NNReal.coe_min, Real.toNNReal_coe] using h
  -- the balls exhaust `ℝⁿ`
  have hlim : Tendsto (fun k ↦ ∫ ω, w' (t - min (t : ℝ) (e k ω))
      (X x (min (t : ℝ) (e k ω)).toNNReal ω) ∂P) atTop (𝓝 (∫ ω, f (X x t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun k ↦ ?_)
      (integrable_const M) (fun k ↦ ae_of_all _ fun ω ↦ hw'M _ _) ?_
    · have h1 : AEMeasurable (fun ω ↦ min (t : ℝ) (e k ω)) P := aemeasurable_const.min (hem k)
      exact (hw'c.measurable.comp_aemeasurable ((aemeasurable_const.sub h1).prodMk
        (hZ.comp_aemeasurable (h1.prodMk aemeasurable_id)))).aestronglyMeasurable
    · filter_upwards [(hX x).ae_continuous] with ω hω
      obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
        (hω.sub (continuous_const (y := x))).continuousOn
      obtain ⟨N, hN⟩ := exists_nat_ge R
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hτ : (t : WithTop ℝ≥0) ≤
          firstExitTime (Metric.ball x ((k : ℝ) + 1)) 0 fun s ↦ X x s ω := by
        by_contra h
        obtain ⟨s, -, hst, hs⟩ := firstExitTime_lt_coe_iff.1 (not_le.1 h)
        refine hs ?_
        rw [mem_ball_iff_norm]
        have h1 : ‖X x s ω - x‖ ≤ R := hR s ⟨zero_le, hst.le⟩
        have h2 : (N : ℝ) ≤ k := Nat.cast_le.2 hk
        linarith
      have he' : e k ω = t := by
        have h1 := he k ω
        rw [min_eq_left hτ] at h1
        exact WithTop.coe_injective h1
      rw [he', min_self, sub_self, Real.toNNReal_coe, hw' 0 le_rfl, hw0]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (key k).symm) hlim

end AnalysisBase.Stochastic
