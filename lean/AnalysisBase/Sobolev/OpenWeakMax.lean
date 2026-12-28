/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakChainRule

/-!
# Positive part and maximum of weakly differentiable functions on an open set

Let `u` have weak derivative `g` on an open set `U`.

* `HasWeakDerivOn.posPart`: `max u 0` has weak derivative `1_{u > 0} g`.
* `HasWeakDerivOn.ae_eq_zero_of_eq_const`: `g = 0` almost everywhere on each level set `{u = c}`.
* `HasWeakDerivOn.max`: if `u`, `w` have weak derivatives `g`, `h`, then `max u w` has weak
  derivative `g` on `{u > w}` and `h` on `{u ≤ w}`, and `ae_eq_on_eq` says `g = h` almost
  everywhere on `{u = w}`.
* `MemW1pOn.posPart`, `MemW1pOn.max`: the corresponding statements for `W^{1,p}(U)`.

The positive part is obtained from the chain rule (`HasWeakDerivOn.comp_contDiff`) applied to the
`C¹` functions `smoothRamp δ`, which have derivative `θ(t / δ)` with `θ` the smooth transition
function, and let `δ → 0`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

/-! ### The functions `smoothRamp δ` -/

/-- A `C¹` approximation of `t ↦ max t 0`: `∫₀ᵗ θ(s / δ) ds`, `θ` the smooth transition. -/
def smoothRamp (δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

theorem continuous_smoothTransition_div (δ : ℝ) :
    Continuous fun s : ℝ => Real.smoothTransition (s / δ) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const δ)

theorem hasDerivAt_smoothRamp (δ t : ℝ) :
    HasDerivAt (smoothRamp δ) (Real.smoothTransition (t / δ)) t :=
  ((continuous_smoothTransition_div δ).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem deriv_smoothRamp (δ t : ℝ) : deriv (smoothRamp δ) t = Real.smoothTransition (t / δ) :=
  (hasDerivAt_smoothRamp δ t).deriv

theorem contDiff_smoothRamp (δ : ℝ) : ContDiff ℝ 1 (smoothRamp δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothRamp δ t).differentiableAt, ?_⟩
  have : deriv (smoothRamp δ) = fun t => Real.smoothTransition (t / δ) :=
    funext (deriv_smoothRamp δ)
  rw [this]
  exact continuous_smoothTransition_div δ

theorem abs_deriv_smoothRamp_le (δ t : ℝ) : |deriv (smoothRamp δ) t| ≤ 1 := by
  rw [deriv_smoothRamp, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem smoothRamp_zero (δ : ℝ) : smoothRamp δ 0 = 0 := by simp [smoothRamp]

theorem abs_smoothRamp_le (δ t : ℝ) : |smoothRamp δ t| ≤ |t| := by
  have := abs_sub_le_of_abs_deriv_le (contDiff_smoothRamp δ) (abs_deriv_smoothRamp_le δ) t 0
  simpa [smoothRamp_zero] using this

theorem smoothRamp_eq_zero_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) : smoothRamp δ t = 0 := by
  unfold smoothRamp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [Set.uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hδ.le)

theorem le_smoothRamp {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : t - δ ≤ smoothRamp δ t := by
  unfold smoothRamp
  have hc := continuous_smoothTransition_div δ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
    intervalIntegral.integral_nonneg hδ.le fun s _ => Real.smoothTransition.nonneg _
  have h2 : ∫ s in δ..t, Real.smoothTransition (s / δ) = t - δ := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
  linarith

theorem tendsto_smoothRamp (t : ℝ) :
    Tendsto (fun m : ℕ => smoothRamp (1 / ((m : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]
    refine tendsto_const_nhds.congr fun m => ?_
    exact (smoothRamp_eq_zero_of_nonpos (hpos m) ht).symm
  · rw [max_eq_left ht.le]
    have hev : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < t := hδ0.eventually (gt_mem_nhds ht)
    have hlow : Tendsto (fun m : ℕ => t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hδ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with m hm
      exact le_smoothRamp (hpos m) hm.le
    · refine Eventually.of_forall fun m => ?_
      have := abs_smoothRamp_le (1 / ((m : ℝ) + 1)) t
      rw [abs_of_pos ht] at this
      exact (le_abs_self _).trans this

theorem tendsto_deriv_smoothRamp (t : ℝ) :
    Tendsto (fun m : ℕ => deriv (smoothRamp (1 / ((m : ℝ) + 1))) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  simp_rw [deriv_smoothRamp]
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    have hev : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < t := hδ0.eventually (gt_mem_nhds ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    exact (Real.smoothTransition.one_of_one_le ((one_le_div (hpos m)).2 hm.le)).symm
  · simp only [ht, ↓reduceIte]
    refine tendsto_const_nhds.congr fun m => ?_
    exact (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (not_lt.1 ht) (hpos m).le)).symm

/-! ### The positive part -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E}
  {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}

/-- `{a > 0} ∩ k` is null measurable for a function integrable on `k`. -/
theorem nullMeasurableSet_pos {k : Set E} {a : E → ℝ} (ha : AEStronglyMeasurable a (μ.restrict k)) :
    NullMeasurableSet {x | 0 < a x} (μ.restrict k) :=
  nullMeasurableSet_lt aemeasurable_const ha.aemeasurable

/-- The indicator of `{0 < a}` times a locally integrable function is locally integrable, for `a`
locally integrable. -/
theorem LocallyIntegrableOn.indicator_pos {α : Type*} [NormedAddCommGroup α] {f : E → α}
    {a : E → ℝ} (hU : IsOpen U) (ha : LocallyIntegrableOn a U μ)
    (hf : LocallyIntegrableOn f U μ) : LocallyIntegrableOn ({x | 0 < a x}.indicator f) U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro k hk hkc
  have h1 := hf.integrableOn_compact_subset hk hkc
  have h2 := ha.integrableOn_compact_subset hk hkc
  have h1' : Integrable f (μ.restrict k) := h1
  refine h1'.norm.mono' (h1'.aestronglyMeasurable.indicator₀
    (nullMeasurableSet_pos h2.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  by_cases hx : 0 < a x
  · simp [indicator_of_mem (show x ∈ {x | 0 < a x} from hx)]
  · simp [indicator_of_notMem (show x ∉ {x | 0 < a x} from hx)]

/-- **The positive part.** If `u` has weak derivative `g` on `U`, then `max u 0` has weak
derivative `1_{u > 0} g`. -/
theorem HasWeakDerivOn.posPart (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) :
    HasWeakDerivOn μ U (fun x => max (u x) 0) ({x | 0 < u x}.indicator g) := by
  refine ⟨?_, LocallyIntegrableOn.indicator_pos hU h.1 h.2.1, fun φ hφ v => ?_⟩
  · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro k hk hkc
    exact (h.1.integrableOn_compact_subset hk hkc).pos_part
  have hF1 : ∀ m : ℕ, ContDiff ℝ 1 (smoothRamp (1 / ((m : ℝ) + 1))) := fun m =>
    contDiff_smoothRamp _
  have hc := fun m : ℕ => h.comp_contDiff hU (hF1 m) (abs_deriv_smoothRamp_le _)
  have hid := fun m : ℕ => (hc m).2.2 φ hφ v
  have hI1 := h.integrableOn_mul_fderiv hU hφ v
  have hI2 := h.integrableOn_apply_mul hU hφ v
  have L1 : Tendsto (fun m : ℕ => ∫ x in U, smoothRamp (1 / ((m : ℝ) + 1)) (u x) *
      fderiv ℝ φ x v ∂μ) atTop (𝓝 (∫ x in U, max (u x) 0 * fderiv ℝ φ x v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x * fderiv ℝ φ x v‖) ?_ hI1.norm
      ?_ ?_
    · intro m
      exact (((contDiff_smoothRamp _).continuous.comp_aestronglyMeasurable
        h.1.aestronglyMeasurable)).mul (hφ.continuous_fderiv_apply v).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using abs_smoothRamp_le (1 / ((m : ℝ) + 1)) (u x)
    · exact ae_of_all _ fun x => (tendsto_smoothRamp (u x)).mul_const _
  have L2 : Tendsto (fun m : ℕ => ∫ x in U, (deriv (smoothRamp (1 / ((m : ℝ) + 1))) (u x) • g x) v *
      φ x ∂μ) atTop (𝓝 (∫ x in U, ({x | 0 < u x}.indicator g) x v * φ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x v * φ x‖) ?_ hI2.norm ?_ ?_
    · intro m
      have h1 : AEStronglyMeasurable (fun x => deriv (smoothRamp (1 / ((m : ℝ) + 1))) (u x))
          (μ.restrict U) :=
        ((contDiff_smoothRamp _).continuous_deriv le_rfl).comp_aestronglyMeasurable
          h.1.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x => g x v) (μ.restrict U) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1).aestronglyMeasurable
      have e : (fun x => (deriv (smoothRamp (1 / ((m : ℝ) + 1))) (u x) • g x) v * φ x) =
          fun x => deriv (smoothRamp (1 / ((m : ℝ) + 1))) (u x) * g x v * φ x := by
        funext x; simp
      rw [e]
      exact (h1.mul h2).mul hφ.continuous.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun x => ?_
      simp only [smul_apply, smul_eq_mul]
      rw [norm_mul, norm_mul, norm_mul]
      have hd : ‖deriv (smoothRamp (1 / ((m : ℝ) + 1))) (u x)‖ ≤ 1 := by
        simpa using abs_deriv_smoothRamp_le (1 / ((m : ℝ) + 1)) (u x)
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (mul_nonneg (norm_nonneg (g x v))
        (norm_nonneg (φ x)))]
    · refine ae_of_all _ fun x => ?_
      have := (tendsto_deriv_smoothRamp (u x)).mul_const (g x v * φ x)
      by_cases hx : 0 < u x
      · simp only [hx, ↓reduceIte, one_mul] at this
        simp only [smul_apply, smul_eq_mul, indicator_of_mem (show x ∈ {x | 0 < u x} from hx)]
        simpa [mul_assoc] using this
      · simp only [hx, ↓reduceIte, zero_mul] at this
        simp only [smul_apply, smul_eq_mul,
          indicator_of_notMem (show x ∉ {x | 0 < u x} from hx), zero_apply]
        simpa [mul_assoc] using this
  have key := tendsto_nhds_unique (L1.congr hid) L2.neg
  simpa using key

/-- **Level sets.** If `u` has weak derivative `g` on `U`, then `g = 0` almost everywhere on every
level set `{u = c}`. -/
theorem HasWeakDerivOn.ae_eq_zero_of_eq_const (hU : IsOpen U) (h : HasWeakDerivOn μ U u g)
    (c : ℝ) : ∀ᵐ x ∂μ, x ∈ U → u x = c → g x = 0 := by
  -- `a = u - c` has the same weak derivative
  have hconst : HasWeakDerivOn μ U (fun _ : E => c) (fun x => fderiv ℝ (fun _ : E => c) x) :=
    hasWeakDerivOn_of_contDiffOn hU contDiffOn_const
  have ha : HasWeakDerivOn μ U (fun x => u x - c) g := by
    have := h.sub hU hconst
    refine this.congr (Eventually.of_forall fun x => rfl) (Eventually.of_forall fun x => ?_)
    simp
  have hP := ha.posPart hU
  have hN := ha.neg.posPart hU
  have hdiff := hP.sub hU hN
  have hsame : HasWeakDerivOn μ U (fun x => u x - c)
      ({x | 0 < u x - c}.indicator g - {x | 0 < (-(fun x => u x - c)) x}.indicator (-g)) := by
    refine hdiff.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => rfl)
    simp only [Pi.neg_apply, Pi.sub_apply]
    rcases le_total (u x - c) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  filter_upwards [ha.unique hU hsame] with x hx hxU hxc
  rw [hx hxU]
  simp [hxc]

/-- **The maximum of two weakly differentiable functions.** If `u`, `w` have weak derivatives
`g`, `h` on `U`, then `max u w` has weak derivative `g` on `{w < u}` and `h` elsewhere. -/
theorem HasWeakDerivOn.max (hU : IsOpen U) (hu : HasWeakDerivOn μ U u g)
    (hw : HasWeakDerivOn μ U w h) :
    HasWeakDerivOn μ U (fun x => Max.max (u x) (w x))
      (fun x => if w x < u x then g x else h x) := by
  have hsub := (hu.sub hU hw).posPart hU
  have hadd := hw.add hU hsub
  refine hadd.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (u x) (w x) with h0 | h0
    · rw [max_eq_right h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_left (by linarith)]; ring
  · by_cases hx : w x < u x
    · have : x ∈ {x | 0 < u x - w x} := by simpa using hx
      simp [hx]
    · have : x ∉ {x | 0 < u x - w x} := by simpa using hx
      simp [hx]

/-- On the set where two weakly differentiable functions agree, their weak derivatives agree
almost everywhere. -/
theorem HasWeakDerivOn.ae_eq_on_eq (hU : IsOpen U) (hu : HasWeakDerivOn μ U u g)
    (hw : HasWeakDerivOn μ U w h) : ∀ᵐ x ∂μ, x ∈ U → u x = w x → g x = h x := by
  have := (hu.sub hU hw).ae_eq_zero_of_eq_const hU 0
  filter_upwards [this] with x hx hxU hxw
  have := hx hxU (by simp [hxw])
  simpa [sub_eq_zero] using this

/-! ### The Sobolev classes -/

/-- The positive part of a `W^{1,p}(U)` function is in `W^{1,p}(U)`. -/
theorem MemW1pOn.posPart (hU : IsOpen U) {p : ℝ≥0∞} (h : MemW1pOn μ U p u g) :
    MemW1pOn μ U p (fun x => max (u x) 0) ({x | 0 < u x}.indicator g) := by
  refine ⟨?_, ?_, h.2.2.posPart hU⟩
  · refine h.1.mono (hu_meas h) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rcases le_total (u x) 0 with h0 | h0
    · rw [max_eq_right h0]; simp
    · rw [max_eq_left h0]
  · refine h.2.1.mono ?_ (ae_of_all _ fun x => ?_)
    · exact h.2.1.aestronglyMeasurable.indicator₀
        (nullMeasurableSet_lt aemeasurable_const h.1.aestronglyMeasurable.aemeasurable)
    · by_cases hx : 0 < u x
      · simp [indicator_of_mem (show x ∈ {x | 0 < u x} from hx)]
      · simp [indicator_of_notMem (show x ∉ {x | 0 < u x} from hx)]
where
  hu_meas {p : ℝ≥0∞} (h : MemW1pOn μ U p u g) :
      AEStronglyMeasurable (fun x => max (u x) 0) (μ.restrict U) :=
    h.1.aestronglyMeasurable.aemeasurable.max aemeasurable_const |>.aestronglyMeasurable

/-- **The maximum of two `W^{1,p}(U)` functions is in `W^{1,p}(U)`.** -/
theorem MemW1pOn.max (hU : IsOpen U) {p : ℝ≥0∞} (hu : MemW1pOn μ U p u g)
    (hw : MemW1pOn μ U p w h) :
    MemW1pOn μ U p (fun x => Max.max (u x) (w x))
      (fun x => if w x < u x then g x else h x) := by
  refine ⟨?_, ?_, hu.2.2.max hU hw.2.2⟩
  · refine (hu.1.norm.add hw.1.norm).mono
      (hu.1.aestronglyMeasurable.aemeasurable.max hw.1.aestronglyMeasurable.aemeasurable
        |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    have hn : ‖Max.max (u x) (w x)‖ ≤ ‖u x‖ + ‖w x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (u x) (w x) with h0 | h0
      · rw [max_eq_right h0]; linarith [abs_nonneg (u x)]
      · rw [max_eq_left h0]; linarith [abs_nonneg (w x)]
    refine hn.trans (le_of_eq ?_)
    exact (Real.norm_of_nonneg (by positivity)).symm
  · have hset : NullMeasurableSet {x | w x < u x} (μ.restrict U) :=
      nullMeasurableSet_lt hw.1.aestronglyMeasurable.aemeasurable
        hu.1.aestronglyMeasurable.aemeasurable
    have hm : AEStronglyMeasurable (fun x => if w x < u x then g x else h x) (μ.restrict U) := by
      have : (fun x => if w x < u x then g x else h x) =
          {x | w x < u x}.indicator g + {x | w x < u x}ᶜ.indicator h := by
        funext x
        by_cases hx : w x < u x
        · simp [hx]
        · simp [hx]
      rw [this]
      exact (hu.2.1.aestronglyMeasurable.indicator₀ hset).add
        (hw.2.1.aestronglyMeasurable.indicator₀ hset.compl)
    refine (hu.2.1.norm.add hw.2.1.norm).mono hm (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    have hn : ‖(if w x < u x then g x else h x)‖ ≤ ‖g x‖ + ‖h x‖ := by
      by_cases hx : w x < u x
      · simp only [hx, ↓reduceIte]; exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [hx, ↓reduceIte]; exact le_add_of_nonneg_left (norm_nonneg _)
    refine hn.trans (le_of_eq ?_)
    exact (Real.norm_of_nonneg (by positivity)).symm

end

end AnalysisBase.Sobolev.OpenWeak
