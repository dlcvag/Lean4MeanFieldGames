/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Translation in `L^p` on a finite-dimensional space

For a finite-dimensional real normed space `E` with an additive Haar measure `μ`:

* `shiftLp h g`: the translate `x ↦ g (x + h)` of `g ∈ L^p(μ)`, as an element of `L^p(μ)`;
* `shiftLp_zero`, `dist_shiftLp`: the zero translate is the identity, and each translation is an
  isometry;
* `continuous_shiftLp`: for `1 ≤ p < ∞`, `h ↦ shiftLp h g` is continuous (Mathlib's
  `Continuous.compMeasurePreservingLp`);
* `exists_translate_eLpNorm_lt`, `tendsto_eLpNorm_translate_sub`: continuity of translation in
  `L^p` for a single function, in `ε`–`δ` form and along a sequence `h_n → 0`.

This is the one implementation of the translation operator for the `L^p`, mollification,
Kolmogorov–Riesz and box Sobolev files.
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace AnalysisBase.Lp

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Bundled continuous right-translation map `h ↦ (x ↦ x + h)`. -/
private def translateMap (F : Type*) [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] : C(F, C(F, F)) :=
  (ContinuousMap.mk (fun p : F × F => p.2 + p.1)
    (continuous_snd.add continuous_fst)).curry

/-- The translation operator on `L^p(μ)` induced by `x ↦ x + h`. -/
def shiftLp {p : ℝ≥0∞} (h : E) (g : Lp ℝ p μ) : Lp ℝ p μ :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right μ h) g

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The translate of `g` is `x ↦ g (x + h)` almost everywhere. -/
lemma coeFn_shiftLp {p : ℝ≥0∞} (h : E) (g : Lp ℝ p μ) :
    ⇑(shiftLp h g) =ᵐ[μ] fun x => g (x + h) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right μ h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shiftLp_zero {p : ℝ≥0∞} (g : Lp ℝ p μ) : shiftLp 0 g = g := by
  ext1
  refine (coeFn_shiftLp 0 g).trans ?_
  filter_upwards with x
  rw [add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Each translation is an isometry of `L^p(μ)`. -/
lemma dist_shiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : E) (g₁ g₂ : Lp ℝ p μ) :
    dist (shiftLp h g₁) (shiftLp h g₂) = dist g₁ g₂ :=
  (Lp.isometry_compMeasurePreserving (measurePreserving_add_right μ h)).dist_eq g₁ g₂

/-- **Strong continuity of translation in `L^p`** (`1 ≤ p < ∞`). -/
lemma continuous_shiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (g : Lp ℝ p μ) :
    Continuous (fun h : E => shiftLp h g) :=
  continuous_const.compMeasurePreservingLp (translateMap E).continuous
    (fun h => measurePreserving_add_right μ h) hp_top

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `shiftLp h (f as an element of L^p) - f` is `x ↦ f (x + h) - f x` almost everywhere. -/
lemma coeFn_shiftLp_toLp_sub {p : ℝ≥0∞} {f : E → ℝ} (hf : MemLp f p μ) (h : E) :
    ⇑(shiftLp h (hf.toLp f) - hf.toLp f) =ᵐ[μ] fun x => f (x + h) - f x := by
  have h_comp_ae : ⇑(shiftLp h (hf.toLp f)) =ᵐ[μ] fun x => f (x + h) :=
    (coeFn_shiftLp h _).trans
      ((measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [Lp.coeFn_sub (shiftLp h (hf.toLp f)) (hf.toLp f), h_comp_ae, hf.coeFn_toLp]
    with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3]

/-- **Continuity of translation in `L^p`** for a single function (`1 ≤ p < ∞`). -/
theorem exists_translate_eLpNorm_lt {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → ℝ}
    (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p μ < ENNReal.ofReal ε := by
  have : Fact (1 ≤ p) := ⟨hp_one⟩
  let u := hf.toLp f
  have h_cont := (continuous_shiftLp hp_top u).tendsto 0
  rw [shiftLp_zero] at h_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (h_cont (Metric.ball_mem_nhds u hε))
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hh_mem : h ∈ Metric.ball (0 : E) δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hh
  have h_dist : dist (shiftLp h u) u < ε := by
    simpa [Metric.mem_ball] using hδ_sub hh_mem
  rw [← eLpNorm_congr_ae (coeFn_shiftLp_toLp_sub hf h)]
  rw [dist_eq_norm, Lp.norm_def] at h_dist
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (shiftLp h u - u))]
  exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr h_dist

/-- **Continuity of translation in `L^p`** along a sequence `h_n → 0`. -/
theorem tendsto_eLpNorm_translate_sub {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → ℝ}
    (hf : MemLp f p μ) {h : ℕ → E} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f (x + h n) - f x) p μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact Eventually.of_forall fun n => le_top
  obtain ⟨δ, hδ, hlt⟩ := exists_translate_eLpNorm_lt hp_one hp_top hf
    (ε := ε.toReal) (ENNReal.toReal_pos hε.ne' hεt)
  have : ∀ᶠ n in atTop, ‖h n‖ < δ := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hh)
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [this] with n hn
  have := hlt (h n) hn
  rw [ENNReal.ofReal_toReal hεt] at this
  exact this.le

end

end AnalysisBase.Lp
