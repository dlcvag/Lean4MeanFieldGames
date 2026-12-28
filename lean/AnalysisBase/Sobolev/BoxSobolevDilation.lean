/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Dilations about a point: measures, weak derivatives, continuity in `L^p`

The first half of the density proof of `W^{1,p}` on a convex open set (Brezis, Theorem 9.2,
star-shaped case): the dilation `dil c r x = c + r (x - c)` about a point `c`, `0 < r < 1`, maps a
convex open set `U ∋ c` strictly inside itself, so `f ∘ dil c r` is defined on a neighbourhood of
the closure of `U`. Everything is stated on a finite-dimensional real normed space `E` with an
additive Haar measure `μ`, so that it applies to a box in `Fin N → ℝ` and to a time cylinder
in `ℝ × (Fin N → ℝ)`.

* `HasWeakDerivOn μ U e f g`: `g` is the weak derivative of `f` along the vector `e` on the open
  set `U` (tests: smooth, compact support inside `U`; no integrability is built in).
* `map_dil`, `integral_comp_dil`, `setIntegral_comp_dil`, `eLpNorm_comp_dil_le`: how a dilation
  scales the measure.
* `HasWeakDerivOn.comp_dil`: the weak derivative of `f ∘ dil c r` is `r • (g ∘ dil c r)` on the
  preimage of `U`.
* `tendsto_eLpNorm_comp_dil_sub`: `f ∘ dil c r → f` in `L^p(μ)` as `r → 1`, for `1 ≤ p < ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Weak derivative along a vector `e` on an open set `U`**: `∫_U g φ = -∫_U f ∂_e φ` for every
smooth `φ` with compact support contained in `U`. -/
def HasWeakDerivOn (μ : Measure E) (U : Set E) (e : E) (f g : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, g x * φ x ∂μ = -∫ x in U, f x * fderiv ℝ φ x e ∂μ

/-- The dilation of ratio `r` about `c`. -/
def dil (c : E) (r : ℝ) (x : E) : E := c + r • (x - c)

theorem continuous_dil (c : E) (r : ℝ) : Continuous (dil c r) := by
  unfold dil; fun_prop

theorem dil_inv_dil (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) : dil c r⁻¹ (dil c r x) = x := by
  simp [dil, smul_smul, hr]

theorem dil_dil_inv (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) : dil c r (dil c r⁻¹ x) = x := by
  simp [dil, smul_smul, hr]

/-- The dilation as a homeomorphism. -/
def dilHomeo (c : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun := dil c r
  invFun := dil c r⁻¹
  left_inv := dil_inv_dil c hr
  right_inv := dil_dil_inv c hr
  continuous_toFun := continuous_dil c r
  continuous_invFun := continuous_dil c r⁻¹

theorem dilHomeo_apply (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) : dilHomeo c hr x = dil c r x := rfl

theorem measurableEmbedding_dil (c : E) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (dil c r) :=
  (dilHomeo c hr).measurableEmbedding

theorem dil_eq_comp (c : E) (r : ℝ) :
    dil c r = (fun y => y + (c - r • c)) ∘ (fun x => r • x) := by
  funext x
  simp [dil, sub_eq_add_neg, add_left_comm]

/-- **A dilation scales Haar measure by `(r ^ d)⁻¹`** (`d = dim E`). -/
theorem map_dil (c : E) {r : ℝ} (hr : 0 < r) :
    Measure.map (dil c r) μ = ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • μ := by
  have h1 : Measure.map (fun x : E => r • x) μ =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ := Measure.map_addHaar_smul μ hr.ne'
  have habs : |(r ^ Module.finrank ℝ E)⁻¹| = (r ^ Module.finrank ℝ E)⁻¹ :=
    abs_of_nonneg (by positivity)
  rw [habs] at h1
  have hm := Measure.map_map (μ := μ) (g := fun y : E => y + (c - r • c))
    (f := fun x : E => r • x) (by fun_prop) (by fun_prop)
  rw [dil_eq_comp, ← hm, h1, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_id.add_const _).aemeasurable

/-- Integral of a function composed with a dilation. -/
theorem integral_comp_dil (c : E) {r : ℝ} (hr : 0 < r) (F : E → ℝ) :
    ∫ x, F (dil c r x) ∂μ = (r ^ Module.finrank ℝ E)⁻¹ * ∫ y, F y ∂μ := by
  have h := (measurableEmbedding_dil c hr.ne').integral_map (μ := μ) F
  rw [map_dil c hr, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  exact h.symm

/-- Set integral of a function composed with a dilation, over the preimage of a set. -/
theorem setIntegral_comp_dil (c : E) {r : ℝ} (hr : 0 < r) (U : Set E) (F : E → ℝ) :
    ∫ x in dil c r ⁻¹' U, F (dil c r x) ∂μ =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in U, F y ∂μ := by
  have h := (measurableEmbedding_dil c hr.ne').setIntegral_map (μ := μ) F U
  rw [map_dil c hr, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  exact h.symm

/-! ### Norms under a dilation -/

theorem aestronglyMeasurable_comp_dil (c : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => f (dil c r x)) μ := by
  have hm : AEStronglyMeasurable f (Measure.map (dil c r) μ) := by
    rw [map_dil c hr]; exact hf.smul_measure _
  exact hm.comp_aemeasurable (measurableEmbedding_dil c hr.ne').measurable.aemeasurable

/-- `L^p` norm of a function composed with a dilation (`p < ∞`). -/
theorem eLpNorm_comp_dil {p : ℝ≥0∞} (hp : p ≠ ⊤) (c : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => f (dil c r x)) p μ =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) ^ (1 / p).toReal * eLpNorm f p μ := by
  have h := eLpNorm_map_measure (μ := μ) (f := dil c r) (p := p) (g := f)
    (by rw [map_dil c hr]; exact hf.smul_measure _)
    (measurableEmbedding_dil c hr.ne').measurable.aemeasurable
  rw [map_dil c hr, eLpNorm_smul_measure_of_ne_top hp f _ hf] at h
  rw [← Function.comp_def, ← h, smul_eq_mul]

theorem memLp_comp_dil {p : ℝ≥0∞} (hp : p ≠ ⊤) (c : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : MemLp f p μ) : MemLp (fun x => f (dil c r x)) p μ := by
  unfold MemLp
  rw [eLpNorm_comp_dil hp c hr hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top) hf

/-! ### Weak derivatives under a dilation -/

theorem contDiff_dil (c : E) (r : ℝ) : ContDiff ℝ ∞ (dil c r) := by
  unfold dil
  exact contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem hasFDerivAt_dil (c : E) (r : ℝ) (x : E) :
    HasFDerivAt (dil c r) (r • ContinuousLinearMap.id ℝ E) x := by
  unfold dil
  exact (((hasFDerivAt_id x).sub_const c).const_smul r).const_add c

/-- **The weak derivative of `f ∘ dil c r`** on the preimage of `U` is `r • (g ∘ dil c r)`. -/
theorem HasWeakDerivOn.comp_dil {U : Set E} {e : E} {f g : E → ℝ}
    (h : HasWeakDerivOn μ U e f g) (c : E) {r : ℝ} (hr : 0 < r) :
    HasWeakDerivOn μ (dil c r ⁻¹' U) e (fun x => f (dil c r x))
      (fun x => r * g (dil c r x)) := by
  intro φ hφ hφc hφs
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  set φt : E → ℝ := fun y => φ (dil c r⁻¹ y) with hφt
  have hφt_smooth : ContDiff ℝ ∞ φt := hφ.comp (contDiff_dil c r⁻¹)
  have hφt_cs : HasCompactSupport φt := hφc.comp_homeomorph (dilHomeo c (inv_ne_zero hr.ne'))
  have hφt_ts : tsupport φt ⊆ U := by
    set H := dilHomeo c (inv_ne_zero hr.ne') with hH
    have e1 : tsupport φt = H ⁻¹' tsupport φ := by
      unfold tsupport
      have : φt = φ ∘ H := rfl
      rw [this, Function.support_comp_eq_preimage, H.preimage_closure]
    intro y hy
    rw [e1] at hy
    have := hφs hy
    simpa [hH, dilHomeo_apply, dil_dil_inv c hr.ne'] using this
  have hder : ∀ y, fderiv ℝ φt y e = r⁻¹ * fderiv ℝ φ (dil c r⁻¹ y) e := by
    intro y
    have h1 : HasFDerivAt φt
        ((fderiv ℝ φ (dil c r⁻¹ y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        (hasFDerivAt_dil c r⁻¹ y)
    rw [h1.fderiv]
    simp
  have key := h φt hφt_smooth hφt_cs hφt_ts
  have A : ∫ x in dil c r ⁻¹' U, g (dil c r x) * φ x ∂μ =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in U, g y * φt y ∂μ := by
    rw [← setIntegral_comp_dil c hr U (fun y => g y * φt y)]
    congr 1; funext x
    simp only [hφt, dil_inv_dil c hr.ne']
  have B : ∫ x in dil c r ⁻¹' U, f (dil c r x) * fderiv ℝ φ x e ∂μ =
      r * ((r ^ Module.finrank ℝ E)⁻¹ * ∫ y in U, f y * fderiv ℝ φt y e ∂μ) := by
    rw [← setIntegral_comp_dil c hr U (fun y => f y * fderiv ℝ φt y e), ← integral_const_mul]
    congr 1; funext x
    simp only [hder, dil_inv_dil c hr.ne']
    field_simp
  have hL : ∫ x in dil c r ⁻¹' U, r * g (dil c r x) * φ x ∂μ =
      r * ∫ x in dil c r ⁻¹' U, g (dil c r x) * φ x ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext x; ring
  rw [hL, A, B, key]
  ring

/-! ### Continuity of dilations in `L^p` -/

/-- `g ∘ dil c r → g` in `L^p` as `r → 1` for continuous `g` with compact support. -/
theorem tendsto_eLpNorm_comp_dil_sub_of_hasCompactSupport {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (c : E) {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun r : ℝ => eLpNorm (fun x => g (dil c r x) - g x) p μ) (𝓝 1) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hunif : UniformContinuous g :=
    hg.uniformContinuous_of_tendsto_cocompact hgc.is_zero_at_infty
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall c
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set K : Set E := Metric.closedBall c (2 * R') with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηlt⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (y := 1 / p.toReal) (by positivity) hKfin) hε.ne'
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 hunif (η : ℝ) (by exact_mod_cast hη0)
  have hev : ∀ᶠ r in 𝓝 (1 : ℝ), |r - 1| < min (1 / 2) (δ / (2 * R' + 1)) := by
    have : Tendsto (fun r : ℝ => |r - 1|) (𝓝 1) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => |r - 1|) (𝓝 1) (𝓝 |(1 : ℝ) - 1|) :=
        ((continuous_id.sub continuous_const).abs).tendsto (1 : ℝ)
      simpa using h
    exact this.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [hev] with r hr
  have hr1 : |r - 1| < 1 / 2 := hr.trans_le (min_le_left _ _)
  have hr2 : |r - 1| < δ / (2 * R' + 1) := hr.trans_le (min_le_right _ _)
  have hrhalf : 1 / 2 < r := by
    have := (abs_lt.1 hr1).1; linarith
  have hpt : ∀ x, ‖g (dil c r x) - g x‖ ≤ ‖K.indicator (fun _ => (η : ℝ)) x‖ := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (NNReal.coe_nonneg η)]
      have hxc : ‖x - c‖ ≤ 2 * R' := by simpa [hK, dist_eq_norm] using hx
      have hd : dist (dil c r x) x < δ := by
        have : dil c r x - x = (r - 1) • (x - c) := by
          simp only [dil, sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
        calc |r - 1| * ‖x - c‖ ≤ |r - 1| * (2 * R') := by gcongr
          _ ≤ |r - 1| * (2 * R' + 1) := by nlinarith [abs_nonneg (r - 1)]
          _ < δ / (2 * R' + 1) * (2 * R' + 1) := by gcongr
          _ = δ := by field_simp
      exact (hδ hd).le
    · rw [Set.indicator_of_notMem hx]
      have h1 : g x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hxs
        have := hR hxs
        simp only [Metric.mem_closedBall, dist_eq_norm] at this
        simp only [hK, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
        linarith [hR'0, le_max_left R 0]
      have h2 : g (dil c r x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hxs
        have := hR hxs
        simp only [Metric.mem_closedBall, dist_eq_norm] at this
        simp only [hK, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
        have e : dil c r x - c = r • (x - c) := by simp [dil]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
        nlinarith [le_max_left R 0, norm_nonneg (x - c)]
      simp [h1, h2]
  have hmeas : AEStronglyMeasurable (fun x => g (dil c r x) - g x) μ :=
    ((hg.comp (continuous_dil c r)).sub hg).aestronglyMeasurable
  calc eLpNorm (fun x => g (dil c r x) - g x) p μ
      ≤ eLpNorm (K.indicator fun _ => (η : ℝ)) p μ := eLpNorm_mono hmeas hpt
    _ = ‖(η : ℝ)‖ₑ * μ K ^ (1 / p.toReal) :=
        eLpNorm_indicator_const hKc.measurableSet.nullMeasurableSet hp0 hp_top
    _ ≤ ε := by
      rw [Real.enorm_of_nonneg (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal]
      exact hηlt.le

/-- The triangle inequality for `L^p` norms of differences. -/
theorem eLpNorm_sub_le_add {ν : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p) (a b d : E → ℝ) :
    eLpNorm (fun x => a x - b x) p ν ≤
      eLpNorm (fun x => a x - d x) p ν + eLpNorm (fun x => d x - b x) p ν := by
  have h : (fun x => a x - b x) = (fun x => a x - d x) + (fun x => d x - b x) := by
    funext x; simp
  rw [h]
  exact eLpNorm_add_le hp

/-- **Continuity of dilations in `L^p`**: `f ∘ dil c r → f` in `L^p(μ)` as `r → 1`, for
`f ∈ L^p(μ)` and `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_comp_dil_sub {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (c : E)
    {f : E → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun r : ℝ => eLpNorm (fun x => f (dil c r x) - f x) p μ) (𝓝 1) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) ^ (1 / p).toReal with hA
  have hAtop : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨c₁, hc₁0, hc₁⟩ := ENNReal.exists_pos_mul_lt (a := A + 1) (by finiteness) hε2
  obtain ⟨g, hgc, hfg, hg, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top (ε := c₁) hc₁0.ne'
  have hev := (tendsto_eLpNorm_comp_dil_sub_of_hasCompactSupport (μ := μ) hp hp_top c hg hgc)
  rw [ENNReal.tendsto_nhds_zero] at hev
  have hev2 := hev (ε / 2) (ENNReal.half_pos hε.ne')
  have hIoo : ∀ᶠ r in 𝓝 (1 : ℝ), r ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hev2, hIoo] with r hr hrI
  have hr0 : 0 < r := by linarith [hrI.1]
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hgm' : AEStronglyMeasurable g μ := hgm.aestronglyMeasurable
  have hfg_m : AEStronglyMeasurable (f - g) μ := hfm.sub hgm'
  have hcm : AEStronglyMeasurable (fun x => g (dil c r x)) μ :=
    (hg.comp (continuous_dil c r)).aestronglyMeasurable
  have hfd : AEStronglyMeasurable (fun x => f (dil c r x)) μ :=
    (aestronglyMeasurable_comp_dil c hr0 hfm)
  have h1 : eLpNorm (fun x => (f - g) (dil c r x)) p μ ≤ A * c₁ := by
    rw [eLpNorm_comp_dil hp_top c hr0 hfg_m]
    gcongr
    · refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) ENNReal.toReal_nonneg
      have h2 : (1 / 2 : ℝ) ^ Module.finrank ℝ E ≤ r ^ Module.finrank ℝ E :=
        pow_le_pow_left₀ (by norm_num) hrI.1.le _
      have h3 : ((r ^ Module.finrank ℝ E)⁻¹) ≤ ((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ :=
        inv_anti₀ (by positivity) h2
      simpa [one_div, inv_pow] using h3
  have hsum : eLpNorm (fun x => f (dil c r x) - f x) p μ ≤
      eLpNorm (fun x => (f - g) (dil c r x)) p μ + (eLpNorm (fun x => g (dil c r x) - g x) p μ +
        eLpNorm (f - g) p μ) := by
    refine (eLpNorm_sub_le_add hp (fun x => f (dil c r x)) f (fun x => g (dil c r x))).trans ?_
    gcongr
    · exact le_of_eq (by congr 1)
    · refine (eLpNorm_sub_le_add hp (fun x => g (dil c r x)) f g).trans ?_
      gcongr
      rw [eLpNorm_sub_comm]
      exact le_of_eq (by congr 1)
  calc eLpNorm (fun x => f (dil c r x) - f x) p μ
      ≤ A * c₁ + (ε / 2 + c₁) := hsum.trans (by gcongr)
    _ = (A + 1) * c₁ + ε / 2 := by ring
    _ ≤ ε / 2 + ε / 2 := by
      gcongr
      rw [mul_comm]; exact hc₁.le
    _ = ε := ENNReal.add_halves ε

/-- `r • (h ∘ dil c r) → h` in `L^p` as `r → 1`. -/
theorem tendsto_eLpNorm_smul_comp_dil_sub {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (c : E)
    {h : E → ℝ} (hh : MemLp h p μ) :
    Tendsto (fun r : ℝ => eLpNorm (fun x => r * h (dil c r x) - h x) p μ) (𝓝 1) (𝓝 0) := by
  have hhm : AEStronglyMeasurable h μ := hh.aestronglyMeasurable
  have hb := tendsto_eLpNorm_comp_dil_sub hp hp_top c hh
  have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal |r| * eLpNorm (fun x => h (dil c r x) - h x) p μ +
      ENNReal.ofReal |r - 1| * eLpNorm h p μ) (𝓝 1) (𝓝 0) := by
    have hc1 : Tendsto (fun r : ℝ => ENNReal.ofReal |r|) (𝓝 1) (𝓝 1) := by
      have : Tendsto (fun r : ℝ => |r|) (𝓝 1) (𝓝 |(1 : ℝ)|) := continuous_abs.tendsto 1
      simpa using (ENNReal.tendsto_ofReal this)
    have hc0 : Tendsto (fun r : ℝ => ENNReal.ofReal |r - 1|) (𝓝 1) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => |r - 1|) (𝓝 1) (𝓝 |(1 : ℝ) - 1|) :=
        ((continuous_id.sub continuous_const).abs).tendsto (1 : ℝ)
      simpa using (ENNReal.tendsto_ofReal this)
    have e1 := ENNReal.Tendsto.mul hc1 (Or.inl one_ne_zero) hb (Or.inr ENNReal.one_ne_top)
    have e2 := ENNReal.Tendsto.mul_const hc0 (Or.inr hh.ne)
    simpa using e1.add e2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hr0 : 0 < r := hr
  have hsplit : (fun x => r * h (dil c r x) - h x) =
      r • (fun x => h (dil c r x) - h x) + (r - 1) • h := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans (add_le_add (eLpNorm_const_smul_le.trans ?_)
    (eLpNorm_const_smul_le.trans ?_))
  · rw [Real.enorm_eq_ofReal_abs]
  · rw [Real.enorm_eq_ofReal_abs]

end

end

end AnalysisBase.Sobolev.BoxSobolev
