/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.SimonCompactnessBox
import AnalysisBase.TimeSpaces.SimonConvexExt
import AnalysisBase.Sobolev.ConvexEmbeddings

/-!
# Simon's compactness over a bounded convex `C²` domain

The domain analogue of `simon_Lp_compact_c1` (`SimonCompactnessBox`): a sequence `u k` of `C¹`
functions on the space-time `ℝ × E`, bounded in `L¹(0,T; W^{1,r}(Ω))` over a bounded convex `C²`
domain `Ω ⊆ E` and with `∂ₜ u k` bounded in `L¹((0,T) × Ω)`, has a subsequence converging to a
measurable `F` in `L¹(0,T; L^p(Ω))` with the weight `ρ(t) = min(t, T - t)` (so on every compact
subinterval of `(0,T)`), and, along a further subsequence, in `L^p(Ω)` for almost every
`t ∈ (0,T)`.

The `L¹` convergence is `simon_L1_abstract` (Kolmogorov–Riesz on `ℝ × E` for the functions
`ρ(t) · Ext (u k (t, ·))`, `Ext` the extension operator of `Ω`). The upgrade from `L¹` to `L^p`
interpolates with the bound in `L¹(0,T; L^q(Ω))`, `q > p`, given by a Sobolev embedding
(hypothesis `hE`, supplied by `eLpNorm_le_sobolev_convex` or `eLpNorm_le_sobolev_convex_of_ge`).

* `simon_Lp_compact_convex`: the theorem, with the embedding as a hypothesis.
* `simon_Lp_compact_convex_subcritical`, `simon_Lp_compact_convex_supercritical`: the instances
  with the Sobolev embedding of `ConvexEmbeddings`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.TimeSpaces

open AnalysisBase.Sobolev.OpenWeak AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **Fubini on the cylinder.** -/
theorem lintegral_cylinder (G : ℝ × E → ℝ≥0∞) (hG : Measurable G) (T : ℝ) (Ω : Set E) :
    ∫⁻ z in Ioo 0 T ×ˢ Ω, G z ∂((volume : Measure ℝ).prod μ) =
      ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, G (t, x) ∂μ := by
  rw [← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]

/-- The slice norm `t ↦ ‖F(t, ·)‖_{L^q(ν)}` of a measurable function is measurable. -/
theorem measurable_eLpNorm_slice {ν : Measure E} [SFinite ν] {F : ℝ × E → ℝ} (hF : Measurable F)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    Measurable fun t : ℝ => eLpNorm (fun x => F (t, x)) q ν := by
  have hfun : (fun t : ℝ => eLpNorm (fun x => F (t, x)) q ν) =
      fun t => (∫⁻ x, ‖F (t, x)‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) := funext fun t =>
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
  rw [hfun]
  refine Measurable.pow_const ?_ _
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × E => ‖F p‖ₑ ^ q.toReal)
    (hF.enorm.pow_const _)

/-- The time measure `ρ(t) dt` on `(0,T)`. -/
def timeMeasure (T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 T)).withDensity fun t => ENNReal.ofReal (timeWeight T t)

theorem measurable_ofReal_timeWeight (T : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (timeWeight T t) :=
  ENNReal.measurable_ofReal.comp (measurable_timeWeight T)

theorem lintegral_timeMeasure {T : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂(timeMeasure T) = ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) * g t := by
  rw [timeMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_timeWeight T) hg]
  rfl

theorem ae_of_ae_timeMeasure {T : ℝ} {P : ℝ → Prop} (h : ∀ᵐ t ∂(timeMeasure T), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), P t := by
  rw [timeMeasure, ae_withDensity_iff (measurable_ofReal_timeWeight T)] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htm
  exact ht (ENNReal.ofReal_pos.2 (timeWeight_pos_iff.2 htm)).ne'

/-- **Simon's compactness over a bounded convex `C²` domain.**

Let `Ω ⊆ E` be a bounded convex domain with a `C²` collar, `0 < T`, `1 ≤ r < ∞`, `1 ≤ p < ∞`, and
suppose that for `1 < p` there is `q > p` (finite) with the Sobolev bound
`‖w‖_{L^q(Ω)} ≤ C_S (‖w‖_{L^r(Ω)} + ‖g‖_{L^r(Ω)})` on `W^{1,r}(Ω)` (`hE`). Let `u k` be `C¹`
functions on `ℝ × E` (`z = (t, x)`) with

* `∫₀ᵀ ‖u k (t)‖_{L^r(Ω)} dt ≤ C` and `∫₀ᵀ ‖∇ₓ u k (t)‖_{L^r(Ω)} dt ≤ C` (the `L¹(0,T; W^{1,r}(Ω))`
  bound), and
* `‖∂ₜ u k‖_{L¹((0,T) × Ω)} ≤ C`.

Then a subsequence `u (φ k)` converges to a measurable `F` in `L¹(0,T; L^p(Ω))` with the weight
`ρ(t) = timeWeight T t = min(t, T - t)` (hence in `L¹(s,t; L^p(Ω))` for `0 < s < t < T`), and a
further subsequence converges in `L^p(Ω)` for almost every `t ∈ (0,T)`. -/
theorem simon_Lp_compact_convex (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hE : 1 < p → ∃ q : ℝ≥0∞, p < q ∧ q ≠ ⊤ ∧ ∃ CS : ℝ≥0∞, CS ≠ ⊤ ∧
      ∀ {w : E → ℝ} {g : E → E →L[ℝ] ℝ}, MemW1pOn μ Ω r w g →
        eLpNorm w q (μ.restrict Ω) ≤ CS * (eLpNorm w r (μ.restrict Ω) +
          eLpNorm g r (μ.restrict Ω)))
    {u : ℕ → ℝ × E → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r (μ.restrict Ω) ≤
      ENNReal.ofReal C)
    (hxg : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r
      (μ.restrict Ω) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (u k) z ((1 : ℝ), (0 : E))) 1
      (((volume : Measure ℝ).prod μ).restrict (Ioo 0 T ×ˢ Ω)) ≤ ENNReal.ofReal C) :
    ∃ (F : ℝ × E → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      Tendsto (fun k => ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Tendsto (fun j => eLpNorm (fun x => u (φ (ψ j)) (t, x) - F (t, x)) p (μ.restrict Ω))
          atTop (𝓝 0) := by
  classical
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨X⟩ := nonempty_extData (μ := μ) h hconv hb
  have hΩo : IsOpen Ω := h.isOpen_domain
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  set ν : Measure E := μ.restrict Ω with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set lam : Measure (ℝ × E) := (volume : Measure ℝ).prod μ with hlam
  set Q : Set (ℝ × E) := Ioo (0 : ℝ) T ×ˢ Ω with hQdef
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod hΩm
  have huc : ∀ k, Continuous (u k) := fun k => (hu k).continuous
  have hslice : ∀ k (t : ℝ), ContDiff ℝ 1 fun y : E => u k (t, y) := fun k t =>
    (hu k).comp (contDiff_const.prodMk contDiff_id)
  have hslc : ∀ k (t : ℝ), Continuous fun y : E => u k (t, y) := fun k t =>
    (huc k).comp (continuous_const.prodMk continuous_id)
  set c : ℝ≥0∞ := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) with hc
  have hcne : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (exponent_nonneg hr) (measure_ne_top _ _)
  -- the hypotheses of the `L¹` theorem
  have hA : ∀ k, ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ ≤ ENNReal.ofReal C * c := by
    intro k
    calc ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ
        = ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) 1 ν := by
          refine lintegral_congr fun t => ?_
          rw [eLpNorm_one_eq_lintegral_enorm (hslc k t).aestronglyMeasurable]
      _ ≤ ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r ν * c :=
          lintegral_mono fun t => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr
            (hslc k t).aestronglyMeasurable
      _ = (∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r ν) * c :=
          lintegral_mul_const' _ _ hcne
      _ ≤ ENNReal.ofReal C * c := mul_le_mul' (hx0 k) le_rfl
  have hA' : ∀ k, ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖fderiv ℝ (fun y => u k (t, y)) x‖ₑ ∂μ ≤
      ENNReal.ofReal C * c := by
    intro k
    calc ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖fderiv ℝ (fun y => u k (t, y)) x‖ₑ ∂μ
        = ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) 1 ν := by
          refine lintegral_congr fun t => ?_
          rw [eLpNorm_one_eq_lintegral_enorm
            ((hslice k t).continuous_fderiv (by simp)).aestronglyMeasurable]
      _ ≤ ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r ν * c :=
          lintegral_mono fun t => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr
            ((hslice k t).continuous_fderiv (by simp)).aestronglyMeasurable
      _ = (∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r ν) * c :=
          lintegral_mul_const' _ _ hcne
      _ ≤ ENNReal.ofReal C * c := mul_le_mul' (hxg k) le_rfl
  have hB : ∀ k, ∫⁻ z in Ioo 0 T ×ˢ Ω, ‖fderiv ℝ (u k) z ((1 : ℝ), (0 : E))‖ₑ ∂lam ≤
      ENNReal.ofReal C := by
    intro k
    have hm : Continuous fun z : ℝ × E => fderiv ℝ (u k) z ((1 : ℝ), (0 : E)) :=
      ((hu k).continuous_fderiv (by simp)).clm_apply continuous_const
    have := ht k
    rwa [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable] at this
  have hCc : ENNReal.ofReal C * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcne
  obtain ⟨F, φ₀, hFm, hφ₀, hconv0⟩ := simon_L1_abstract X hΩm hT hu hCc hCc
    ENNReal.ofReal_ne_top hA hA' hB
  -- the `ρ`-weighted cylinder measure and the almost everywhere convergent subsequence
  set μρ : Measure (ℝ × E) := (lam.restrict Q).withDensity
    (fun z => ENNReal.ofReal (timeWeight T z.1)) with hμρ
  have hρz : Measurable fun z : ℝ × E => ENNReal.ofReal (timeWeight T z.1) :=
    (measurable_ofReal_timeWeight T).comp measurable_fst
  have hmeasd : ∀ k, Measurable fun z : ℝ × E => u (φ₀ k) z - F z := fun k =>
    (huc _).measurable.sub hFm
  have hL1ρ : ∀ k, eLpNorm (fun z => u (φ₀ k) z - F z) 1 μρ =
      ∫⁻ z in Q, ENNReal.ofReal (timeWeight T z.1) * ‖u (φ₀ k) z - F z‖ₑ ∂lam := by
    intro k
    rw [eLpNorm_one_eq_lintegral_enorm (hmeasd k).aestronglyMeasurable, hμρ,
      lintegral_withDensity_eq_lintegral_mul _ hρz (hmeasd k).enorm]
    rfl
  have hconvρ : Tendsto (fun k => eLpNorm (fun z => u (φ₀ k) z - F z) 1 μρ) atTop (𝓝 0) :=
    hconv0.congr fun k => (hL1ρ k).symm
  have hmeasQ : TendstoInMeasure μρ (fun k z => u (φ₀ k) z) atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconvρ
  obtain ⟨ns, hns, hae⟩ := hmeasQ.exists_seq_tendsto_ae
  set φ : ℕ → ℕ := φ₀ ∘ ns with hφdef
  have hφ : StrictMono φ := hφ₀.comp hns
  have hconvφ : Tendsto (fun k => ∫⁻ z in Q, ENNReal.ofReal (timeWeight T z.1) *
      ‖u (φ k) z - F z‖ₑ ∂lam) atTop (𝓝 0) := hconv0.comp hns.tendsto_atTop
  have haeQ : ∀ᵐ z ∂(lam.restrict Q), Tendsto (fun j => u (φ j) z) atTop (𝓝 (F z)) := by
    rw [hμρ, ae_withDensity_iff hρz] at hae
    filter_upwards [hae, ae_restrict_mem hQ] with z hz hzQ
    exact hz (ENNReal.ofReal_pos.2 (timeWeight_pos_iff.2 hzQ.1)).ne'
  have hslice_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂ν,
      Tendsto (fun j => u (φ j) (t, x)) atTop (𝓝 (F (t, x))) := by
    have : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod ν),
        Tendsto (fun j => u (φ j) z) atTop (𝓝 (F z)) := by
      rw [hν, Measure.prod_restrict]
      exact haeQ
    exact Measure.ae_ae_of_ae_prod this
  have hmeasdφ : ∀ k, Measurable fun z : ℝ × E => u (φ k) z - F z := fun k =>
    (huc _).measurable.sub hFm
  have hsliceF : ∀ t : ℝ, Measurable fun x => F (t, x) := fun t =>
    hFm.comp measurable_prodMk_left
  -- the weighted `L¹(0,T; L¹(Ω))` convergence
  have hW1 : Tendsto (fun k => ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
      eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) 1 ν) atTop (𝓝 0) := by
    refine hconvφ.congr fun k => ?_
    rw [hQdef, lintegral_cylinder (fun z => ENNReal.ofReal (timeWeight T z.1) *
      ‖u (φ k) z - F z‖ₑ) (hρz.mul (hmeasdφ k).enorm) T Ω]
    refine lintegral_congr fun t => ?_
    simp only
    have h1 : eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) 1 ν =
        ∫⁻ x, ‖u (φ k) (t, x) - F (t, x)‖ₑ ∂ν :=
      eLpNorm_one_eq_lintegral_enorm
        ((hmeasdφ k).comp measurable_prodMk_left).aestronglyMeasurable
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmain : Tendsto (fun k => ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
      eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p ν) atTop (𝓝 0) := by
    by_cases hpone : p = 1
    · subst hpone
      exact hW1
    have hp1' : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hpone)
    obtain ⟨q, hpq, hqtop, CS, hCSne, hS⟩ := hE hp1'
    obtain ⟨θ, hθ0, hθ1, hθrel⟩ := exists_theta hp1' hpq hqtop
    have hq1 : 1 ≤ q := hp1.trans hpq.le
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    set B₂ : ℝ≥0∞ := CS * (ENNReal.ofReal C + ENNReal.ofReal C) with hB₂
    have hB₂ne : B₂ ≠ ⊤ := ENNReal.mul_ne_top hCSne
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    have hslice_bound : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) q ν ≤ B₂ := by
      intro k
      calc ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) q ν
          ≤ ∫⁻ t in Ioo 0 T, CS * (eLpNorm (fun x => u k (t, x)) r ν +
              eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r ν) := by
            refine lintegral_mono fun t => hS ?_
            exact memW1pOn_of_contDiff hΩo hb (hslice k t) r
        _ = CS * ((∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r ν) +
              ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r ν) := by
            rw [lintegral_const_mul' _ _ hCSne, lintegral_add_left
              (measurable_eLpNorm_slice (huc k).measurable hr0 hr_top)]
        _ ≤ B₂ := mul_le_mul' le_rfl (add_le_add (hx0 k) (hxg k))
    -- Fatou: the limit has the same bound
    have hF_L : ∫⁻ t in Ioo 0 T, eLpNorm (fun x => F (t, x)) q ν ≤ B₂ := by
      calc ∫⁻ t in Ioo 0 T, eLpNorm (fun x => F (t, x)) q ν
          ≤ ∫⁻ t in Ioo 0 T, Filter.liminf
              (fun j => eLpNorm (fun x => u (φ j) (t, x)) q ν) atTop := by
            refine lintegral_mono_ae ?_
            filter_upwards [hslice_ae] with t ht
            exact Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun j x => u (φ j) (t, x))
              (fun j => (hslc _ t).aestronglyMeasurable) (fun x => F (t, x))
              (hsliceF t).aestronglyMeasurable ht
        _ ≤ Filter.liminf (fun j => ∫⁻ t in Ioo 0 T,
              eLpNorm (fun x => u (φ j) (t, x)) q ν) atTop :=
            lintegral_liminf_le fun j =>
              measurable_eLpNorm_slice (huc _).measurable hq0 hqtop
        _ ≤ B₂ := liminf_le_of_frequently_le' (Frequently.of_forall fun j => hslice_bound (φ j))
    have hdiff_bound : ∀ k, ∫⁻ t in Ioo 0 T,
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν ≤ B₂ + B₂ := by
      intro k
      calc ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν
          ≤ ∫⁻ t in Ioo 0 T, (eLpNorm (fun x => u (φ k) (t, x)) q ν +
              eLpNorm (fun x => F (t, x)) q ν) :=
            lintegral_mono fun t => eLpNorm_sub_le
              (f := fun x => u (φ k) (t, x)) (g := fun x => F (t, x)) hq1
        _ = (∫⁻ t in Ioo 0 T, eLpNorm (fun x => u (φ k) (t, x)) q ν) +
              ∫⁻ t in Ioo 0 T, eLpNorm (fun x => F (t, x)) q ν :=
            lintegral_add_left (measurable_eLpNorm_slice (huc _).measurable hq0 hqtop) _
        _ ≤ B₂ + B₂ := add_le_add (hslice_bound _) hF_L
    -- interpolation
    have hmP : ∀ (s : ℝ≥0∞), s ≠ 0 → s ≠ ⊤ → ∀ k, Measurable fun t : ℝ =>
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) s ν := fun s hs0 hst k =>
      measurable_eLpNorm_slice (F := fun z => u (φ k) z - F z) (hmeasdφ k) hs0 hst
    have hbound : ∀ k, ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p ν ≤
        (∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
          eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) 1 ν) ^ (1 - θ) *
        (ENNReal.ofReal T * (B₂ + B₂)) ^ θ := by
      intro k
      have h1 := lintegral_le_rpow_mul_rpow (μ := timeMeasure T)
        (P := fun t => eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p ν)
        (A := fun t => eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) 1 ν)
        (Q := fun t => eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν)
        (hmP 1 one_ne_zero ENNReal.one_ne_top k).aemeasurable
        (hmP q hq0 hqtop k).aemeasurable hθ0 hθ1 fun t =>
          AnalysisBase.Lp.eLpNorm_lyapunov one_ne_zero hq0 hθ0.le hθ1.le hθrel
            (((hmeasdφ k).comp measurable_prodMk_left).aestronglyMeasurable)
      rw [lintegral_timeMeasure (hmP p hp0 hp_top k), lintegral_timeMeasure (hmP 1 one_ne_zero
        ENNReal.one_ne_top k), lintegral_timeMeasure (hmP q hq0 hqtop k)] at h1
      refine h1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ hθ0.le))
      calc ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
            eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν
          ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal T *
            eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν :=
            lintegral_mono fun t => mul_le_mul'
              (ENNReal.ofReal_le_ofReal (timeWeight_le T t hT)) le_rfl
        _ = ENNReal.ofReal T * ∫⁻ t in Ioo 0 T,
            eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) q ν :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal T * (B₂ + B₂) := mul_le_mul' le_rfl (hdiff_bound k)
    have hrpow : Tendsto (fun k => (∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) 1 ν) ^ (1 - θ)) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto (0 : ℝ≥0∞)).comp hW1
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ1)] using this
    have hBB : (ENNReal.ofReal T * (B₂ + B₂)) ^ θ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hθ0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hB₂ne, hB₂ne⟩))
    have hmaj := ENNReal.Tendsto.mul_const hrpow (Or.inr hBB)
    rw [zero_mul] at hmaj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ => bot_le) hbound
  refine ⟨F, φ, hFm, hφ, hmain, ?_⟩
  obtain ⟨ψ, hψ, hψae⟩ := exists_subseq_ae_tendsto_zero (μ := timeMeasure T)
    (g := fun k t => eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p ν)
    (fun k => measurable_eLpNorm_slice (F := fun z => u (φ k) z - F z) (hmeasdφ k) hp0 hp_top)
    (by
      refine hmain.congr fun k => ?_
      rw [lintegral_timeMeasure (measurable_eLpNorm_slice (F := fun z => u (φ k) z - F z)
        (hmeasdφ k) hp0 hp_top)])
  exact ⟨ψ, hψ, ae_of_ae_timeMeasure hψae⟩

/-- **From the weighted convergence to convergence on compact subintervals.** If
`∫₀ᵀ ρ(t) g k (t) dt → 0`, then `∫ₛᵗ g k → 0` for `0 < s ≤ t < T`, since `ρ ≥ min (s, T - t) > 0`
on `[s,t]`. -/
theorem tendsto_lintegral_Icc_of_weighted {T s t : ℝ} (hs : 0 < s) (ht : t < T)
    {g : ℕ → ℝ → ℝ≥0∞}
    (h : Tendsto (fun k => ∫⁻ τ in Ioo 0 T, ENNReal.ofReal (timeWeight T τ) * g k τ) atTop
      (𝓝 0)) :
    Tendsto (fun k => ∫⁻ τ in Icc s t, g k τ) atTop (𝓝 0) := by
  set c0 : ℝ := min s (T - t) with hc0
  have hc0pos : 0 < c0 := lt_min hs (sub_pos.2 ht)
  have hne : ENNReal.ofReal c0 ≠ 0 := (ENNReal.ofReal_pos.2 hc0pos).ne'
  have hsub : Icc s t ⊆ Ioo 0 T := fun τ hτ => ⟨hs.trans_le hτ.1, hτ.2.trans_lt ht⟩
  have hbd : ∀ k, ∫⁻ τ in Icc s t, g k τ ≤ (ENNReal.ofReal c0)⁻¹ *
      ∫⁻ τ in Ioo 0 T, ENNReal.ofReal (timeWeight T τ) * g k τ := by
    intro k
    calc ∫⁻ τ in Icc s t, g k τ
        ≤ ∫⁻ τ in Icc s t, (ENNReal.ofReal c0)⁻¹ *
            (ENNReal.ofReal (timeWeight T τ) * g k τ) := by
          refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
          have h1 : ENNReal.ofReal c0 ≤ ENNReal.ofReal (timeWeight T τ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpos : τ ∈ Ioo 0 T := hsub hτ
            have : 0 < min τ (T - τ) := lt_min hpos.1 (sub_pos.2 hpos.2)
            refine le_trans ?_ (le_max_right _ _)
            exact min_le_min hτ.1 (by linarith [hτ.2])
          calc g k τ = (ENNReal.ofReal c0)⁻¹ * (ENNReal.ofReal c0 * g k τ) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
      _ = (ENNReal.ofReal c0)⁻¹ * ∫⁻ τ in Icc s t, ENNReal.ofReal (timeWeight T τ) * g k τ :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hne)
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsub)
  have hlim := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal c0)⁻¹) h
    (Or.inr (ENNReal.inv_ne_top.2 hne))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbd

/-- **Simon's compactness over a bounded convex `C²` domain, subcritical case.** The case
`1 ≤ r < n = dim E`, `r'⁻¹ = r⁻¹ - n⁻¹` and `p < r'` of `simon_Lp_compact_convex`, the Sobolev
embedding `W^{1,r}(Ω) ⊆ L^{r'}(Ω)` being `eLpNorm_le_sobolev_convex`. -/
theorem simon_Lp_compact_convex_subcritical (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T) {r r' : ℝ≥0} (hr : 1 ≤ r)
    (hr' : (r' : ℝ)⁻¹ = r⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_top : p ≠ ⊤) (hpr : p < r')
    {u : ℕ → ℝ × E → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r (μ.restrict Ω) ≤
      ENNReal.ofReal C)
    (hxg : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r
      (μ.restrict Ω) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (u k) z ((1 : ℝ), (0 : E))) 1
      (((volume : Measure ℝ).prod μ).restrict (Ioo 0 T ×ˢ Ω)) ≤ ENNReal.ofReal C) :
    ∃ (F : ℝ × E → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      Tendsto (fun k => ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Tendsto (fun j => eLpNorm (fun x => u (φ (ψ j)) (t, x) - F (t, x)) p (μ.restrict Ω))
          atTop (𝓝 0) := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr
  refine simon_Lp_compact_convex h hconv hb hT hr1 ENNReal.coe_ne_top hp1 hp_top ?_ hu hx0 hxg ht
  intro hp1'
  have hq1 : (1 : ℝ≥0∞) ≤ r' := hp1.trans hpr.le
  obtain ⟨CS, hCS, hS⟩ := eLpNorm_le_sobolev_convex (μ := μ) h hconv hb hr hr'
    (q := (r' : ℝ≥0∞)) hq1 le_rfl
  exact ⟨r', hpr, ENNReal.coe_ne_top, CS, hCS.ne, hS⟩

/-- **Simon's compactness over a bounded convex `C²` domain, supercritical case.** The case
`dim E ≤ r < ∞`, `dim E ≥ 2`, of `simon_Lp_compact_convex`, with every finite `p`. -/
theorem simon_Lp_compact_convex_supercritical (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hn : 2 ≤ Module.finrank ℝ E) {T : ℝ} (hT : 0 < T)
    {r : ℝ≥0∞} (hr : (Module.finrank ℝ E : ℝ≥0∞) ≤ r) (hr_top : r ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : ℕ → ℝ × E → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => u k (t, x)) r (μ.restrict Ω) ≤
      ENNReal.ofReal C)
    (hxg : ∀ k, ∫⁻ t in Ioo 0 T, eLpNorm (fun x => fderiv ℝ (fun y => u k (t, y)) x) r
      (μ.restrict Ω) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (u k) z ((1 : ℝ), (0 : E))) 1
      (((volume : Measure ℝ).prod μ).restrict (Ioo 0 T ×ˢ Ω)) ≤ ENNReal.ofReal C) :
    ∃ (F : ℝ × E → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      Tendsto (fun k => ∫⁻ t in Ioo 0 T, ENNReal.ofReal (timeWeight T t) *
        eLpNorm (fun x => u (φ k) (t, x) - F (t, x)) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Tendsto (fun j => eLpNorm (fun x => u (φ (ψ j)) (t, x) - F (t, x)) p (μ.restrict Ω))
          atTop (𝓝 0) := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := by
    refine le_trans ?_ hr
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E by omega)
  refine simon_Lp_compact_convex h hconv hb hT hr1 hr_top hp1 hp_top ?_ hu hx0 hxg ht
  intro hp1'
  set q : ℝ≥0 := p.toNNReal + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact le_add_self
  obtain ⟨CS, hCS, hS⟩ := eLpNorm_le_sobolev_convex_of_ge (μ := μ) h hconv hb hn hr hq1
  refine ⟨q, ?_, ENNReal.coe_ne_top, CS, hCS.ne, hS⟩
  calc p = (p.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hp_top).symm
    _ < (q : ℝ≥0∞) := by rw [hq]; exact_mod_cast lt_add_one _

end Main

end

end AnalysisBase.TimeSpaces
