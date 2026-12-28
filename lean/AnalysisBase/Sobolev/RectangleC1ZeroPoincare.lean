/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleZero
import AnalysisBase.BoundedVariation.RectangleDerivative

/-! # `C¹` slice calculus and Poincaré inequalities on the rectangle

Supporting material for `AnalysisBase.Sobolev.RectangleZeroSlices`: transfer of almost-everywhere
statements and integrals between `rectMeasure a b c d` and the product of restricted interval
measures, frontier points of a closed rectangle, the slice Fundamental Theorem of Calculus and
the `L^q` Poincaré inequalities (`1 ≤ q ≤ ∞`) for `C¹` functions vanishing on the frontier of
`[a, b] × [c, d]`, and the extraction of a fast-converging `C¹` zero-boundary approximating
sequence for an element of `RectW1p0`. The declarations live in the namespace
`AnalysisBase.Sobolev.RectangleZeroSlices`. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev

noncomputable section

namespace RectangleZeroSlices

/-! ### Measure transfer, `C¹` slice FTC, and `L^q` Poincaré inequalities -/

/-- The rectangle measure `rectMeasure a b c d` is the product of the Lebesgue measures restricted
to `(a, b)` and `(c, d)`. -/
theorem volume_restrict_open_rect (a b c d : ℝ) :
    rectMeasure a b c d = (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [rectMeasure, Measure.volume_eq_prod, Measure.prod_restrict]

/-- A property holds almost everywhere for `rectMeasure a b c d` iff it holds almost everywhere
for the product of the restricted interval measures. -/
theorem ae_rectMeasure_iff {a b c d : ℝ} {P : ℝ × ℝ → Prop} :
    (∀ᵐ z ∂rectMeasure a b c d, P z) ↔
      ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)), P z := by
  rw [volume_restrict_open_rect]

/-- The lower integral against `rectMeasure a b c d` equals the lower integral against the product
of the restricted interval measures. -/
theorem lintegral_rectMeasure {a b c d : ℝ} (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ z, f z ∂rectMeasure a b c d) =
      ∫⁻ z, f z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [volume_restrict_open_rect]

/-- The Bochner integral against `rectMeasure a b c d` equals the integral against the product of
the restricted interval measures. -/
theorem integral_rectMeasure {a b c d : ℝ} (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂rectMeasure a b c d) =
      ∫ z, f z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [volume_restrict_open_rect]

/-- A property holding almost everywhere for a product of s-finite measures `μ.prod ν` holds, for
`ν`-almost every `x`, for `μ`-almost every `t` at the swapped slice `(t, x)`. -/
theorem ae_ae_swap_of_ae_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂μ.prod ν, P z) :
    ∀ᵐ x ∂ν, ∀ᵐ t ∂μ, P (t, x) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

/-- Converse of the slice swap: for a measurable property, iterated almost-everywhere validity of
`P (t, x)` (`ν`-a.e. `x`, then `μ`-a.e. `t`) gives almost-everywhere validity for `μ.prod ν`. -/
theorem ae_prod_of_ae_ae_swap {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {P : ℝ × ℝ → Prop} (hmeas : MeasurableSet {z : ℝ × ℝ | P z})
    (h : ∀ᵐ x ∂ν, ∀ᵐ t ∂μ, P (t, x)) :
    ∀ᵐ z ∂μ.prod ν, P z := by
  have hmeas_swap : MeasurableSet {z : ℝ × ℝ | P z.swap} := hmeas.preimage measurable_swap
  have hswap : ∀ᵐ z ∂ν.prod μ, P z.swap := (Measure.ae_prod_iff_ae_ae hmeas_swap).mpr h
  exact (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hswap

/-- For `c < d`, every point `(t, c)` with `t ∈ [a, b]` lies on the frontier of the closed
rectangle `[a, b] × [c, d]`. -/
theorem mem_frontier_rect_bottom {a b c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc a b) :
    (t, c) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [AnalysisBase.Domains.rect_frontier_eq]
  exact ⟨⟨ht, ⟨le_rfl, hcd.le⟩⟩, fun h => lt_irrefl c h.2.1⟩

/-- For `c < d`, every point `(t, d)` with `t ∈ [a, b]` lies on the frontier of the closed
rectangle `[a, b] × [c, d]`. -/
theorem mem_frontier_rect_top {a b c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc a b) :
    (t, d) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [AnalysisBase.Domains.rect_frontier_eq]
  exact ⟨⟨ht, ⟨hcd.le, le_rfl⟩⟩, fun h => lt_irrefl d h.2.2⟩

/-- For `a < b`, every point `(a, x)` with `x ∈ [c, d]` lies on the frontier of the closed
rectangle `[a, b] × [c, d]`. -/
theorem mem_frontier_rect_left {a b c d x : ℝ} (hab : a < b) (hx : x ∈ Icc c d) :
    (a, x) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [AnalysisBase.Domains.rect_frontier_eq]
  exact ⟨⟨⟨le_rfl, hab.le⟩, hx⟩, fun h => lt_irrefl a h.1.1⟩

/-- For `a < b`, every point `(b, x)` with `x ∈ [c, d]` lies on the frontier of the closed
rectangle `[a, b] × [c, d]`. -/
theorem mem_frontier_rect_right {a b c d x : ℝ} (hab : a < b) (hx : x ∈ Icc c d) :
    (b, x) ∈ frontier (Icc a b ×ˢ Icc c d) := by
  rw [AnalysisBase.Domains.rect_frontier_eq]
  exact ⟨⟨⟨hab.le, le_rfl⟩, hx⟩, fun h => lt_irrefl b h.1.2⟩

/-- Pointwise slice FTC in the second variable `x` for `w ∈ C¹([a, b] × [c, d])` vanishing on
`frontier ([a, b] × [c, d])`. -/
theorem c1_zero_slice_ftc_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d))
    (hw_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0)
    {t x : ℝ} (ht : t ∈ Ioo a b) (hx : x ∈ Ioo c d) :
    w (t, x) = ∫ y in c..x, fderivWithin ℝ w (Icc a b ×ˢ Icc c d) (t, y) (0, 1) ∧
      w (t, x) = -∫ y in x..d, fderivWithin ℝ w (Icc a b ×ˢ Icc c d) (t, y) (0, 1) := by
  let R := Icc a b ×ˢ Icc c d
  have hwx_cont : ContinuousOn (fun z => fderivWithin ℝ w R z (0, 1)) R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).2
  have hslice_cont : ContinuousOn (fun y => w (t, y)) (Icc c d) :=
    hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨Ioo_subset_Icc_self ht, hy⟩
  have hderiv_cont : ContinuousOn (fun y => fderivWithin ℝ w R (t, y) (0, 1)) (Icc c d) :=
    hwx_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨Ioo_subset_Icc_self ht, hy⟩
  have hhasDeriv : ∀ y ∈ Ioo c d,
      HasDerivAt (fun s => w (t, s)) (fderivWithin ℝ w R (t, y) (0, 1)) y := by
    intro y hy
    have hmem : (t, y) ∈ Ioo a b ×ˢ Ioo c d := ⟨ht, hy⟩
    have hRnhds : R ∈ 𝓝 (t, y) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hdiffAt : DifferentiableAt ℝ w (t, y) :=
      (hw.differentiableOn (by norm_num) (t, y)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hmem)).differentiableAt hRnhds
    have hfeq : fderivWithin ℝ w R (t, y) = fderiv ℝ w (t, y) :=
      fderivWithin_of_mem_nhds hRnhds
    rw [hfeq]
    have hline : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact hdiffAt.hasFDerivAt.comp_hasDerivAt y hline
  have hbc : w (t, c) = 0 := hw_bdry (t, c) (mem_frontier_rect_bottom hcd (Ioo_subset_Icc_self ht))
  have hbd : w (t, d) = 0 := hw_bdry (t, d) (mem_frontier_rect_top hcd (Ioo_subset_Icc_self ht))
  have h1 : (∫ y in c..x, fderivWithin ℝ w R (t, y) (0, 1)) = w (t, x) - w (t, c) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hslice_cont.mono (Icc_subset_Icc_right hx.2.le))
      (fun y hy => hhasDeriv y ⟨hy.1, hy.2.trans hx.2⟩) ?_
    exact (hderiv_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have h2 : (∫ y in x..d, fderivWithin ℝ w R (t, y) (0, 1)) = w (t, d) - w (t, x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le
      (hslice_cont.mono (Icc_subset_Icc_left hx.1.le))
      (fun y hy => hhasDeriv y ⟨hx.1.trans hy.1, hy.2⟩) ?_
    exact (hderiv_cont.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le
  rw [hbc, sub_zero] at h1
  rw [hbd, zero_sub] at h2
  exact ⟨h1.symm, by linarith⟩

/-- Pointwise slice FTC in the first variable `t` for `w ∈ C¹([a, b] × [c, d])` vanishing on
`frontier ([a, b] × [c, d])`. -/
theorem c1_zero_slice_ftc_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d))
    (hw_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0)
    {t x : ℝ} (ht : t ∈ Ioo a b) (hx : x ∈ Ioo c d) :
    w (t, x) = ∫ s in a..t, fderivWithin ℝ w (Icc a b ×ˢ Icc c d) (s, x) (1, 0) ∧
      w (t, x) = -∫ s in t..b, fderivWithin ℝ w (Icc a b ×ˢ Icc c d) (s, x) (1, 0) := by
  let R := Icc a b ×ˢ Icc c d
  have hwt_cont : ContinuousOn (fun z => fderivWithin ℝ w R z (1, 0)) R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).1
  have hslice_cont : ContinuousOn (fun s => w (s, x)) (Icc a b) :=
    hw.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, Ioo_subset_Icc_self hx⟩
  have hderiv_cont : ContinuousOn (fun s => fderivWithin ℝ w R (s, x) (1, 0)) (Icc a b) :=
    hwt_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, Ioo_subset_Icc_self hx⟩
  have hhasDeriv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun r => w (r, x)) (fderivWithin ℝ w R (s, x) (1, 0)) s := by
    intro s hs
    have hmem : (s, x) ∈ Ioo a b ×ˢ Ioo c d := ⟨hs, hx⟩
    have hRnhds : R ∈ 𝓝 (s, x) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hdiffAt : DifferentiableAt ℝ w (s, x) :=
      (hw.differentiableOn (by norm_num) (s, x)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hmem)).differentiableAt hRnhds
    have hfeq : fderivWithin ℝ w R (s, x) = fderiv ℝ w (s, x) :=
      fderivWithin_of_mem_nhds hRnhds
    rw [hfeq]
    have hline : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact hdiffAt.hasFDerivAt.comp_hasDerivAt s hline
  have hba : w (a, x) = 0 := hw_bdry (a, x) (mem_frontier_rect_left hab (Ioo_subset_Icc_self hx))
  have hbb : w (b, x) = 0 := hw_bdry (b, x) (mem_frontier_rect_right hab (Ioo_subset_Icc_self hx))
  have h1 : (∫ s in a..t, fderivWithin ℝ w R (s, x) (1, 0)) = w (t, x) - w (a, x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hslice_cont.mono (Icc_subset_Icc_right ht.2.le))
      (fun s hs => hhasDeriv s ⟨hs.1, hs.2.trans ht.2⟩) ?_
    exact (hderiv_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have h2 : (∫ s in t..b, fderivWithin ℝ w R (s, x) (1, 0)) = w (b, x) - w (t, x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
      (hslice_cont.mono (Icc_subset_Icc_left ht.1.le))
      (fun s hs => hhasDeriv s ⟨ht.1.trans hs.1, hs.2⟩) ?_
    exact (hderiv_cont.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le
  rw [hba, sub_zero] at h1
  rw [hbb, zero_sub] at h2
  exact ⟨h1.symm, by linarith⟩

/-- `L^q` Poincaré inequality in the second variable for `C¹` zero-boundary functions on
`[a, b] × [c, d]`, for every `1 ≤ q ≤ ∞`. -/
theorem c1_zero_eLpNorm_le_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d))
    (hw_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0) :
    eLpNorm w q (rectMeasure a b c d) ≤
      ENNReal.ofReal (d - c) *
        eLpNorm (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1)) q
          (rectMeasure a b c d) := by
  let R := Icc a b ×ˢ Icc c d
  let wx : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ w R z (0, 1)
  have hwx_cont : ContinuousOn wx R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).2
  have hpt : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, ‖w (t, x)‖ₑ ≤ ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ := by
    intro t ht x hx
    rw [(c1_zero_slice_ftc_snd hab hcd hw hw_bdry ht hx).1]
    rw [intervalIntegral.integral_of_le hx.1.le]
    calc ‖∫ y in Ioc c x, wx (t, y)‖ₑ
        ≤ ∫⁻ y in Ioc c x, ‖wx (t, y)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
          exact lintegral_mono_set (Ioc_subset_Ioc_right hx.2.le)
  have hΩ_open : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  have hasm_w : AEStronglyMeasurable w (rectMeasure a b c d) :=
    (hw.continuousOn.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      hΩ_open.measurableSet
  have hasm_wx : AEStronglyMeasurable wx (rectMeasure a b c d) :=
    (hwx_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      hΩ_open.measurableSet
  by_cases hq_top : q = ⊤
  · subst hq_top
    rw [eLpNorm_exponent_top hasm_w, eLpNorm_exponent_top hasm_wx]
    set M := eLpNormEssSup wx (rectMeasure a b c d)
    have hwx_le_M : ∀ z ∈ Ioo a b ×ˢ Ioo c d, ‖wx z‖ₑ ≤ M := by
      intro z hz
      have hwx_cont_open : ContinuousOn (fun u => ‖wx u‖ₑ) (Ioo a b ×ˢ Ioo c d) :=
        continuous_enorm.comp_continuousOn
          (hwx_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      by_contra hlt
      push Not at hlt
      have hU_open : IsOpen {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ} :=
        hwx_cont_open.isOpen_inter_preimage hΩ_open isOpen_Ioi
      have hU_ne : ({u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ}).Nonempty := ⟨z, hz, hlt⟩
      have hU_pos : 0 < rectMeasure a b c d {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ} := by
        rw [rectMeasure, Measure.restrict_apply hU_open.measurableSet]
        have hinter : {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ} ∩ (Ioo a b ×ˢ Ioo c d) =
            {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ} :=
          inter_eq_left.mpr fun u hu => hu.1
        rw [hinter]
        exact hU_open.measure_pos volume hU_ne
      have hle_ae : ∀ᵐ u ∂rectMeasure a b c d, ‖wx u‖ₑ ≤ M := ae_le_eLpNormEssSup
      have hzero : rectMeasure a b c d {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wx u‖ₑ} = 0 := by
        refine measure_mono_null (fun u hu => ?_) (ae_iff.mp hle_ae)
        exact not_le.mpr hu.2
      exact hU_pos.ne' hzero
    rw [eLpNormEssSup]
    refine essSup_le_of_ae_le _ ?_
    refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun z hz => ?_
    calc ‖w z‖ₑ
        ≤ ∫⁻ y in Ioo c d, ‖wx (z.1, y)‖ₑ := hpt z.1 hz.1 z.2 hz.2
      _ ≤ ∫⁻ _ in Ioo c d, M :=
          lintegral_mono_ae
            (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => hwx_le_M (z.1, y) ⟨hz.1, hy⟩)
      _ = ENNReal.ofReal (d - c) * M := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hqr_ge : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    have hqr_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hqr_ge
    have hslice_rpow : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d,
        ‖w (t, x)‖ₑ ^ q.toReal ≤
          ENNReal.ofReal (d - c) ^ (q.toReal - 1) *
            ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal := by
      intro t ht x hx
      have hmeas_t : AEStronglyMeasurable (fun y => wx (t, y)) (volume.restrict (Ioo c d)) :=
        (hwx_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy => ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hy⟩).aestronglyMeasurable
          measurableSet_Ioo
      have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (Ioo c d)) (f := fun y => wx (t, y))
        (Fact.out : 1 ≤ q) hmeas_t
      rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_eLpNorm' hq0 hq_top hmeas_t,
        eLpNorm'_eq_lintegral_enorm, Measure.restrict_apply_univ, Real.volume_Ioo] at hholder
      · simp only [ENNReal.toReal_one, div_one] at hholder
        calc ‖w (t, x)‖ₑ ^ q.toReal
            ≤ (∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ) ^ q.toReal :=
              ENNReal.rpow_le_rpow (hpt t ht x hx) hqr_pos.le
          _ ≤ ((∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal) ^ (1 / q.toReal) *
                ENNReal.ofReal (d - c) ^ (1 - 1 / q.toReal)) ^ q.toReal :=
              ENNReal.rpow_le_rpow hholder hqr_pos.le
          _ = ((∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal *
                (ENNReal.ofReal (d - c) ^ (1 - 1 / q.toReal)) ^ q.toReal :=
              ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le
          _ = ENNReal.ofReal (d - c) ^ (q.toReal - 1) *
                ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal := by
              rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne',
                ENNReal.rpow_one, mul_comm]
              congr 2
              field_simp [hqr_pos.ne']
      · exact hmeas_t
    rw [eLpNorm_eq_eLpNorm' hq0 hq_top hasm_w, eLpNorm'_eq_lintegral_enorm,
      eLpNorm_eq_eLpNorm' hq0 hq_top hasm_wx, eLpNorm'_eq_lintegral_enorm]
    have hmeas_w : AEMeasurable (fun z => ‖w z‖ₑ ^ q.toReal) (rectMeasure a b c d) :=
      hasm_w.enorm.pow_const q.toReal
    have hmeas_wx : AEMeasurable (fun z => ‖wx z‖ₑ ^ q.toReal) (rectMeasure a b c d) :=
      hasm_wx.enorm.pow_const q.toReal
    have hlint : (∫⁻ z, ‖w z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ≤
        ENNReal.ofReal (d - c) ^ q.toReal * ∫⁻ z, ‖wx z‖ₑ ^ q.toReal ∂rectMeasure a b c d := by
      rw [volume_restrict_open_rect] at hmeas_w hmeas_wx ⊢
      rw [lintegral_prod _ hmeas_w, lintegral_prod _ hmeas_wx,
        ← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      calc (∫⁻ x in Ioo c d, ‖w (t, x)‖ₑ ^ q.toReal)
          ≤ ∫⁻ _ in Ioo c d,
              ENNReal.ofReal (d - c) ^ (q.toReal - 1) *
                ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact hslice_rpow t ht x hx
        _ = ENNReal.ofReal (d - c) *
              (ENNReal.ofReal (d - c) ^ (q.toReal - 1) *
                ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal) := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ = ENNReal.ofReal (d - c) ^ q.toReal * ∫⁻ y in Ioo c d, ‖wx (t, y)‖ₑ ^ q.toReal := by
            rw [← mul_assoc]
            congr 1
            have hdc : ENNReal.ofReal (d - c) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'
            calc ENNReal.ofReal (d - c) * ENNReal.ofReal (d - c) ^ (q.toReal - 1)
                = ENNReal.ofReal (d - c) ^ (1 : ℝ) * ENNReal.ofReal (d - c) ^ (q.toReal - 1) := by
                    rw [ENNReal.rpow_one]
              _ = ENNReal.ofReal (d - c) ^ (1 + (q.toReal - 1)) :=
                    (ENNReal.rpow_add _ _ hdc ENNReal.ofReal_ne_top).symm
              _ = ENNReal.ofReal (d - c) ^ q.toReal := by congr 1; ring
    calc (∫⁻ z, ‖w z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal)
        ≤ (ENNReal.ofReal (d - c) ^ q.toReal *
            ∫⁻ z, ‖wx z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (ENNReal.ofReal (d - c) ^ q.toReal) ^ (1 / q.toReal) *
            (∫⁻ z, ‖wx z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (d - c) *
            (∫⁻ z, ‖wx z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one]

/-- `L^q` Poincaré inequality in the first variable for `C¹` zero-boundary functions on
`[a, b] × [c, d]`, for every `1 ≤ q ≤ ∞`. -/
theorem c1_zero_eLpNorm_le_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b ×ˢ Icc c d))
    (hw_bdry : ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w z = 0) :
    eLpNorm w q (rectMeasure a b c d) ≤
      ENNReal.ofReal (b - a) *
        eLpNorm (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0)) q
          (rectMeasure a b c d) := by
  let R := Icc a b ×ˢ Icc c d
  let wt : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ w R z (1, 0)
  have hwt_cont : ContinuousOn wt R :=
    (AnalysisBase.Domains.rect_continuousOn_partials hab hcd hw).1
  have hpt : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, ‖w (t, x)‖ₑ ≤ ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ := by
    intro t ht x hx
    rw [(c1_zero_slice_ftc_fst hab hcd hw hw_bdry ht hx).1]
    rw [intervalIntegral.integral_of_le ht.1.le]
    calc ‖∫ s in Ioc a t, wt (s, x)‖ₑ
        ≤ ∫⁻ s in Ioc a t, ‖wt (s, x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
          exact lintegral_mono_set (Ioc_subset_Ioc_right ht.2.le)
  have hΩ_open : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  have hasm_w : AEStronglyMeasurable w (rectMeasure a b c d) :=
    (hw.continuousOn.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      hΩ_open.measurableSet
  have hasm_wt : AEStronglyMeasurable wt (rectMeasure a b c d) :=
    (hwt_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      hΩ_open.measurableSet
  by_cases hq_top : q = ⊤
  · subst hq_top
    rw [eLpNorm_exponent_top hasm_w, eLpNorm_exponent_top hasm_wt]
    set M := eLpNormEssSup wt (rectMeasure a b c d)
    have hwt_le_M : ∀ z ∈ Ioo a b ×ˢ Ioo c d, ‖wt z‖ₑ ≤ M := by
      intro z hz
      have hwt_cont_open : ContinuousOn (fun u => ‖wt u‖ₑ) (Ioo a b ×ˢ Ioo c d) :=
        continuous_enorm.comp_continuousOn
          (hwt_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      by_contra hlt
      push Not at hlt
      have hU_open : IsOpen {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ} :=
        hwt_cont_open.isOpen_inter_preimage hΩ_open isOpen_Ioi
      have hU_ne : ({u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ}).Nonempty := ⟨z, hz, hlt⟩
      have hU_pos : 0 < rectMeasure a b c d {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ} := by
        rw [rectMeasure, Measure.restrict_apply hU_open.measurableSet]
        have hinter : {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ} ∩ (Ioo a b ×ˢ Ioo c d) =
            {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ} :=
          inter_eq_left.mpr fun u hu => hu.1
        rw [hinter]
        exact hU_open.measure_pos volume hU_ne
      have hle_ae : ∀ᵐ u ∂rectMeasure a b c d, ‖wt u‖ₑ ≤ M := ae_le_eLpNormEssSup
      have hzero : rectMeasure a b c d {u ∈ Ioo a b ×ˢ Ioo c d | M < ‖wt u‖ₑ} = 0 := by
        refine measure_mono_null (fun u hu => ?_) (ae_iff.mp hle_ae)
        exact not_le.mpr hu.2
      exact hU_pos.ne' hzero
    rw [eLpNormEssSup]
    refine essSup_le_of_ae_le _ ?_
    refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun z hz => ?_
    calc ‖w z‖ₑ
        ≤ ∫⁻ s in Ioo a b, ‖wt (s, z.2)‖ₑ := hpt z.1 hz.1 z.2 hz.2
      _ ≤ ∫⁻ _ in Ioo a b, M :=
          lintegral_mono_ae
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => hwt_le_M (s, z.2) ⟨hs, hz.2⟩)
      _ = ENNReal.ofReal (b - a) * M := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hqr_ge : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
    have hqr_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hqr_ge
    have hslice_rpow : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d,
        ‖w (t, x)‖ₑ ^ q.toReal ≤
          ENNReal.ofReal (b - a) ^ (q.toReal - 1) *
            ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal := by
      intro t ht x hx
      have hmeas_x : AEStronglyMeasurable (fun s => wt (s, x)) (volume.restrict (Ioo a b)) :=
        (hwt_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hx⟩).aestronglyMeasurable
          measurableSet_Ioo
      have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (Ioo a b)) (f := fun s => wt (s, x))
        (Fact.out : 1 ≤ q) hmeas_x
      rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_eLpNorm' hq0 hq_top hmeas_x,
        eLpNorm'_eq_lintegral_enorm, Measure.restrict_apply_univ, Real.volume_Ioo] at hholder
      · simp only [ENNReal.toReal_one, div_one] at hholder
        calc ‖w (t, x)‖ₑ ^ q.toReal
            ≤ (∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ) ^ q.toReal :=
              ENNReal.rpow_le_rpow (hpt t ht x hx) hqr_pos.le
          _ ≤ ((∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal) ^ (1 / q.toReal) *
                ENNReal.ofReal (b - a) ^ (1 - 1 / q.toReal)) ^ q.toReal :=
              ENNReal.rpow_le_rpow hholder hqr_pos.le
          _ = ((∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal *
                (ENNReal.ofReal (b - a) ^ (1 - 1 / q.toReal)) ^ q.toReal :=
              ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le
          _ = ENNReal.ofReal (b - a) ^ (q.toReal - 1) *
                ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal := by
              rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne',
                ENNReal.rpow_one, mul_comm]
              congr 2
              field_simp [hqr_pos.ne']
      · exact hmeas_x
    rw [eLpNorm_eq_eLpNorm' hq0 hq_top hasm_w, eLpNorm'_eq_lintegral_enorm,
      eLpNorm_eq_eLpNorm' hq0 hq_top hasm_wt, eLpNorm'_eq_lintegral_enorm]
    have hmeas_w : AEMeasurable (fun z => ‖w z‖ₑ ^ q.toReal) (rectMeasure a b c d) :=
      hasm_w.enorm.pow_const q.toReal
    have hmeas_wt : AEMeasurable (fun z => ‖wt z‖ₑ ^ q.toReal) (rectMeasure a b c d) :=
      hasm_wt.enorm.pow_const q.toReal
    have hlint : (∫⁻ z, ‖w z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ≤
        ENNReal.ofReal (b - a) ^ q.toReal * ∫⁻ z, ‖wt z‖ₑ ^ q.toReal ∂rectMeasure a b c d := by
      rw [volume_restrict_open_rect] at hmeas_w hmeas_wt ⊢
      rw [lintegral_prod_symm _ hmeas_w, lintegral_prod_symm _ hmeas_wt,
        ← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      calc (∫⁻ t in Ioo a b, ‖w (t, x)‖ₑ ^ q.toReal)
          ≤ ∫⁻ _ in Ioo a b,
              ENNReal.ofReal (b - a) ^ (q.toReal - 1) *
                ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hslice_rpow t ht x hx
        _ = ENNReal.ofReal (b - a) *
              (ENNReal.ofReal (b - a) ^ (q.toReal - 1) *
                ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal) := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ = ENNReal.ofReal (b - a) ^ q.toReal * ∫⁻ s in Ioo a b, ‖wt (s, x)‖ₑ ^ q.toReal := by
            rw [← mul_assoc]
            congr 1
            have hba : ENNReal.ofReal (b - a) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
            calc ENNReal.ofReal (b - a) * ENNReal.ofReal (b - a) ^ (q.toReal - 1)
                = ENNReal.ofReal (b - a) ^ (1 : ℝ) * ENNReal.ofReal (b - a) ^ (q.toReal - 1) := by
                    rw [ENNReal.rpow_one]
              _ = ENNReal.ofReal (b - a) ^ (1 + (q.toReal - 1)) :=
                    (ENNReal.rpow_add _ _ hba ENNReal.ofReal_ne_top).symm
              _ = ENNReal.ofReal (b - a) ^ q.toReal := by congr 1; ring
    calc (∫⁻ z, ‖w z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal)
        ≤ (ENNReal.ofReal (b - a) ^ q.toReal *
            ∫⁻ z, ‖wt z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (ENNReal.ofReal (b - a) ^ q.toReal) ^ (1 / q.toReal) *
            (∫⁻ z, ‖wt z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (b - a) *
            (∫⁻ z, ‖wt z‖ₑ ^ q.toReal ∂rectMeasure a b c d) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one]

/-- Helper: extract a fast-converging `C¹` zero-boundary approximating sequence for `u ∈ RectW1p0`,
with geometric `L¹` convergence of `w_k`, `∂_t w_k`, and `∂_x w_k`. -/
theorem exists_fast_c1_zero_approx {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ∃ (w : ℕ → ℝ × ℝ → ℝ),
      (∀ k, ContDiffOn ℝ 1 (w k) (Icc a b ×ˢ Icc c d)) ∧
      (∀ k, ∀ z ∈ frontier (Icc a b ×ˢ Icc c d), w k z = 0) ∧
      (∫⁻ z, ∑' k, ‖w k z - (RectW1p0.valueMap hab hcd q u) z‖ₑ ∂rectMeasure a b c d) < ⊤ ∧
      (∫⁻ z, ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (1, 0) -
          (RectW1p0.derivFstMap hab hcd q u) z‖ₑ ∂rectMeasure a b c d) < ⊤ ∧
      (∫⁻ z, ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (0, 1) -
          (RectW1p0.derivSndMap hab hcd q u) z‖ₑ ∂rectMeasure a b c d) < ⊤ := by
  let μ := rectMeasure a b c d
  have hμ_fin : μ univ ≠ ⊤ := measure_ne_top μ univ
  let Cμ : ℝ≥0∞ := μ univ ^ (1 - 1 / q.toReal)
  have h1q : 0 ≤ 1 - 1 / q.toReal := by
    by_cases hq_top : q = ⊤
    · subst hq_top; simp
    · have h1 : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
      have : 1 / q.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
      linarith
  have hCμ_fin : Cμ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h1q hμ_fin
  have hex : ∀ k : ℕ, ∃ wk : ℝ × ℝ → ℝ,
      ∃ hwk : ContDiffOn ℝ 1 wk (Icc a b ×ˢ Icc c d),
        (∀ z ∈ frontier (Icc a b ×ˢ Icc c d), wk z = 0) ∧
        ‖rectC1Jet hab hcd q hwk - u.1‖ < (2 : ℝ)⁻¹ ^ k := by
    intro k
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp u.2 ((2 : ℝ)⁻¹ ^ k) hpos
    rcases hv_mem with ⟨wk, hwk, hwk_bdry, rfl⟩
    rw [dist_eq_norm, norm_sub_rev] at hv_dist
    exact ⟨wk, hwk, hwk_bdry, hv_dist⟩
  choose w hw hw_bdry hnorm using hex
  have hgeom : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) < ⊤ := by
    have hsum : Summable (fun k : ℕ => ((2 : ℝ)⁻¹ : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have heq : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) =
        ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ)⁻¹ : ℝ) ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have h_l1_le : ∀ {f : ℝ × ℝ → ℝ} {g : RectLp a b c d q}
      (hf : MemLp f q μ) (k : ℕ),
      ‖hf.toLp f - g‖ < (2 : ℝ)⁻¹ ^ k →
      (∫⁻ z, ‖f z - g z‖ₑ ∂μ) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) * Cμ := by
    intro f g hf k hlt
    have hae : (fun z => f z - g z) =ᵐ[μ] (hf.toLp f - g : RectLp a b c d q) := by
      filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) g] with z h1 h2
      rw [h2, Pi.sub_apply, h1]
    have h1_eq : (∫⁻ z, ‖f z - g z‖ₑ ∂μ) = eLpNorm (fun z => f z - g z) 1 μ :=
      (eLpNorm_one_eq_lintegral_enorm (f := fun z => f z - g z)
        (hf.aestronglyMeasurable.sub (Lp.aestronglyMeasurable g))).symm
    rw [h1_eq, eLpNorm_congr_ae hae]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ q)
      (Lp.aestronglyMeasurable (hf.toLp f - g))
    simp only [ENNReal.toReal_one, div_one] at h1
    calc eLpNorm (hf.toLp f - g : RectLp a b c d q) 1 μ
        ≤ eLpNorm (hf.toLp f - g : RectLp a b c d q) q μ * Cμ := h1
      _ = ‖hf.toLp f - g‖ₑ * Cμ := by rw [← Lp.enorm_def]
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) * Cμ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hlt.le
  have hbound : ∀ (F : ℕ → ℝ × ℝ → ℝ) (g : RectLp a b c d q),
      (∀ k, AEMeasurable (fun z => ‖F k z - g z‖ₑ) μ) →
      (∀ k, (∫⁻ z, ‖F k z - g z‖ₑ ∂μ) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) * Cμ) →
      (∫⁻ z, ∑' k, ‖F k z - g z‖ₑ ∂μ) < ⊤ := by
    intro F g hmeas hle
    rw [lintegral_tsum hmeas]
    calc (∑' k, ∫⁻ z, ‖F k z - g z‖ₑ ∂μ)
        ≤ ∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) * Cμ := ENNReal.tsum_le_tsum hle
      _ = (∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) * Cμ := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hgeom hCμ_fin.lt_top
  have hmem_of_cont : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Icc a b ×ˢ Icc c d) → MemLp F q μ := by
    intro F hF
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF
    have hmeas : AEStronglyMeasurable F μ :=
      (hF.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have htop : MemLp F ⊤ μ :=
      memLp_top_of_bound hmeas C
        (ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz =>
          hC z (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hz))
    exact htop.mono_exponent le_top
  refine ⟨w, hw, hw_bdry, ?_, ?_, ?_⟩
  · refine hbound w (RectW1p0.valueMap hab hcd q u) (fun k => ?_) (fun k => ?_)
    · exact ((hmem_of_cont (hw k).continuousOn).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable _)).enorm
    · exact h_l1_le (hmem_of_cont (hw k).continuousOn) k
        ((norm_fst_le (rectC1Jet hab hcd q (hw k) - u.1)).trans_lt (hnorm k))
  · refine hbound (fun k z => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (1, 0))
      (RectW1p0.derivFstMap hab hcd q u) (fun k => ?_) (fun k => ?_)
    · exact ((hmem_of_cont (AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).1)
        |>.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)).enorm
    · have hlt : ‖(hmem_of_cont
          (AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).1).toLp _ -
          RectW1p0.derivFstMap hab hcd q u‖ < (2 : ℝ)⁻¹ ^ k := by
        have hle1 : ‖(rectC1Jet hab hcd q (hw k) - u.1).2.1‖ ≤ ‖rectC1Jet hab hcd q (hw k) - u.1‖ :=
          (norm_fst_le _).trans (norm_snd_le _)
        exact hle1.trans_lt (hnorm k)
      exact h_l1_le _ k hlt
  · refine hbound (fun k z => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (0, 1))
      (RectW1p0.derivSndMap hab hcd q u) (fun k => ?_) (fun k => ?_)
    · exact ((hmem_of_cont (AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).2)
        |>.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)).enorm
    · have hlt : ‖(hmem_of_cont
          (AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).2).toLp _ -
          RectW1p0.derivSndMap hab hcd q u‖ < (2 : ℝ)⁻¹ ^ k := by
        have hle1 : ‖(rectC1Jet hab hcd q (hw k) - u.1).2.2‖ ≤ ‖rectC1Jet hab hcd q (hw k) - u.1‖ :=
          (norm_snd_le _).trans (norm_snd_le _)
        exact hle1.trans_lt (hnorm k)
      exact h_l1_le _ k hlt

end RectangleZeroSlices

end

end AnalysisBase.Sobolev
