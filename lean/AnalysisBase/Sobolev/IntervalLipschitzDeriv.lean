/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative
import AnalysisBase.Sobolev.IntervalBanach

/-!
# The derivative of a `C¹` function in `W^{2,∞}(a, b)` is Lipschitz

Let `a < b` and let `f` be `C¹` on `[a, b]` such that `f`, its weak derivative `g` and its second
weak derivative `h` lie in `L^∞(a, b)` (so `f ∈ W^{2,∞}(a, b)`). Then `derivWithin f (Icc a b)` is
Lipschitz on `[a, b]` with constant `‖h‖_{L^∞(a, b)}`.

The proof uses the library's one-dimensional Sobolev calculus: the classical derivative of a `C¹`
function is a weak derivative, weak derivatives are unique almost everywhere
(`AnalysisBase.Sobolev.Interval.HasWeakDeriv.unique`), and the continuous representative of a
`W^{1,∞}(a, b)` function has increments given by the integral of its weak derivative
(`AnalysisBase.Sobolev.interval_sobolev_continuous_representative`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

/-- Integration by parts: for `f` that is `C¹` on `[a, b]`, the derivative `derivWithin f [a, b]` is
a weak derivative of `f` on `(a, b)`. -/
theorem weakDeriv_of_contDiffOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc a b)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, f x * deriv φ x = -∫ x in a..b, derivWithin f (Icc a b) x * φ x := by
  intro φ hφ hφc hφs
  have hFc : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφs h).1.false
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφs h).2.false
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := f) (v := φ) (u' := derivWithin f (Icc a b)) (v' := deriv φ) (a := a) (b := b)
    (by rw [huIcc]; exact hf1.continuousOn)
    (by rw [huIcc]; exact hφ.continuous.continuousOn)
    (fun x hx => by
      rw [min_eq_left hab.le, max_eq_right hab.le] at hx
      have hda : DifferentiableAt ℝ f x :=
        (hf1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hda.hasDerivAt.hasDerivWithinAt)
    (fun x _ => ((hφ.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt)
    ((hFc.intervalIntegrable_of_Icc hab.le))
    ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [key, hφa, hφb]
  simp

/-- **The derivative of a `C¹` function in `W^{2,∞}(a, b)` is Lipschitz.** Let `f` be `C¹` on
`[a, b]` with `f, g, h ∈ L^∞(a, b)`, `g` a weak derivative of `f` and `h` a weak derivative of `g`
on `(a, b)`. Then `derivWithin f [a, b]` is Lipschitz on `[a, b]` with constant `‖h‖_{L^∞(a, b)}`.
-/
theorem lipschitzOnWith_derivWithin_of_weak_second_deriv {a b : ℝ} (hab : a < b) {f g h : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc a b))
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b)))
    (hh : MemLp h ⊤ (volume.restrict (Ioo a b)))
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, f x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hgh : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, g x * deriv φ x = -∫ x in a..b, h x * φ x) :
    LipschitzOnWith (eLpNorm h ⊤ (volume.restrict (Ioo a b))).toNNReal
      (derivWithin f (Icc a b)) (Icc a b) := by
  set μ : Measure ℝ := volume.restrict (Ioo a b) with hμ
  set F : ℝ → ℝ := derivWithin f (Icc a b) with hF
  have hFc : ContinuousOn F (Icc a b) :=
    hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hFmem : MemLp F ⊤ μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    exact memLp_top_of_bound
      ((hFc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hC x (Ioo_subset_Icc_self hx))
  -- the classical derivative is a weak derivative, hence equals `g` a.e.
  have hFw := weakDeriv_of_contDiffOn_Icc hab hf1
  let I : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have h1 : Interval.HasWeakDeriv I f g :=
      (Interval.hasWeakDeriv_Ioo_iff hab.le le_top hf hg).mpr hfg
  have h2 : Interval.HasWeakDeriv I f F :=
    (Interval.hasWeakDeriv_Ioo_iff hab.le le_top hf hFmem).mpr hFw
  have hgF : g =ᵐ[μ] F := h1.unique h2
  have h3 : Interval.HasWeakDeriv I g h :=
    (Interval.hasWeakDeriv_Ioo_iff hab.le le_top hg hh).mpr hgh
  have h4 : Interval.HasWeakDeriv I F h := (Interval.hasWeakDeriv_congr hgF
    (Filter.EventuallyEq.refl _ h)).mp h3
  have hFh := (Interval.hasWeakDeriv_Ioo_iff hab.le le_top hFmem hh).mp h4
  have hinc := (interval_sobolev_continuous_representative hab le_top hFmem hh hFh).2 F hFc
    (Filter.EventuallyEq.refl _ F)
  -- the essential bound of `h`
  have hE : eLpNorm h ⊤ μ < ⊤ := hh.eLpNorm_lt_top
  set L : ℝ := (eLpNorm h ⊤ μ).toReal with hL
  have hae : ∀ᵐ t ∂μ, ‖h t‖ ≤ L := by
    have h1 := enorm_ae_le_eLpNormEssSup h μ
    filter_upwards [h1] with t ht
    have := ENNReal.toReal_mono hE.ne (ht.trans eLpNormEssSup_le_eLpNorm_top)
    simpa [hL] using this
  have hae' : ∀ᵐ t ∂volume, t ∈ Ioo a b → ‖h t‖ ≤ L := (ae_restrict_iff' measurableSet_Ioo).mp hae
  have hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≤ x → ‖F x - F y‖ ≤ L * (x - y) := by
    intro x hx y hy hyx
    rw [hinc x hx y hy]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (a := y) (b := x) (μ := volume)
      (f := h) (g := fun _ => L) hyx
      (by
        filter_upwards [hae', (Set.countable_singleton b).ae_notMem volume] with t ht hb htm
        have htb : t < b := lt_of_le_of_ne (htm.2.trans hx.2) (by simpa using hb)
        exact ht ⟨lt_of_le_of_lt hy.1 htm.1, htb⟩)
      intervalIntegrable_const
    simpa [mul_comm] using hle
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  have hcoe : (((eLpNorm h ⊤ μ).toNNReal : ℝ≥0) : ℝ) = L := rfl
  rw [hcoe]
  rcases le_total y x with hyx | hxy
  · have := hbound x hx y hy hyx
    rw [Real.norm_eq_abs] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact this
  · have := hbound y hy x hx hxy
    rw [Real.norm_eq_abs] at this
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (F x) (F y)]
    exact this

end AnalysisBase.Sobolev
