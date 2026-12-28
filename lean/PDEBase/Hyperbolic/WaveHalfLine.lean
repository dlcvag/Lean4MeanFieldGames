/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Hyperbolic.DAlembert
import PDEBase.Spec.Hyperbolic.Wave

/-!
# Reflection formula for the one-dimensional wave equation on the half-line

For `g ∈ C²([0, ∞))` and `h ∈ C¹([0, ∞))` satisfying the boundary compatibility conditions
`g(0) = 0`, `h(0) = 0`, and `g''(0⁺) = 0`, the odd reflections of `g` and `h` belong to `C²(ℝ)`
and `C¹(ℝ)`, respectively. Applying d'Alembert's formula (`PDEBase.Hyperbolic.dAlembert`) yields
the explicit half-line solution (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
"A reflection method", formulas (9)–(10), p. 69):
* `u(x, t) = ½ (g(x + t) + g(x - t)) + ½ ∫_{x-t}^{x+t} h(y) dy` for `0 ≤ t ≤ x`,
* `u(x, t) = ½ (g(x + t) - g(t - x)) + ½ ∫_{t-x}^{x+t} h(y) dy` for `0 ≤ x < t`.

It belongs to `C²([0, ∞) × [0, ∞))`, solves `u_tt = u_xx` on `(0, ∞) × (0, ∞)`, vanishes on the
boundary `{0} × [0, ∞)`, and attains the initial data `u = g` and `u_t = h` on `[0, ∞) × {0}`.

## Main declarations

* `PDEBase.Hyperbolic.waveHalfLine`: the function `u` of Evans §2.4.1, formula (10) (p. 69).
* `PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable`: explicit interval integrability of `h` on
  both domains of integration in `waveHalfLine`.
* `PDEBase.Hyperbolic.waveHalfLine_contDiffOn`: `u ∈ C²([0, ∞) × [0, ∞))` under the compatibility
  conditions `g(0) = 0`, `h(0) = 0`, `g''(0⁺) = 0`.
* `PDEBase.Hyperbolic.waveHalfLine_wave`: `u_tt = u_xx` on `(0, ∞) × (0, ∞)`.
* `PDEBase.Hyperbolic.waveHalfLine_boundary`: `u(0, t⁰) = 0` and `u(x, t) → 0` as
  `(x, t) → (0, t⁰)` from `(0, ∞) × (0, ∞)`.
* `PDEBase.Hyperbolic.waveHalfLine_tendsto`, `PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv`:
  initial displacement `u = g` and initial velocity `u_t = h` at `t = 0` and as limits from
  `(0, ∞) × (0, ∞)`.
-/

open Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Hyperbolic

/-! ### Odd reflection and `C¹` / `C²` regularity on `ℝ` -/

/-- Odd reflection of `f : ℝ → ℝ` from `[0, ∞)` to `ℝ`. -/
private def oddExtend (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else -f (-x)

private theorem oddExtend_of_nonneg {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    oddExtend f x = f x := by
  simp [oddExtend, hx]

private theorem oddExtend_of_nonpos {f : ℝ → ℝ} (hf0 : f 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    oddExtend f x = -f (-x) := by
  unfold oddExtend
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm hx h
    subst hx0; simp [hf0]
  · rfl

private theorem oddExtend_neg {f : ℝ → ℝ} (hf0 : f 0 = 0) (x : ℝ) :
    oddExtend f (-x) = -oddExtend f x := by
  rcases le_total 0 x with hx | hx
  · rw [oddExtend_of_nonneg hx, oddExtend_of_nonpos hf0 (neg_nonpos.mpr hx), neg_neg]
  · rw [oddExtend_of_nonpos hf0 hx, oddExtend_of_nonneg (neg_nonneg.mpr hx), neg_neg]

private theorem oddExtend_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0) :
    Continuous (oddExtend f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have heq : oddExtend f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using oddExtend_of_nonneg hy.le
    exact ((hf.continuousAt (Ici_mem_nhds hx)).congr heq.symm)
  · rw [ContinuousAt, oddExtend_of_nonneg le_rfl, hf0]
    have habs : Continuous fun y : ℝ => f |y| :=
      hf.comp_continuous continuous_abs abs_nonneg
    have h0 : Tendsto (fun y : ℝ => ‖f |y|‖) (𝓝 0) (𝓝 0) := by
      simpa [hf0] using habs.tendsto 0 |>.norm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0
    unfold oddExtend
    split_ifs with hy
    · simp [abs_of_nonneg hy]
    · push Not at hy
      simp [abs_of_neg hy]
  · have heq : oddExtend f =ᶠ[𝓝 x] fun y => -f (-y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using oddExtend_of_nonpos hf0 hy.le
    have hc : ContinuousAt (fun y => -f (-y)) x := by
      have hneg : 0 < -x := neg_pos.mpr hx
      exact ((hf.continuousAt (Ici_mem_nhds hneg)).comp continuous_neg.continuousAt).neg
    exact hc.congr heq.symm

private theorem hasDerivAt_of_ici_iic {f : ℝ → ℝ} {d x : ℝ}
    (h1 : HasDerivWithinAt f d (Ici x) x) (h2 : HasDerivWithinAt f d (Iic x) x) :
    HasDerivAt f d x := by
  rw [← hasDerivWithinAt_univ, ← Ici_union_Iic (a := x)]
  exact h1.union h2

private theorem hasDerivAt_oddExtend {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ici 0))
    (hf0 : f 0 = 0) (x : ℝ) :
    HasDerivAt (oddExtend f) (derivWithin f (Ici 0) |x|) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hd : HasDerivAt f (derivWithin f (Ici 0) x) x :=
      (hf x hx.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)
    have heq : oddExtend f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using oddExtend_of_nonneg hy.le
    simpa [abs_of_pos hx] using hd.congr_of_eventuallyEq heq
  · simp only [abs_zero]
    refine hasDerivAt_of_ici_iic ?_ ?_
    · exact (hf 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt.congr
        (fun y hy => oddExtend_of_nonneg hy) (oddExtend_of_nonneg le_rfl)
    · have hd0 : HasDerivWithinAt f (derivWithin f (Ici 0) 0) (Ici 0) (-0) := by
        simpa using (hf 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun y => f (-y))
          (derivWithin f (Ici 0) 0 * -1) (Iic 0) 0 :=
        hd0.comp 0 (hasDerivAt_neg 0).hasDerivWithinAt
          (fun y (hy : y ≤ 0) => mem_Ici.mpr (neg_nonneg.mpr hy))
      have hneg : HasDerivWithinAt (fun y => -f (-y)) (derivWithin f (Ici 0) 0) (Iic 0) 0 := by
        simpa [Pi.neg_def] using hcomp.neg
      exact hneg.congr (fun y hy => oddExtend_of_nonpos hf0 hy) (oddExtend_of_nonpos hf0 le_rfl)
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hd : HasDerivAt f (derivWithin f (Ici 0) (-x)) (-x) :=
      (hf (-x) hnx.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hnx)
    have hcomp : HasDerivAt (fun y => -f (-y)) (derivWithin f (Ici 0) (-x)) x := by
      simpa [Function.comp_def, Pi.neg_def] using (hd.comp x (hasDerivAt_neg x)).neg
    have heq : oddExtend f =ᶠ[𝓝 x] fun y => -f (-y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using oddExtend_of_nonpos hf0 hy.le
    simpa [abs_of_neg hx] using hcomp.congr_of_eventuallyEq heq

private theorem oddExtend_contDiff_one {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : f 0 = 0) : ContDiff ℝ 1 (oddExtend f) := by
  obtain ⟨hfd, hfc⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hf
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_oddExtend hfd hf0 x).differentiableAt, ?_⟩
  have hderiv : deriv (oddExtend f) = fun x => derivWithin f (Ici 0) |x| :=
    funext fun x => (hasDerivAt_oddExtend hfd hf0 x).deriv
  rw [hderiv]
  exact hfc.comp_continuous continuous_abs abs_nonneg

private theorem hasDerivAt_evenAbs {f₁ : ℝ → ℝ} (hf₁ : DifferentiableOn ℝ f₁ (Ici 0))
    (hf₂0 : derivWithin f₁ (Ici 0) 0 = 0) (x : ℝ) :
    HasDerivAt (fun y => f₁ |y|) (oddExtend (derivWithin f₁ (Ici 0)) x) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hd : HasDerivAt f₁ (derivWithin f₁ (Ici 0) x) x :=
      (hf₁ x hx.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)
    have heq : (fun y : ℝ => f₁ |y|) =ᶠ[𝓝 x] f₁ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using congrArg f₁ (abs_of_pos hy)
    simpa [oddExtend_of_nonneg hx.le] using hd.congr_of_eventuallyEq heq
  · rw [oddExtend_of_nonneg le_rfl, hf₂0]
    refine hasDerivAt_of_ici_iic ?_ ?_
    · have hd0 : HasDerivWithinAt f₁ 0 (Ici 0) 0 := by
        simpa [hf₂0] using (hf₁ 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt
      exact hd0.congr (fun y hy => congrArg f₁ (abs_of_nonneg hy)) (by simp)
    · have hd0 : HasDerivWithinAt f₁ 0 (Ici 0) (-0) := by
        simpa [hf₂0] using (hf₁ 0 (mem_Ici.mpr le_rfl)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun y => f₁ (-y)) 0 (Iic 0) 0 := by
        simpa [Function.comp_def] using
          hd0.comp 0 ((hasDerivAt_neg 0).hasDerivWithinAt (s := Iic 0))
            (fun y (hy : y ≤ 0) => mem_Ici.mpr (neg_nonneg.mpr hy))
      exact hcomp.congr (fun y hy => congrArg f₁ (abs_of_nonpos hy)) (by simp)
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hd : HasDerivAt f₁ (derivWithin f₁ (Ici 0) (-x)) (-x) :=
      (hf₁ (-x) hnx.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hnx)
    have hcomp : HasDerivAt (fun y => f₁ (-y)) (-derivWithin f₁ (Ici 0) (-x)) x := by
      simpa [Function.comp_def] using hd.comp x (hasDerivAt_neg x)
    have heq : (fun y : ℝ => f₁ |y|) =ᶠ[𝓝 x] fun y => f₁ (-y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using congrArg f₁ (abs_of_neg hy)
    simpa [oddExtend_of_nonpos hf₂0 hx.le] using hcomp.congr_of_eventuallyEq heq

private theorem oddExtend_contDiff_two {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg0 : g 0 = 0) (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0) :
    ContDiff ℝ 2 (oddExtend g) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hg ⊢
  obtain ⟨hgd, _, hg₁⟩ := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hg
  obtain ⟨hg₁d, hg₂c⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hg₁
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_oddExtend hgd hg0 x).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (oddExtend g) = fun x => derivWithin g (Ici 0) |x| :=
    funext fun x => (hasDerivAt_oddExtend hgd hg0 x).deriv
  rw [hderiv, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_evenAbs hg₁d hg''0 x).differentiableAt, ?_⟩
  have hderiv₂ : deriv (fun x => derivWithin g (Ici 0) |x|) =
      oddExtend (derivWithin (derivWithin g (Ici 0)) (Ici 0)) :=
    funext fun x => (hasDerivAt_evenAbs hg₁d hg''0 x).deriv
  rw [hderiv₂]
  exact oddExtend_continuous hg₂c hg''0

/-! ### Reduction of `waveHalfLine` to `dAlembert` on `[0, ∞) × [0, ∞)` -/

/-- Explicit interval integrability of `h` on both integration intervals occurring in
`PDEBase.Hyperbolic.waveHalfLine` (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
formula (10), p. 69), ensuring the integrals in `waveHalfLine` are non-vacuous for `x, t ≥ 0`. -/
theorem waveHalfLine_intervalIntegrable {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (t ≤ x → IntervalIntegrable h MeasureTheory.volume (x - t) (x + t)) ∧
      (x < t → IntervalIntegrable h MeasureTheory.volume (t - x) (x + t)) := by
  refine ⟨fun htx => ?_, fun hxt => ?_⟩
  · refine (hh.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    intro y hy; exact le_trans (by linarith) hy.1
  · refine (hh.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    intro y hy; exact le_trans (by linarith) hy.1

private theorem waveHalfLine_eq_dAlembert {g h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    waveHalfLine g h x t = dAlembert (oddExtend g) (oddExtend h) x t := by
  have hhc : Continuous (oddExtend h) := oddExtend_continuous hh hh0
  unfold waveHalfLine dAlembert
  split_ifs with htx
  · rw [oddExtend_of_nonneg (by linarith), oddExtend_of_nonneg (by linarith)]
    congr 2
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact (oddExtend_of_nonneg (by linarith [hy.1])).symm
  · push Not at htx
    rw [oddExtend_of_nonneg (by linarith), oddExtend_of_nonpos hg0 (by linarith),
      show -(x - t) = t - x by ring, ← sub_eq_add_neg]
    congr 2
    symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hhc.intervalIntegrable (x - t) (t - x)) (hhc.intervalIntegrable (t - x) (x + t))]
    have hzero : ∫ y in (x - t)..(t - x), oddExtend h y = 0 := by
      have hsymm : ∫ y in (x - t)..(t - x), oddExtend h (-y) =
          ∫ y in (x - t)..(t - x), oddExtend h y := by
        rw [integral_comp_neg]
        congr 1 <;> ring
      have hodd : (fun y => oddExtend h (-y)) = fun y => -oddExtend h y :=
        funext fun y => oddExtend_neg hh0 y
      rw [hodd, integral_neg] at hsymm
      linarith
    rw [hzero, zero_add]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact oddExtend_of_nonneg (by linarith [hy.1])

/-- **Evans §2.4.1, "A reflection method" (p. 69), regularity.** Under `g ∈ C²([0, ∞))`,
`h ∈ C¹([0, ∞))`, and the compatibility conditions `g(0) = 0`, `h(0) = 0`, `g''(0⁺) = 0`, the
half-line reflection formula satisfies `u ∈ C²([0, ∞) × [0, ∞))`.

Evans remarks on p. 69 that `u` does not belong to `C²` up to the characteristic `x = t` unless
`g''(0) = 0`; on `[0, ∞)` the right-hand second derivative at `0` is written with iterated
`derivWithin ... (Ici 0)`. -/
theorem waveHalfLine_contDiffOn {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  have hg_ext := oddExtend_contDiff_two hg hg0 hg''0
  have hh_ext := oddExtend_contDiff_one hh hh0
  exact (dAlembert_contDiff hg_ext hh_ext).contDiffOn.congr fun p hp =>
    waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hp.1 hp.2

/-- **Evans §2.4.1, "A reflection method", formula (9)₁ (p. 69).** Under the compatibility
conditions at `x = 0`, `u` solves `u_tt = u_xx` at every point `(x, t)` of the open quadrant
`(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_wave {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s => deriv (fun r => waveHalfLine g h x r) s) t =
      deriv (fun y => deriv (fun z => waveHalfLine g h z t) y) x := by
  have hg_ext := oddExtend_contDiff_two hg hg0 hg''0
  have hh_ext := oddExtend_contDiff_one hh hh0
  have ht₁ : (fun s => deriv (fun r => waveHalfLine g h x r) s) =ᶠ[𝓝 t]
      fun s => deriv (fun r => dAlembert (oddExtend g) (oddExtend h) x r) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hx.le hr.le
  have hx₁ : (fun y => deriv (fun z => waveHalfLine g h z t) y) =ᶠ[𝓝 x]
      fun y => deriv (fun z => dAlembert (oddExtend g) (oddExtend h) z t) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hz.le ht.le
  rw [ht₁.deriv_eq, hx₁.deriv_eq, dAlembert_wave hg_ext hh_ext x t]

/-- **Evans §2.4.1, "A reflection method", formula (9)₃ (p. 69).** Homogeneous Dirichlet boundary
condition on `{x = 0} × [0, ∞)`: `u(0, t⁰) = 0` and `u(x, t) → 0` as `(x, t) → (0, t⁰)` within
`(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_boundary {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    waveHalfLine g h 0 t₀ = 0 ∧
      Tendsto (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (0, t₀)) (𝓝 0) := by
  have hval : waveHalfLine g h 0 t₀ = 0 := by
    unfold waveHalfLine
    split_ifs with h0
    · have ht0 : t₀ = 0 := le_antisymm h0 ht₀
      subst ht0; simp [hg0]
    · simp
  refine ⟨hval, ?_⟩
  have hc := (waveHalfLine_contDiffOn hg hh hg0 hh0 hg''0).continuousOn
  have hmem : ((0 : ℝ), t₀) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨mem_Ici.mpr le_rfl, ht₀⟩
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ⊆ Ici 0 ×ˢ Ici 0 := fun p hp => ⟨hp.1.le, hp.2.le⟩
  simpa [hval] using (hc.continuousWithinAt hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)

/-- **Evans §2.4.1, "A reflection method", formula (9)₂, first initial condition (p. 69).**
`u(x⁰, 0) = g(x⁰)` and `u(x, t) → g(x⁰)` as `(x, t) → (x⁰, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_tendsto {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    waveHalfLine g h x₀ 0 = g x₀ ∧
      Tendsto (fun p : ℝ × ℝ => waveHalfLine g h p.1 p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (x₀, 0)) (𝓝 (g x₀)) := by
  have hval : waveHalfLine g h x₀ 0 = g x₀ := by
    simp [waveHalfLine, hx₀, ← two_mul]
  refine ⟨hval, ?_⟩
  have hc := (waveHalfLine_contDiffOn hg hh hg0 hh0 hg''0).continuousOn
  have hmem : (x₀, (0 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨hx₀, mem_Ici.mpr le_rfl⟩
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ⊆ Ici 0 ×ˢ Ici 0 := fun p hp => ⟨hp.1.le, hp.2.le⟩
  simpa [hval] using (hc.continuousWithinAt hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)

/-- **Evans §2.4.1, "A reflection method", formula (9)₂, second initial condition (p. 69).**
The right-hand time derivative of `u(x⁰, ·)` at `t = 0` is `h(x⁰)`, and `u_t(x, t) → h(x⁰)` as
`(x, t) → (x⁰, 0)` within `(0, ∞) × (0, ∞)`. -/
theorem waveHalfLine_tendsto_deriv {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici 0)) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivWithinAt (fun r => waveHalfLine g h x₀ r) (h x₀) (Ici 0) 0 ∧
      Tendsto (fun p : ℝ × ℝ => deriv (fun r => waveHalfLine g h p.1 r) p.2)
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (x₀, 0)) (𝓝 (h x₀)) := by
  have hg_ext := oddExtend_contDiff_two hg hg0 hg''0
  have hh_ext := oddExtend_contDiff_one hh hh0
  have hd0 : HasDerivWithinAt (fun r => waveHalfLine g h x₀ r) (h x₀) (Ici 0) 0 := by
    have hd := (hasDerivAt_dAlembert_t hg_ext hh_ext x₀ 0).hasDerivWithinAt (s := Ici 0)
    have hval : (deriv (oddExtend g) (x₀ + 0) - deriv (oddExtend g) (x₀ - 0)) / 2 +
        (oddExtend h (x₀ + 0) + oddExtend h (x₀ - 0)) / 2 = h x₀ := by
      simp [oddExtend_of_nonneg hx₀, ← two_mul]
    rw [hval] at hd
    exact hd.congr (fun r hr => waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hx₀ hr)
      (waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hx₀ le_rfl)
  refine ⟨hd0, ?_⟩
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ⊆ {p : ℝ × ℝ | 0 < p.2} := fun _ hp => hp.2
  have hlim := (dAlembert_tendsto_deriv hg_ext hh_ext x₀).mono_left (nhdsWithin_mono _ hsub)
  rw [oddExtend_of_nonneg hx₀] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have heq : (fun r => dAlembert (oddExtend g) (oddExtend h) p.1 r) =ᶠ[𝓝 p.2]
      fun r => waveHalfLine g h p.1 r := by
    filter_upwards [Ioi_mem_nhds hp.2] with r hr
    exact (waveHalfLine_eq_dAlembert hh.continuousOn hg0 hh0 hp.1.le hr.le).symm
  exact heq.deriv_eq

end PDEBase.Hyperbolic
