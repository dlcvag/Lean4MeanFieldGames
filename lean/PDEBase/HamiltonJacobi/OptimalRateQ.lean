/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateRoots

/-!
# The mean of the roots of `h(y, q) = c` over a period

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter-convextorus.tex`, lines 1239–1306). For `h` with `Tonelli1 h θ` let
`Qplus h c = ∫₀¹ rootPlus h y c dy` and `Qminus h c = ∫₀¹ rootMinus h y c dy`. For `c > c0 h`
these are continuous and strictly monotone, differentiable with derivative
`∫₀¹ (∂_q h (y, root))⁻¹ dy`, and `Qminus h c < Qplus h c`. The minus branch follows from the plus
branch by the reflection `q ↦ -q`.

## Main declarations

* `PDEBase.HamiltonJacobi.Qplus`, `Qminus`.
* `PDEBase.HamiltonJacobi.Tonelli1.continuousOn_Qplus`, `strictMonoOn_Qplus`,
  `hasDerivAt_Qplus`, `integral_inv_deriv_rootPlus_pos`.
* `PDEBase.HamiltonJacobi.Tonelli1.Qminus_eq_neg_Qplus_reflect`, `continuousOn_Qminus`,
  `strictAntiOn_Qminus`, `hasDerivAt_Qminus`, `integral_inv_deriv_rootMinus_neg`,
  `Qminus_lt_Qplus`. -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace PDEBase.HamiltonJacobi

noncomputable section

/-- The mean over a period of the right root: `∫₀¹ rootPlus h y c dy`. -/
def Qplus (h : ℝ → ℝ → ℝ) (c : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, rootPlus h y c

/-- The mean over a period of the left root: `∫₀¹ rootMinus h y c dy`. -/
def Qminus (h : ℝ → ℝ → ℝ) (c : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, rootMinus h y c

namespace Tonelli1

variable {h : ℝ → ℝ → ℝ} {θ : ℝ} (hh : Tonelli1 h θ)

include hh

lemma minVal_lt_of_c0_lt {c : ℝ} (hc : c0 h < c) (y : ℝ) : minVal h y < c :=
  (hh.minVal_le_c0 y).trans_lt hc

lemma isOpen_good : IsOpen {z : ℝ × ℝ | minVal h z.1 < z.2} :=
  isOpen_lt (hh.continuous_minVal.comp continuous_fst) continuous_snd

lemma continuous_rootPlus_slice {c : ℝ} (hc : c0 h < c) :
    Continuous (fun y => rootPlus h y c) := by
  rw [continuous_iff_continuousAt]
  intro y
  have := hh.continuousAt_rootPlus (hh.minVal_lt_of_c0_lt hc y)
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => rootPlus h z.1 z.2) (f := fun y => (y, c))
    this (by fun_prop)

lemma continuous_deriv_rootPlus_slice {c : ℝ} (hc : c0 h < c) :
    Continuous (fun y => deriv (h y) (rootPlus h y c)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hy : minVal h y < c := hh.minVal_lt_of_c0_lt hc y
  have := hh.continuousOn_deriv_rootPlus.continuousAt
      (hh.isOpen_good.mem_nhds (show (y, c) ∈ {z : ℝ × ℝ | minVal h z.1 < z.2} from hy))
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => deriv (h z.1) (rootPlus h z.1 z.2))
    (f := fun y => (y, c)) this (by fun_prop)

lemma continuous_inv_deriv_rootPlus_slice {c : ℝ} (hc : c0 h < c) :
    Continuous (fun y => (deriv (h y) (rootPlus h y c))⁻¹) :=
  (hh.continuous_deriv_rootPlus_slice hc).inv₀
    (fun y => (hh.deriv_rootPlus_pos (hh.minVal_lt_of_c0_lt hc y)).ne')

/-- `Qplus h` is continuous on `(c0 h, ∞)`. -/
theorem continuousOn_Qplus : ContinuousOn (Qplus h) (Ioi (c0 h)) := by
  intro c1 hc1
  have hc1' : c0 h < c1 := hc1
  set c2 : ℝ := (c0 h + c1) / 2 with hc2
  have h2 : c0 h < c2 := by rw [hc2]; linarith
  have h21 : c2 < c1 := by rw [hc2]; linarith
  have hcont : Continuous (fun z : ℝ × ℝ => rootPlus h z.2 (max z.1 c2)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hz : minVal h z.2 < max z.1 c2 :=
      hh.minVal_lt_of_c0_lt (lt_max_of_lt_right h2) z.2
    have := hh.continuousAt_rootPlus hz
    exact ContinuousAt.comp (g := fun w : ℝ × ℝ => rootPlus h w.1 w.2)
      (f := fun z : ℝ × ℝ => (z.2, max z.1 c2)) this (by fun_prop)
  have hQ : Continuous (fun c => ∫ y in (0 : ℝ)..1, rootPlus h y (max c c2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun c y => rootPlus h y (max c c2)) hcont 0 1
  have hat : ContinuousAt (fun c => ∫ y in (0 : ℝ)..1, rootPlus h y (max c c2)) c1 :=
    hQ.continuousAt
  refine (ContinuousAt.congr hat ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds h21] with c hc
  have : max c c2 = c := max_eq_left (le_of_lt hc)
  simp [Qplus, this]

/-- The derivative of `Qplus h` in `c`, by differentiation under the integral. -/
theorem hasDerivAt_Qplus {c : ℝ} (hc : c0 h < c) :
    HasDerivAt (Qplus h) (∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y c))⁻¹) c := by
  set c2 : ℝ := (c0 h + c) / 2 with hc2
  have h2 : c0 h < c2 := by rw [hc2]; linarith
  have h21 : c2 < c := by rw [hc2]; linarith
  set s : Set ℝ := Ioo c2 (c + 1) with hs
  have hsn : s ∈ 𝓝 c := Ioo_mem_nhds h21 (by linarith)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc c2 (c + 1)) := isCompact_Icc.prod isCompact_Icc
  have hKsub : Icc (0 : ℝ) 1 ×ˢ Icc c2 (c + 1) ⊆ {z : ℝ × ℝ | minVal h z.1 < z.2} := by
    intro z hz
    exact hh.minVal_lt_of_c0_lt (lt_of_lt_of_le h2 hz.2.1) z.1
  have hcontK : ContinuousOn (fun z : ℝ × ℝ => (deriv (h z.1) (rootPlus h z.1 z.2))⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ Icc c2 (c + 1)) := by
    refine ContinuousOn.inv₀ (hh.continuousOn_deriv_rootPlus.mono hKsub) ?_
    intro z hz
    exact (hh.deriv_rootPlus_pos (hKsub hz)).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcontK
  have hmeas : ∀ x, c0 h < x → AEStronglyMeasurable (fun y => rootPlus h y x)
      (volume.restrict (Ι (0 : ℝ) 1)) := fun x hx =>
    (hh.continuous_rootPlus_slice hx).aestronglyMeasurable
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun c y => rootPlus h y c)
    (F' := fun c y => (deriv (h y) (rootPlus h y c))⁻¹) (x₀ := c) (s := s)
    (bound := fun _ => C) hsn
    (Filter.eventually_of_mem hsn (fun x hx => hmeas x (lt_trans h2 hx.1)))
    ((hh.continuous_rootPlus_slice hc).intervalIntegrable 0 1)
    (hh.continuous_inv_deriv_rootPlus_slice hc).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t ht x hx => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hC (t, x) ⟨⟨ht.1.le, ht.2⟩, ⟨hx.1.le, hx.2.le⟩⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ x hx =>
      hh.hasDerivAt_rootPlus (hh.minVal_lt_of_c0_lt (lt_trans h2 hx.1) t)))
  exact key.2

lemma integral_inv_deriv_rootPlus_pos {c : ℝ} (hc : c0 h < c) :
    0 < ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y c))⁻¹ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hh.continuous_inv_deriv_rootPlus_slice hc).intervalIntegrable 0 1)
    (fun y _ => inv_pos.2 (hh.deriv_rootPlus_pos (hh.minVal_lt_of_c0_lt hc y)))
    zero_lt_one

/-- `Qplus h` is strictly increasing on `(c0 h, ∞)`. -/
theorem strictMonoOn_Qplus : StrictMonoOn (Qplus h) (Ioi (c0 h)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) hh.continuousOn_Qplus ?_
  intro c hc
  rw [interior_Ioi] at hc
  rw [(hh.hasDerivAt_Qplus hc).deriv]
  exact hh.integral_inv_deriv_rootPlus_pos hc

lemma continuous_rootMinus_slice {c : ℝ} (hc : c0 h < c) :
    Continuous (fun y => rootMinus h y c) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hy : minVal h y < c := hh.minVal_lt_of_c0_lt hc y
  have :=
      hh.continuousOn_rootMinus.continuousAt
      (hh.isOpen_good.mem_nhds (show (y, c) ∈ {z : ℝ × ℝ | minVal h z.1 < z.2} from hy))
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => rootMinus h z.1 z.2) (f := fun y => (y, c))
    this (by fun_prop)

omit hh in
/-- `Qminus h` is minus `Qplus` of the reflected function. -/
theorem Qminus_eq_neg_Qplus_reflect (c : ℝ) :
    Qminus h c = -Qplus (fun y q => h y (-q)) c := by
  unfold Qminus Qplus rootMinus
  rw [← intervalIntegral.integral_neg]

omit hh in
lemma rootPlus_reflect_eq (y c : ℝ) :
    rootPlus (fun y q => h y (-q)) y c = -rootMinus h y c := by
  simp [rootMinus]

omit hh in
lemma deriv_reflect_rootPlus (y c : ℝ) :
    deriv ((fun y q => h y (-q)) y) (rootPlus (fun y q => h y (-q)) y c) =
      -deriv (h y) (rootMinus h y c) := by
  rw [rootPlus_reflect_eq]
  have := deriv_reflect (h := h) y (-rootMinus h y c)
  simpa using this

/-- `Qminus h` is continuous on `(c0 h, ∞)`. -/
theorem continuousOn_Qminus : ContinuousOn (Qminus h) (Ioi (c0 h)) := by
  have := hh.reflect.continuousOn_Qplus.neg
  rw [hh.c0_reflect] at this
  refine this.congr ?_
  intro c _
  simp [Qminus_eq_neg_Qplus_reflect (h := h)]

/-- `Qminus h` is strictly decreasing on `(c0 h, ∞)`. -/
theorem strictAntiOn_Qminus : StrictAntiOn (Qminus h) (Ioi (c0 h)) := by
  intro a ha b hb hab
  have hm := hh.reflect.strictMonoOn_Qplus
  rw [hh.c0_reflect] at hm
  rw [Qminus_eq_neg_Qplus_reflect (h := h), Qminus_eq_neg_Qplus_reflect (h := h)]
  exact neg_lt_neg (hm ha hb hab)

/-- The derivative of `Qminus h` in `c`. -/
theorem hasDerivAt_Qminus {c : ℝ} (hc : c0 h < c) :
    HasDerivAt (Qminus h) (∫ y in (0 : ℝ)..1, (deriv (h y) (rootMinus h y c))⁻¹) c := by
  have hc' : c0 (fun y q => h y (-q)) < c := by rwa [hh.c0_reflect]
  have := (hh.reflect.hasDerivAt_Qplus hc').neg
  have hfun : Qminus h = fun c => -Qplus (fun y q => h y (-q)) c := by
    funext c; exact Qminus_eq_neg_Qplus_reflect (h := h) c
  rw [hfun]
  convert this using 1
  simp only [deriv_reflect_rootPlus, inv_neg]
  rw [intervalIntegral.integral_neg, neg_neg]

lemma integral_inv_deriv_rootMinus_neg {c : ℝ} (hc : c0 h < c) :
    ∫ y in (0 : ℝ)..1, (deriv (h y) (rootMinus h y c))⁻¹ < 0 := by
  have hc' : c0 (fun y q => h y (-q)) < c := by rwa [hh.c0_reflect]
  have := hh.reflect.integral_inv_deriv_rootPlus_pos hc'
  simp only [deriv_reflect_rootPlus, inv_neg] at this
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- For `c > c0 h`, the mean of the left root is strictly less than that of the right root. -/
theorem Qminus_lt_Qplus {c : ℝ} (hc : c0 h < c) : Qminus h c < Qplus h c := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hh.continuous_rootMinus_slice hc).continuousOn
    (hh.continuous_rootPlus_slice hc).continuousOn
    (fun y _ => (hh.rootMinus_le_rootPlus (hh.minVal_lt_of_c0_lt hc y).le)) ⟨0, by simp, ?_⟩
  have hy := hh.minVal_lt_of_c0_lt hc 0
  exact (hh.rootMinus_lt_minPt hy).trans (hh.minPt_lt_rootPlus hy)

end Tonelli1

end

end PDEBase.HamiltonJacobi
