/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.ItoIsometry

/-! # The inverse distance of a Brownian motion to the origin is integrable in time

Groundwork for Øksendal, *Stochastic Differential Equations*, Example 4.2.2 (the Bessel process).
For an `n`-dimensional pre-Brownian motion `B` started at `0`, with `n ≥ 2`,
`E ∫_0^t |B_s|⁻¹ ds < ∞`, and so, almost surely, `∫_0^t |B_s|⁻¹ ds < ∞` for every `t`. This is
what makes the drift `(n - 1) / (2R)` of the Bessel process `R = |B|` integrable in time. The
integrals are lower integrals in `ℝ≥0∞`, where `0⁻¹ = ∞`.

## Main results

* `AnalysisBase.Stochastic.lintegral_inv_enorm_rpow_half_gaussianReal_lt_top`:
  `E|Z|^{-1/2} < ∞` for a standard normal `Z`.
* `AnalysisBase.Stochastic.lintegral_inv_enorm_rpow_half_gaussianReal`: scaling,
  `E|X|^{-1/2} = s^{-1/4} E|Z|^{-1/2}` for `X` normal with mean `0` and variance `s`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.lintegral_enorm_inv_le`:
  `E|B_s|⁻¹ ≤ (s^{-1/4} E|Z|^{-1/2})²`.
* `AnalysisBase.Stochastic.lintegral_lintegral_enorm_inv_lt_top`: `E ∫_0^t |B_s|⁻¹ ds < ∞`.
* `AnalysisBase.Stochastic.ae_forall_lintegral_enorm_inv_lt_top`: almost surely,
  `∫_0^t |B_s|⁻¹ ds < ∞` for every `t`.

## Method

For any two coordinates, `|x_i| |x_j| ≤ |x|²`, so `|B_s|⁻¹ ≤ |B_s^i|^{-1/2} |B_s^j|^{-1/2}`. For
`i ≠ j` (the coordinates `0` and `1`, which exist since `n ≥ 2`) the two factors are independent,
and each coordinate has law `N(0, s)`, so the expectation of the right side is
`(E|B_s^i|^{-1/2})² = s^{-1/2} (E|Z|^{-1/2})²`, scaling `N(0, s)` from `N(0, 1)`. The constant is
finite because `|z|^{-1/2} e^{-z²/2}` is integrable on `ℝ`, and `s^{-1/2}` is integrable on
`[0, t]`. Tonelli's theorem exchanges the two integrals. The first statement at the times
`t = 0, 1, 2, …` gives the second, since the time integral grows with `t`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- For any two coordinates of a point of `ℝⁿ`, `|x|⁻¹ ≤ |x_i|^{-1/2} |x_j|^{-1/2}` in `ℝ≥0∞`
(where `0⁻¹ = ∞`), since `|x_i| |x_j| ≤ |x|²`. -/
private lemma enorm_inv_le_inv_rpow_mul_inv_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    (‖x‖ₑ)⁻¹ ≤ (‖x i‖ₑ ^ (1 / 2 : ℝ))⁻¹ * (‖x j‖ₑ ^ (1 / 2 : ℝ))⁻¹ := by
  have hi : ‖x i‖ₑ ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top
  have hj : ‖x j‖ₑ ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top
  rw [← ENNReal.mul_inv (Or.inr hj) (Or.inl hi)]
  refine ENNReal.inv_le_inv.2 ?_
  calc ‖x i‖ₑ ^ (1 / 2 : ℝ) * ‖x j‖ₑ ^ (1 / 2 : ℝ)
      ≤ ‖x‖ₑ ^ (1 / 2 : ℝ) * ‖x‖ₑ ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (PiLp.enorm_apply_le x i) (by norm_num))
          (ENNReal.rpow_le_rpow (PiLp.enorm_apply_le x j) (by norm_num))
    _ = ‖x‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num

/-- `|z|^{-1/2} e^{-z²/2}` is integrable on `ℝ`. -/
private lemma integrable_abs_rpow_neg_half_mul_exp :
    Integrable (fun w : ℝ ↦ |w| ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * w ^ 2)) := by
  have hpos : IntegrableOn
      (fun w : ℝ ↦ |w| ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * w ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := -(1 / 2)) (by norm_num)
      (by norm_num)).congr_fun
      (fun w hw ↦ by simp only [abs_of_pos (Set.mem_Ioi.1 hw)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, abs_neg, neg_sq, Set.neg_preimage, Set.neg_Iio] using hpos

/-- **`E|Z|^{-1/2}` is finite** for a standard normal `Z`: `∫ |z|^{-1/2} dN(0, 1)(z) < ∞`, as a
lower integral in `ℝ≥0∞`. -/
theorem lintegral_inv_enorm_rpow_half_gaussianReal_lt_top :
    ∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1) < ∞ := by
  have hφ : Measurable fun x : ℝ ↦ (‖x‖ₑ ^ (1 / 2 : ℝ))⁻¹ := (measurable_enorm.pow_const _).inv
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hφ]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    integrable_abs_rpow_neg_half_mul_exp.lintegral_lt_top
  have h0 : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  filter_upwards [h0] with w hw
  have hw0 : 0 < |w| := abs_pos.2 hw
  have hpdf : gaussianPDFReal 0 1 w ≤ Real.exp (-(1 / 2) * w ^ 2) := by
    have h1 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      have := Real.pi_gt_three
      push_cast
      linarith
    have h2 : -(w - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -(1 / 2) * w ^ 2 := by
      push_cast
      ring
    rw [gaussianPDFReal, h2]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) h1
  simp only [Pi.mul_apply, gaussianPDF]
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hw0,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw0 _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 w)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg (abs_nonneg w), mul_comm (gaussianPDFReal 0 1 w)]
  exact mul_le_mul_of_nonneg_left hpdf (Real.rpow_nonneg (abs_nonneg w) _)

/-- **Scaling of `E|X|^{-1/2}`**: for `X` normal with mean `0` and variance `s`,
`E|X|^{-1/2} = s^{-1/4} E|Z|^{-1/2}` with `Z` standard normal, as lower integrals in `ℝ≥0∞`.
Here `s^{-1/4}` is written `(|√s|^{1/2})⁻¹`, which is `∞` at `s = 0`. -/
theorem lintegral_inv_enorm_rpow_half_gaussianReal (s : ℝ≥0) :
    ∫⁻ x, (‖x‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 s) =
      (‖√(s : ℝ)‖ₑ ^ (1 / 2 : ℝ))⁻¹ * ∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1) := by
  have hφ : Measurable fun x : ℝ ↦ (‖x‖ₑ ^ (1 / 2 : ℝ))⁻¹ := (measurable_enorm.pow_const _).inv
  have hmap : (gaussianReal 0 1).map (fun w ↦ √(s : ℝ) * w) = gaussianReal 0 s := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt s.coe_nonneg]
  rw [← hmap, lintegral_map hφ (by fun_prop), ← lintegral_const_mul _ hφ]
  refine lintegral_congr fun w ↦ ?_
  have ha : ‖√(s : ℝ)‖ₑ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top
  have hb : ‖w‖ₑ ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top
  simp only [enorm_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.mul_inv (Or.inr hb) (Or.inl ha)]

/-- **`E|B_s|⁻¹` is of order `s^{-1/2}`**: for an `n`-dimensional pre-Brownian motion `B` started
at `0`, with `n ≥ 2`, `E|B_s|⁻¹ ≤ (s^{-1/4} E|Z|^{-1/2})²` with `Z` standard normal, as lower
integrals in `ℝ≥0∞`. -/
theorem IsPreBrownianMotion.lintegral_enorm_inv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} (hn : 2 ≤ n)
    (hB : IsPreBrownianMotion B 0 P) (s : ℝ≥0) :
    ∫⁻ ω, (‖B s ω‖ₑ)⁻¹ ∂P ≤ ((‖√(s : ℝ)‖ₑ ^ (1 / 2 : ℝ))⁻¹ *
      ∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1)) ^ 2 := by
  have hφ : Measurable fun x : ℝ ↦ (‖x‖ₑ ^ (1 / 2 : ℝ))⁻¹ := (measurable_enorm.pow_const _).inv
  have hlaw : ∀ k, HasLaw (fun ω ↦ B s ω k) (gaussianReal 0 s) P := fun k ↦ by
    simpa using (hB.isPreBrownianReal_coord k).hasLaw_eval s
  have hfactor : ∀ k, ∫⁻ ω, (‖B s ω k‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂P =
      (‖√(s : ℝ)‖ₑ ^ (1 / 2 : ℝ))⁻¹ * ∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1) := by
    intro k
    rw [← lintegral_inv_enorm_rpow_half_gaussianReal]
    exact (hlaw k).lintegral_comp hφ.aemeasurable
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hind : IndepFun (fun ω ↦ (‖B s ω ⟨0, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹)
      (fun ω ↦ (‖B s ω ⟨1, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹) P :=
    (hB.iIndepFun_coord.indepFun hij).comp (hφ.comp (measurable_pi_apply s))
      (hφ.comp (measurable_pi_apply s))
  calc ∫⁻ ω, (‖B s ω‖ₑ)⁻¹ ∂P
      ≤ ∫⁻ ω, (‖B s ω ⟨0, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹ *
          (‖B s ω ⟨1, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂P :=
        lintegral_mono fun ω ↦ enorm_inv_le_inv_rpow_mul_inv_rpow (B s ω) _ _
    _ = (∫⁻ ω, (‖B s ω ⟨0, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂P) *
          ∫⁻ ω, (‖B s ω ⟨1, by omega⟩‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂P :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
          (hφ.comp_aemeasurable (hlaw _).aemeasurable)
          (hφ.comp_aemeasurable (hlaw _).aemeasurable) hind
    _ = _ := by rw [hfactor, hfactor, sq]

/-- `((|√x|^{1/2})⁻¹)² = x^{-1/2}` for `x > 0`, in `ℝ≥0∞`. -/
private lemma inv_enorm_sqrt_rpow_half_sq {x : ℝ} (hx : 0 < x) :
    ((‖√x‖ₑ ^ (1 / 2 : ℝ))⁻¹) ^ 2 = ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) := by
  have h1 : 0 < √x := Real.sqrt_pos.2 hx
  have h2 : 0 < √x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h1 _
  rw [Real.enorm_eq_ofReal h1.le, ENNReal.ofReal_rpow_of_pos h1,
    ← ENNReal.ofReal_inv_of_pos h2, ← ENNReal.ofReal_pow (inv_nonneg.2 h2.le)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hx.le]
  norm_num

/-- A lower integral against `timeVolume 0 t` is the lower integral over `[0, t]` in `ℝ`. -/
private lemma lintegral_timeVolume_zero_eq (t : ℝ≥0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s, g s ∂(timeVolume 0 t) = ∫⁻ x in Set.Icc (0 : ℝ) t, g x := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hind : (fun s : ℝ≥0 ↦ (Set.Icc (0 : ℝ≥0) t).indicator (fun s : ℝ≥0 ↦ g s) s) =
      fun s : ℝ≥0 ↦ (Set.Icc (0 : ℝ) t).indicator g s := by
    funext s
    by_cases hs : s ≤ t
    · rw [Set.indicator_of_mem (by exact ⟨zero_le, hs⟩),
        Set.indicator_of_mem (by exact ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)]
    · rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Icc (0 : ℝ≥0) t) ↦ hs h.2),
        Set.indicator_of_notMem
          (fun (h : (s : ℝ) ∈ Set.Icc (0 : ℝ) t) ↦ hs (NNReal.coe_le_coe.1 h.2))]
  rw [timeVolume, ← lintegral_indicator measurableSet_Icc, hind,
    ← he.lintegral_map (fun x ↦ (Set.Icc (0 : ℝ) t).indicator g x), he.map_comap,
    NNReal.range_coe, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 Set.Icc_subset_Ici_self]

/-- **`E ∫_0^t |B_s|⁻¹ ds < ∞`** (groundwork for Øksendal, Example 4.2.2): for an `n`-dimensional
pre-Brownian motion `B` started at `0`, with `n ≥ 2` and jointly measurable in `(s, ω)`, the
expected time integral of `|B_s|⁻¹` over `[0, t]` is finite, as a lower integral in `ℝ≥0∞`, where
`0⁻¹ = ∞`. -/
theorem lintegral_lintegral_enorm_inv_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} (hn : 2 ≤ n)
    (hB : IsPreBrownianMotion B 0 P) (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) ∂P < ∞ := by
  have := hB.isProbabilityMeasure
  have hc : ∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1) < ∞ :=
    lintegral_inv_enorm_rpow_half_gaussianReal_lt_top
  have hmeas : Measurable (Function.uncurry fun ω s ↦ (‖B s ω‖ₑ)⁻¹) :=
    (hBm.comp measurable_swap).enorm.inv
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 t) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
  have htr := lintegral_timeVolume_zero_eq t fun x ↦ ∫⁻ ω, (‖B x.toNNReal ω‖ₑ)⁻¹ ∂P
  simp only [Real.toNNReal_coe] at htr
  rw [lintegral_lintegral_swap hmeas.aemeasurable, htr,
    setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume)).symm]
  calc ∫⁻ x in Set.Ioc (0 : ℝ) t, ∫⁻ ω, (‖B x.toNNReal ω‖ₑ)⁻¹ ∂P
      ≤ ∫⁻ x in Set.Ioc (0 : ℝ) t, (∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1)) ^ 2 *
          ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
        refine (hB.lintegral_enorm_inv_le hn x.toNNReal).trans_eq ?_
        rw [Real.coe_toNNReal x hx.1.le, mul_pow, inv_enorm_sqrt_rpow_half_sq hx.1]
        exact mul_comm _ _
    _ = (∫⁻ w, (‖w‖ₑ ^ (1 / 2 : ℝ))⁻¹ ∂(gaussianReal 0 1)) ^ 2 *
          ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc.ne)
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hc) hint.lintegral_lt_top

/-- **Almost surely `∫_0^t |B_s|⁻¹ ds < ∞` for every `t`** (groundwork for Øksendal,
Example 4.2.2): for an `n`-dimensional pre-Brownian motion `B` started at `0`, with `n ≥ 2` and
jointly measurable in `(s, ω)`, almost every path has a finite time integral of `|B_s|⁻¹` over
every interval `[0, t]`. -/
theorem ae_forall_lintegral_enorm_inv_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} (hn : 2 ≤ n)
    (hB : IsPreBrownianMotion B 0 P) (hBm : Measurable (Function.uncurry B)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) < ∞ := by
  have hmeas : Measurable fun p : Ω × ℝ≥0 ↦ (‖B p.2 p.1‖ₑ)⁻¹ :=
    (hBm.comp measurable_swap).enorm.inv
  have h : ∀ N : ℕ, ∀ᵐ ω ∂P, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 N) < ∞ := fun N ↦
    ae_lt_top' (hmeas.lintegral_prod_right' (ν := timeVolume 0 N)).aemeasurable
      (lintegral_lintegral_enorm_inv_lt_top hn hB hBm N).ne
  filter_upwards [ae_all_iff.2 h] with ω hω t
  exact lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono
    (Set.Icc_subset_Icc le_rfl (Nat.le_ceil t)) le_rfl) le_rfl) (hω ⌈t⌉₊)

end AnalysisBase.Stochastic
