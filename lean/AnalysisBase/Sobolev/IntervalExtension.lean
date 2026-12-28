/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative
import AnalysisBase.Lp.Young
import AnalysisBase.Sobolev.LineMollification

/-!
# Sobolev Extension, Cutoff Products, and Smooth Density on Bounded Intervals

This module formalizes the one-dimensional Sobolev extension, cutoff product rule, and smooth
density results on a bounded open interval `(a, b)` with `a < b`, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Section 8.2:

* `AnalysisBase.Sobolev.interval_sobolev_cutoff_product` (Lemma 8.3, p. 210, on `(a, b)`):
  multiplying `u ∈ W^{1,p}(a, b)` by a `C¹` function `η : ℝ → ℝ` preserves membership in
  `W^{1,p}(a, b)` with weak derivative `η' u + η u'`.
* `AnalysisBase.Sobolev.interval_sobolev_extension_reflection` (Theorem 8.6, explicit reflection
  construction and linearity, p. 209): for any `C¹` compactly supported cutoff `η` supported in
  `(2a - b, 2b - a)` with `η = 1` on `[a, b]`, the explicit reflection-and-cutoff formulas define a
  valid `W^{1,p}(ℝ)` extension of `(u, g)` and depend linearly on `(u, g)`.
* `AnalysisBase.Sobolev.interval_sobolev_extension` (Theorem 8.6, p. 209, on `(a, b)`):
  for every interval length `L > 0`, there is a constant `C > 0` depending only on `L = b - a` such
  that every `(u, g)` in `W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`) extends to `(U, G)` in `W^{1,p}(ℝ)` with
  `‖U‖_{L^p(ℝ)} ≤ C ‖u‖_{L^p(a,b)}` and `‖U‖_{W^{1,p}(ℝ)} ≤ C ‖u‖_{W^{1,p}(a,b)}`.
* `AnalysisBase.Sobolev.interval_sobolev_density` (Theorem 8.7, p. 211): for `1 ≤ p < ∞` and
  `(u, g)` in `W^{1,p}(a, b)`, there is a sequence of compactly supported `C^∞` functions on `ℝ`
  whose restrictions to `(a, b)` converge to `(u, g)` in `W^{1,p}(a, b)`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Convolution Pointwise

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Bounded continuous multipliers and basic interval integral helpers -/

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma memLp_mul_continuousOn_Ioo {a b : ℝ} {p : ℝ≥0∞} {u η : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hη : ContinuousOn η (Icc a b)) :
    MemLp (fun x => η x * u x) p (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Ioo a b)) :=
    (hη.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine hu.of_le_mul (c := C) (hη_meas.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

private lemma integrable_mul_continuousOn_Ioo {a b : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo a b))) (hφ : ContinuousOn φ (Icc a b)) :
    Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) ∧
      IntervalIntegrable (fun x => w x * φ x) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)) :=
    (hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have h_int : Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) := by
    refine Integrable.mono' (hw.norm.mul_const C) (hw.1.mul hφ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  exact ⟨h_int, (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h_int⟩

private lemma integrable_mul_of_continuous_hasCompactSupport {u φ : ℝ → ℝ}
    (hu : Integrable u volume) (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) volume := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφ_supp
  refine Integrable.mono' (hu.norm.mul_const C)
    (hu.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards with x; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

private lemma memLp_mul_of_continuous_hasCompactSupport {p : ℝ≥0∞} {u ζ : ℝ → ℝ}
    (hu : MemLp u p volume) (hζ : Continuous ζ) (hζ_supp : HasCompactSupport ζ) :
    MemLp (fun x => ζ x * u x) p volume := by
  obtain ⟨C, hC⟩ := hζ.bounded_above_of_compact_support hζ_supp
  refine hu.of_le_mul (c := C) (hζ.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with x; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private lemma eLpNorm_mul_le_of_norm_le {p : ℝ≥0∞} {ζ f : ℝ → ℝ} {K : ℝ}
    (hζ : AEStronglyMeasurable ζ volume) (hf : MemLp f p volume) (hK : ∀ x, ‖ζ x‖ ≤ K) :
    eLpNorm (fun x => ζ x * f x) p volume ≤ ENNReal.ofReal K * eLpNorm f p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := K) (hζ.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      change ‖ζ x * f x‖ ≤ K * ‖f x‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)) p

/-! ### Lemma 8.3: Product with a `C¹` function on `(a, b)` -/

/-- **Lemma 8.3 (Brezis, p. 210)** on a bounded interval `(a, b)`: multiplying a function
`u ∈ W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`) by a `C¹` function `η : ℝ → ℝ` keeps `η u` in `W^{1,p}(a, b)`
with weak derivative `η' u + η u'`. -/
theorem interval_sobolev_cutoff_product {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g η : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hη : ContDiff ℝ 1 η) :
    MemLp (fun x => η x * u x) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => deriv η x * u x + η x * g x) p (volume.restrict (Set.Ioo a b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, (η x * u x) * deriv φ x =
        -∫ x in a..b, (deriv η x * u x + η x * g x) * φ x := by
  have hη_cont : Continuous η := hη.continuous
  have hdη_cont : Continuous (deriv η) := hη.continuous_deriv le_rfl
  refine ⟨memLp_mul_continuousOn_Ioo hu hη_cont.continuousOn,
    (memLp_mul_continuousOn_Ioo hu hdη_cont.continuousOn).add
      (memLp_mul_continuousOn_Ioo hg hη_cont.continuousOn), ?_⟩
  intro φ hφ hφ_supp hφ_sub
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hu_int : Integrable u (volume.restrict (Ioo a b)) := hu.integrable hp
  have hg_int : Integrable g (volume.restrict (Ioo a b)) := hg.integrable hp
  let ψ : ℝ → ℝ := fun x => η x * φ x
  have h_test := hweak ψ (hη.mul hφ) hφ_supp.mul_left (tsupport_mul_subset_right.trans hφ_sub)
  have hψ_deriv : ∀ x, deriv ψ x = deriv η x * φ x + η x * deriv φ x := fun x =>
    deriv_mul (hη.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)
  have hφ_cont : Continuous φ := hφ.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have h_int1 := (integrable_mul_continuousOn_Ioo hab.le hu_int
    (φ := fun x => deriv η x * φ x) (hdη_cont.mul hφ_cont).continuousOn).2
  have h_int2 := (integrable_mul_continuousOn_Ioo hab.le hu_int
    (φ := fun x => η x * deriv φ x) (hη_cont.mul hdφ_cont).continuousOn).2
  have h_int3 := (integrable_mul_continuousOn_Ioo hab.le hg_int
    (φ := ψ) (hη_cont.mul hφ_cont).continuousOn).2
  have h_lhs : (∫ x in a..b, u x * deriv ψ x) =
      (∫ x in a..b, u x * (deriv η x * φ x)) + ∫ x in a..b, u x * (η x * deriv φ x) := by
    have heq : (∫ x in a..b, u x * deriv ψ x) =
        ∫ x in a..b, (u x * (deriv η x * φ x) + u x * (η x * deriv φ x)) := by
      congr 1; ext x; rw [hψ_deriv x]; ring
    rw [heq, intervalIntegral.integral_add h_int1 h_int2]
  have h_rhs : (∫ x in a..b, (deriv η x * u x + η x * g x) * φ x) =
      (∫ x in a..b, u x * (deriv η x * φ x)) + ∫ x in a..b, g x * ψ x := by
    have heq : (∫ x in a..b, (deriv η x * u x + η x * g x) * φ x) =
        ∫ x in a..b, (u x * (deriv η x * φ x) + g x * ψ x) := by
      congr 1; ext x; dsimp [ψ]; ring
    rw [heq, intervalIntegral.integral_add h_int1 h_int3]
  have h_goal_lhs : (∫ x in a..b, (η x * u x) * deriv φ x) =
      ∫ x in a..b, u x * (η x * deriv φ x) := by congr 1; ext x; ring
  linarith

/-! ### Integration by parts against test functions vanishing at the endpoints -/

private lemma ibp_of_endpoint_zero_Ioo {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : Integrable u (volume.restrict (Ioo a b)))
    (hg : Integrable g (volume.restrict (Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    ∫ x in a..b, u x * deriv ψ x = -∫ x in a..b, g x * ψ x := by
  obtain ⟨U, hU_ac, -, hu_ae, hU_deriv, -⟩ := exists_ac_rep_of_weakDeriv_Ioo hab hu hg hweak
  have hibp := hU_ac.integral_mul_deriv_eq_deriv_mul hψ.contDiffOn.absolutelyContinuousOnInterval
  rw [hψa, hψb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : (∫ x in a..b, u x * deriv ψ x) = ∫ x in a..b, U x * deriv ψ x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    refine integral_congr_ae ?_; filter_upwards [hu_ae] with x hx; rw [hx]
  have hrhs : (∫ x in a..b, g x * ψ x) = ∫ x in a..b, deriv U x * ψ x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hU_deriv, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [(hx (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx_mem)).deriv]
  rw [hlhs, hrhs, hibp]

/-! ### Theorem 8.6: Reflection Extension Operator and Bounds -/

private def reflFun (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)

private def reflDeriv (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then -g (2 * a - x) else if x ≤ b then g x else -g (2 * b - x)

private def threeFoldSum (a b : ℝ) (s₁ s₃ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  s₁ * (Ioo a b).indicator u (2 * a - x) + (Ioo a b).indicator u x +
    s₃ * (Ioo a b).indicator u (2 * b - x)

private lemma ae_not_mem_pair (a b : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ a ∧ x ≠ b := by
  have ha : ∀ᵐ x : ℝ ∂volume, x ≠ a := by rw [ae_iff]; simp
  have hb : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
  filter_upwards [ha, hb] with x hxa hxb using ⟨hxa, hxb⟩

private lemma mul_reflFun_ae_eq_threeFoldSum {a b : ℝ} (hab : a < b) {ζ u : ℝ → ℝ}
    (hζ : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → ζ x = 0) :
    (fun x => ζ x * reflFun a b u x) =ᵐ[volume] fun x => ζ x * threeFoldSum a b 1 1 u x := by
  filter_upwards [ae_not_mem_pair a b] with x ⟨hxa, hxb⟩
  by_cases hx_in : x ∈ Ioo (2 * a - b) (2 * b - a)
  · congr 1; dsimp [reflFun, threeFoldSum]; split_ifs with h1 h2
    · simp [show 2 * a - x ∈ Ioo a b from ⟨by linarith [h1], by linarith [hx_in.1]⟩,
        show x ∉ Ioo a b from fun h => lt_irrefl x (h1.trans h.1),
        show 2 * b - x ∉ Ioo a b from fun h => by linarith [h.2, h1, hab]]
    · have hax : a < x := lt_of_le_of_ne (not_lt.mp h1) hxa.symm
      have hxb' : x < b := lt_of_le_of_ne h2 hxb
      simp [show 2 * a - x ∉ Ioo a b from fun h => by linarith [h.1, hax],
        show x ∈ Ioo a b from ⟨hax, hxb'⟩,
        show 2 * b - x ∉ Ioo a b from fun h => by linarith [h.2, hxb']]
    · have hbx : b < x := not_le.mp h2
      simp [show 2 * a - x ∉ Ioo a b from fun h => by linarith [h.1, hbx, hab],
        show x ∉ Ioo a b from fun h => lt_irrefl b (hbx.trans h.2),
        show 2 * b - x ∈ Ioo a b from ⟨by linarith [hx_in.2], by linarith [hbx]⟩]
  · simp [hζ x hx_in]

private lemma mul_reflDeriv_ae_eq_threeFoldSum {a b : ℝ} (hab : a < b) {ζ g : ℝ → ℝ}
    (hζ : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → ζ x = 0) :
    (fun x => ζ x * reflDeriv a b g x) =ᵐ[volume]
      fun x => ζ x * threeFoldSum a b (-1) (-1) g x := by
  filter_upwards [ae_not_mem_pair a b] with x ⟨hxa, hxb⟩
  by_cases hx_in : x ∈ Ioo (2 * a - b) (2 * b - a)
  · congr 1; dsimp [reflDeriv, threeFoldSum]; split_ifs with h1 h2
    · simp [show 2 * a - x ∈ Ioo a b from ⟨by linarith [h1], by linarith [hx_in.1]⟩,
        show x ∉ Ioo a b from fun h => lt_irrefl x (h1.trans h.1),
        show 2 * b - x ∉ Ioo a b from fun h => by linarith [h.2, h1, hab]]
    · have hax : a < x := lt_of_le_of_ne (not_lt.mp h1) hxa.symm
      have hxb' : x < b := lt_of_le_of_ne h2 hxb
      simp [show 2 * a - x ∉ Ioo a b from fun h => by linarith [h.1, hax],
        show x ∈ Ioo a b from ⟨hax, hxb'⟩,
        show 2 * b - x ∉ Ioo a b from fun h => by linarith [h.2, hxb']]
    · have hbx : b < x := not_le.mp h2
      simp [show 2 * a - x ∉ Ioo a b from fun h => by linarith [h.1, hbx, hab],
        show x ∉ Ioo a b from fun h => lt_irrefl b (hbx.trans h.2),
        show 2 * b - x ∈ Ioo a b from ⟨by linarith [hx_in.2], by linarith [hbx]⟩]
  · simp [hζ x hx_in]

private lemma memLp_and_eLpNorm_reflIndicator {a b : ℝ} {p : ℝ≥0∞} (c s : ℝ) (hs : |s| ≤ 1)
    {u : ℝ → ℝ} (hu : MemLp u p (volume.restrict (Ioo a b))) :
    MemLp (fun x => s * (Ioo a b).indicator u (c - x)) p volume ∧
      eLpNorm (fun x => s * (Ioo a b).indicator u (c - x)) p volume ≤
        eLpNorm u p (volume.restrict (Ioo a b)) := by
  have hu_ind : MemLp ((Ioo a b).indicator u) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hu
  have h_norm_ind : eLpNorm ((Ioo a b).indicator u) p volume =
      eLpNorm u p (volume.restrict (Ioo a b)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
  have hmp := volume.measurePreserving_sub_left c
  have hu_raw : MemLp (((Ioo a b).indicator u) ∘ (fun x => c - x)) p volume :=
    hu_ind.comp_measurePreserving hmp
  have h_norm_raw :
      eLpNorm (((Ioo a b).indicator u) ∘ (fun x => c - x)) p volume =
        eLpNorm u p (volume.restrict (Ioo a b)) :=
    (eLpNorm_comp_measurePreserving hu_ind.aestronglyMeasurable hmp).trans h_norm_ind
  refine ⟨hu_raw.const_mul s, ?_⟩
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1) (hu_raw.const_mul s).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      change ‖s * (Ioo a b).indicator u (c - x)‖ ≤
        1 * ‖(((Ioo a b).indicator u) ∘ (fun t => c - t)) x‖
      rw [norm_mul, Real.norm_eq_abs, Function.comp_apply]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)) p
  simpa [h_norm_raw] using hle

private lemma memLp_and_eLpNorm_threeFoldSum {a b : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s₁ s₃ : ℝ) (hs₁ : |s₁| ≤ 1) (hs₃ : |s₃| ≤ 1) {u : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Ioo a b))) :
    MemLp (threeFoldSum a b s₁ s₃ u) p volume ∧
      eLpNorm (threeFoldSum a b s₁ s₃ u) p volume ≤
        3 * eLpNorm u p (volume.restrict (Ioo a b)) := by
  have hu_ind : MemLp ((Ioo a b).indicator u) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hu
  have h_norm_ind : eLpNorm ((Ioo a b).indicator u) p volume =
      eLpNorm u p (volume.restrict (Ioo a b)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
  obtain ⟨hu1, h_norm1⟩ := memLp_and_eLpNorm_reflIndicator (2 * a) s₁ hs₁ hu
  obtain ⟨hu3, h_norm3⟩ := memLp_and_eLpNorm_reflIndicator (2 * b) s₃ hs₃ hu
  refine ⟨(hu1.add hu_ind).add hu3, ?_⟩
  calc
    eLpNorm (threeFoldSum a b s₁ s₃ u) p volume
        ≤ eLpNorm (fun x => s₁ * (Ioo a b).indicator u (2 * a - x) +
            (Ioo a b).indicator u x) p volume +
          eLpNorm (fun x => s₃ * (Ioo a b).indicator u (2 * b - x)) p volume :=
          eLpNorm_add_le hp
    _ ≤ (eLpNorm (fun x => s₁ * (Ioo a b).indicator u (2 * a - x)) p volume +
          eLpNorm ((Ioo a b).indicator u) p volume) +
          eLpNorm (fun x => s₃ * (Ioo a b).indicator u (2 * b - x)) p volume := by
          gcongr; exact eLpNorm_add_le hp
    _ ≤ (eLpNorm u p (volume.restrict (Ioo a b)) +
          eLpNorm u p (volume.restrict (Ioo a b))) +
          eLpNorm u p (volume.restrict (Ioo a b)) := by rw [h_norm_ind]; gcongr
    _ = 3 * eLpNorm u p (volume.restrict (Ioo a b)) := by ring

private lemma integral_reflIndicator_mul {a b : ℝ} (c s : ℝ) {u χ : ℝ → ℝ}
    (hu : Integrable u (volume.restrict (Ioo a b)))
    (hχ : Continuous χ) (hχ_supp : HasCompactSupport χ) :
    Integrable (fun x => s * (Ioo a b).indicator u (c - x) * χ x) volume ∧
      (∫ x, s * (Ioo a b).indicator u (c - x) * χ x ∂volume) =
        ∫ y in Ioo a b, u y * (s * χ (c - y)) := by
  have hu_ind : Integrable ((Ioo a b).indicator u) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hu
  have hu_refl : Integrable (fun x => s * (Ioo a b).indicator u (c - x)) volume :=
    ((volume.measurePreserving_sub_left c).integrable_comp_of_integrable hu_ind).const_mul s
  refine ⟨integrable_mul_of_continuous_hasCompactSupport hu_refl hχ hχ_supp, ?_⟩
  rw [← integral_sub_left_eq_self (fun x => s * (Ioo a b).indicator u (c - x) * χ x) volume c,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [sub_sub_cancel]
  by_cases hy : y ∈ Ioo a b <;> simp [hy, mul_comm, mul_left_comm, mul_assoc]

private lemma integral_threeFoldSum_mul {a b : ℝ} (hab : a ≤ b) (s₁ s₃ : ℝ) {u χ : ℝ → ℝ}
    (hu : Integrable u (volume.restrict (Ioo a b)))
    (hχ : Continuous χ) (hχ_supp : HasCompactSupport χ) :
    ∫ x, threeFoldSum a b s₁ s₃ u x * χ x ∂volume =
      ∫ y in a..b, u y * (s₁ * χ (2 * a - y) + χ y + s₃ * χ (2 * b - y)) := by
  have hu_ind : Integrable ((Ioo a b).indicator u) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hu
  have h_int_mid : Integrable (fun x => (Ioo a b).indicator u x * χ x) volume :=
    integrable_mul_of_continuous_hasCompactSupport hu_ind hχ hχ_supp
  obtain ⟨h_int_left, h1⟩ := integral_reflIndicator_mul (2 * a) s₁ hu hχ hχ_supp
  obtain ⟨h_int_right, h3⟩ := integral_reflIndicator_mul (2 * b) s₃ hu hχ hχ_supp
  have h2 : (∫ x, (Ioo a b).indicator u x * χ x ∂volume) = ∫ y in Ioo a b, u y * χ y := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioo a b <;> simp [hy]
  have h_int_12 : Integrable (fun x =>
      s₁ * (Ioo a b).indicator u (2 * a - x) * χ x +
      (Ioo a b).indicator u x * χ x) volume := h_int_left.add h_int_mid
  have h_decomp : (∫ x, threeFoldSum a b s₁ s₃ u x * χ x ∂volume) =
      ((∫ x, s₁ * (Ioo a b).indicator u (2 * a - x) * χ x ∂volume) +
       (∫ x, (Ioo a b).indicator u x * χ x ∂volume)) +
      (∫ x, s₃ * (Ioo a b).indicator u (2 * b - x) * χ x ∂volume) := by
    have h_eq : (∫ x, threeFoldSum a b s₁ s₃ u x * χ x ∂volume) =
        ∫ x, ((s₁ * (Ioo a b).indicator u (2 * a - x) * χ x +
          (Ioo a b).indicator u x * χ x) +
          s₃ * (Ioo a b).indicator u (2 * b - x) * χ x) ∂volume := by
      congr 1; ext x; dsimp [threeFoldSum]; ring
    rw [h_eq, integral_add h_int_12 h_int_right, integral_add h_int_left h_int_mid]
  rw [h_decomp, h1, h2, h3]
  have hi1 := (integrable_mul_continuousOn_Ioo hab hu (φ := fun y => s₁ * χ (2 * a - y))
    (continuous_const.mul (hχ.comp (continuous_const.sub continuous_id))).continuousOn).1
  have hi2 := (integrable_mul_continuousOn_Ioo hab hu (φ := χ) hχ.continuousOn).1
  have hi3 := (integrable_mul_continuousOn_Ioo hab hu (φ := fun y => s₃ * χ (2 * b - y))
    (continuous_const.mul (hχ.comp (continuous_const.sub continuous_id))).continuousOn).1
  rw [← integral_add hi1 hi2]
  have h12_eq : (∫ x in Ioo a b, u x * (s₁ * χ (2 * a - x)) + u x * χ x) =
      ∫ x in Ioo a b, ((fun y => u y * (s₁ * χ (2 * a - y))) + (fun y => u y * χ y)) x := rfl
  rw [h12_eq, ← integral_add (hi1.add hi2) hi3, intervalIntegral_eq_setIntegral_Ioo hab]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]; ring

/-- **Theorem 8.6 (Brezis, p. 209), explicit reflection construction and linearity**:
for any bounded interval `(a, b)` with `a < b`, exponent `1 ≤ p ≤ ∞`, and `C¹` compactly supported
cutoff `η : ℝ → ℝ` with `tsupport η ⊆ (2a - b, 2b - a)` and `η = 1` on `[a, b]`, the explicit
reflection-and-cutoff extension
`U x = η x * (if x < a then u (2a - x) else if x ≤ b then u x else u (2b - x))`
defines a `W^{1,p}(ℝ)` extension of `(u, g)` and is linear in `(u, g)`. -/
theorem interval_sobolev_extension_reflection {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo (2 * a - b) (2 * b - a))
    (hη_one : ∀ x ∈ Set.Icc a b, η x = 1) :
    (∀ {u g : ℝ → ℝ},
      MemLp u p (volume.restrict (Set.Ioo a b)) →
      MemLp g p (volume.restrict (Set.Ioo a b)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
      let U : ℝ → ℝ := fun x =>
        η x * if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)
      let G : ℝ → ℝ := fun x =>
        deriv η x * (if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)) +
        η x * (if x < a then -g (2 * a - x) else if x ≤ b then g x else -g (2 * b - x))
      MemLp U p volume ∧
      MemLp G p volume ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, U x * deriv φ x = -∫ x, G x * φ x) ∧
      (∀ x ∈ Set.Ioo a b, U x = u x ∧ G x = g x)) ∧
    (∀ (c₁ c₂ : ℝ) (u₁ u₂ g₁ g₂ : ℝ → ℝ) (x : ℝ),
      (η x * if x < a then (c₁ * u₁ (2 * a - x) + c₂ * u₂ (2 * a - x))
        else if x ≤ b then (c₁ * u₁ x + c₂ * u₂ x)
        else (c₁ * u₁ (2 * b - x) + c₂ * u₂ (2 * b - x))) =
        c₁ * (η x * if x < a then u₁ (2 * a - x) else if x ≤ b then u₁ x else u₁ (2 * b - x)) +
        c₂ * (η x * if x < a then u₂ (2 * a - x) else if x ≤ b then u₂ x else u₂ (2 * b - x)) ∧
      (deriv η x * (if x < a then (c₁ * u₁ (2 * a - x) + c₂ * u₂ (2 * a - x))
          else if x ≤ b then (c₁ * u₁ x + c₂ * u₂ x)
          else (c₁ * u₁ (2 * b - x) + c₂ * u₂ (2 * b - x))) +
        η x * (if x < a then -(c₁ * g₁ (2 * a - x) + c₂ * g₂ (2 * a - x))
          else if x ≤ b then (c₁ * g₁ x + c₂ * g₂ x)
          else -(c₁ * g₁ (2 * b - x) + c₂ * g₂ (2 * b - x)))) =
        c₁ * (deriv η x *
            (if x < a then u₁ (2 * a - x) else if x ≤ b then u₁ x else u₁ (2 * b - x)) +
          η x * (if x < a then -g₁ (2 * a - x) else if x ≤ b then g₁ x else -g₁ (2 * b - x))) +
        c₂ * (deriv η x *
            (if x < a then u₂ (2 * a - x) else if x ≤ b then u₂ x else u₂ (2 * b - x)) +
          η x * (if x < a then -g₂ (2 * a - x) else if x ≤ b then g₂ x else -g₂ (2 * b - x)))) := by
  refine ⟨?_, ?_⟩
  · intro u g hu hg hweak U G
    have hη_zero : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → η x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hts => hx (hη_sub hts)
    have hdη_sub : tsupport (deriv η) ⊆ Ioo (2 * a - b) (2 * b - a) :=
      tsupport_deriv_subset.trans hη_sub
    have hdη_zero : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → deriv η x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hts => hx (hdη_sub hts)
    have hSu := (memLp_and_eLpNorm_threeFoldSum hp 1 1 (by norm_num) (by norm_num) hu).1
    have hSg := (memLp_and_eLpNorm_threeFoldSum hp (-1) (-1) (by norm_num) (by norm_num) hg).1
    have hηSu_lp := memLp_mul_of_continuous_hasCompactSupport hSu hη.continuous hη_supp
    have hdηSu_lp :=
      memLp_mul_of_continuous_hasCompactSupport hSu (hη.continuous_deriv le_rfl) hη_supp.deriv
    have hηSg_lp := memLp_mul_of_continuous_hasCompactSupport hSg hη.continuous hη_supp
    have hU_ae : (fun x => η x * threeFoldSum a b 1 1 u x) =ᵐ[volume] U :=
      (mul_reflFun_ae_eq_threeFoldSum hab hη_zero).symm
    have hG_ae : (fun x => deriv η x * threeFoldSum a b 1 1 u x +
        η x * threeFoldSum a b (-1) (-1) g x) =ᵐ[volume] G :=
      ((mul_reflFun_ae_eq_threeFoldSum hab hdη_zero).add
        (mul_reflDeriv_ae_eq_threeFoldSum hab hη_zero)).symm
    refine ⟨hηSu_lp.ae_eq hU_ae, (hdηSu_lp.add hηSg_lp).ae_eq hG_ae, ?_, ?_⟩
    · intro φ hφ hφ_supp
      have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
      have hu_int : Integrable u (volume.restrict (Ioo a b)) := hu.integrable hp
      have hg_int : Integrable g (volume.restrict (Ioo a b)) := hg.integrable hp
      let χ : ℝ → ℝ := fun x => η x * φ x
      have hχ_c1 : ContDiff ℝ 1 χ := hη.mul hφ
      have hχ_supp : HasCompactSupport χ := hφ_supp.mul_left
      have hχ_sub : tsupport χ ⊆ Ioo (2 * a - b) (2 * b - a) :=
        tsupport_mul_subset_left.trans hη_sub
      have hχ_deriv : ∀ x, deriv χ x = deriv η x * φ x + η x * deriv φ x := fun x =>
        deriv_mul (hη.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)
      have hU_dφ : (∫ x, U x * deriv φ x ∂volume) =
          ∫ x, threeFoldSum a b 1 1 u x * (η x * deriv φ x) ∂volume := by
        refine integral_congr_ae ?_; filter_upwards [hU_ae] with x hx; rw [← hx]; ring
      have hG_φ : (∫ x, G x * φ x ∂volume) =
          ∫ x, (threeFoldSum a b 1 1 u x * (deriv η x * φ x) +
            threeFoldSum a b (-1) (-1) g x * χ x) ∂volume := by
        refine integral_congr_ae ?_; filter_upwards [hG_ae] with x hx
        dsimp only [χ] at hx ⊢; rw [← hx]; ring
      have hSu_int : Integrable (threeFoldSum a b 1 1 u) volume :=
        (memLp_and_eLpNorm_threeFoldSum (p := 1) le_rfl 1 1 (by norm_num) (by norm_num)
          (memLp_one_iff_integrable.mpr hu_int)).1 |> memLp_one_iff_integrable.mp
      have hSg_int : Integrable (threeFoldSum a b (-1) (-1) g) volume :=
        (memLp_and_eLpNorm_threeFoldSum (p := 1) le_rfl (-1) (-1) (by norm_num) (by norm_num)
          (memLp_one_iff_integrable.mpr hg_int)).1 |> memLp_one_iff_integrable.mp
      have hint_u1 : Integrable (fun x =>
          threeFoldSum a b 1 1 u x * (deriv η x * φ x)) volume :=
        integrable_mul_of_continuous_hasCompactSupport hSu_int
          ((hη.continuous_deriv le_rfl).mul hφ.continuous) hφ_supp.mul_left
      have hint_u2 : Integrable (fun x =>
          threeFoldSum a b 1 1 u x * (η x * deriv φ x)) volume :=
        integrable_mul_of_continuous_hasCompactSupport hSu_int
          (hη.continuous.mul (hφ.continuous_deriv le_rfl)) hφ_supp.deriv.mul_left
      have hint_g : Integrable (fun x =>
          threeFoldSum a b (-1) (-1) g x * χ x) volume :=
        integrable_mul_of_continuous_hasCompactSupport hSg_int hχ_c1.continuous hχ_supp
      rw [hG_φ, integral_add hint_u1 hint_g]
      have h_sum_u : (∫ x, threeFoldSum a b 1 1 u x * (deriv η x * φ x) ∂volume) +
          (∫ x, threeFoldSum a b 1 1 u x * (η x * deriv φ x) ∂volume) =
          ∫ x, threeFoldSum a b 1 1 u x * deriv χ x ∂volume := by
        rw [← integral_add hint_u1 hint_u2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [hχ_deriv x]; ring
      let ψ : ℝ → ℝ := fun y => χ y - χ (2 * a - y) - χ (2 * b - y)
      have hψ_c1 : ContDiff ℝ 1 ψ :=
        (hχ_c1.sub (hχ_c1.comp (contDiff_const.sub contDiff_id))).sub
          (hχ_c1.comp (contDiff_const.sub contDiff_id))
      have hχ_left : χ (2 * a - b) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hts => (hχ_sub hts).1.ne rfl
      have hχ_right : χ (2 * b - a) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hts => (hχ_sub hts).2.ne' rfl
      have hψa : ψ a = 0 := by
        dsimp [ψ]; have h2a : 2 * a - a = a := by ring
        rw [h2a, hχ_right]; ring
      have hψb : ψ b = 0 := by
        dsimp [ψ]; have h2b : 2 * b - b = b := by ring
        rw [h2b, hχ_left]; ring
      have hψ_deriv : ∀ y, deriv ψ y =
          1 * deriv χ (2 * a - y) + deriv χ y + 1 * deriv χ (2 * b - y) := by
        intro y
        have hd1 : HasDerivAt χ (deriv χ y) y := (hχ_c1.differentiable one_ne_zero y).hasDerivAt
        have hd2 : HasDerivAt (fun t => χ (2 * a - t)) (deriv χ (2 * a - y) * (0 - 1)) y :=
          HasDerivAt.comp y ((hχ_c1.differentiable one_ne_zero (2 * a - y)).hasDerivAt)
            ((hasDerivAt_const y (2 * a)).sub (hasDerivAt_id y))
        have hd3 : HasDerivAt (fun t => χ (2 * b - t)) (deriv χ (2 * b - y) * (0 - 1)) y :=
          HasDerivAt.comp y ((hχ_c1.differentiable one_ne_zero (2 * b - y)).hasDerivAt)
            ((hasDerivAt_const y (2 * b)).sub (hasDerivAt_id y))
        have htot : HasDerivAt ψ
            (deriv χ y - deriv χ (2 * a - y) * (0 - 1) - deriv χ (2 * b - y) * (0 - 1)) y :=
          (hd1.sub hd2).sub hd3
        rw [htot.deriv]; ring
      have h_int_u_ψ : (∫ x, threeFoldSum a b 1 1 u x * deriv χ x ∂volume) =
          ∫ y in a..b, u y * deriv ψ y := by
        rw [integral_threeFoldSum_mul hab.le 1 1 hu_int
          (hχ_c1.continuous_deriv le_rfl) hχ_supp.deriv]
        congr 1; ext y; rw [hψ_deriv y]
      have h_int_g_ψ : (∫ x, threeFoldSum a b (-1) (-1) g x * χ x ∂volume) =
          ∫ y in a..b, g y * ψ y := by
        rw [integral_threeFoldSum_mul hab.le (-1) (-1) hg_int hχ_c1.continuous hχ_supp]
        congr 1; ext y; dsimp [ψ]; ring
      have hibp := ibp_of_endpoint_zero_Ioo hab hu_int hg_int hweak hψ_c1 hψa hψb
      linarith
    · intro x hx
      have hηx : η x = 1 := hη_one x (Ioo_subset_Icc_self hx)
      have hdηx : deriv η x = 0 := by
        have h_ev : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact hη_one y (Ioo_subset_Icc_self hy)
        rw [h_ev.deriv_eq, deriv_const]
      dsimp [U, G]; simp [hηx, hdηx, not_lt.mpr hx.1.le, hx.2.le]
  · intro c₁ c₂ u₁ u₂ g₁ g₂ x
    split_ifs <;> constructor <;> ring

/-! ### Scaled Cutoff and Theorem 8.6 (Existence with Length-Dependent Constant) -/

private def unitReflBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private def intervalCutoff (a b : ℝ) (x : ℝ) : ℝ :=
  unitReflBump ((2 / (b - a)) * (x - (a + b) / 2))

private lemma intervalCutoff_properties {a b : ℝ} (hab : a < b) :
    ContDiff ℝ 1 (intervalCutoff a b) ∧
    HasCompactSupport (intervalCutoff a b) ∧
    tsupport (intervalCutoff a b) ⊆ Ioo (2 * a - b) (2 * b - a) ∧
    (∀ x ∈ Icc a b, intervalCutoff a b x = 1) ∧
    (∀ x, ‖intervalCutoff a b x‖ ≤ 1) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have h_smooth : ContDiff ℝ 1 (intervalCutoff a b) :=
    (unitReflBump.contDiff (n := 1)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h_supp_sub : Function.support (intervalCutoff a b) ⊆
      Icc ((3 * a - b) / 2) ((3 * b - a) / 2) := by
    intro x hx; rw [mem_support] at hx
    have h_in_ball : (2 / (b - a)) * (x - (a + b) / 2) ∈
        Metric.ball (0 : ℝ) unitReflBump.rOut := by
      rw [← unitReflBump.support_eq]; exact hx
    change (2 / (b - a)) * (x - (a + b) / 2) ∈ Metric.ball (0 : ℝ) 2 at h_in_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at h_in_ball
    have h_eq : (2 / (b - a)) * (x - (a + b) / 2) * (b - a) = 2 * x - (a + b) := by
      have hne : b - a ≠ 0 := hL.ne'; field_simp [hne]
    have h1 := (mul_lt_mul_of_pos_right h_in_ball.1 hL).trans_eq h_eq
    have h2 := h_eq.symm.trans_lt (mul_lt_mul_of_pos_right h_in_ball.2 hL)
    exact ⟨by linarith, by linarith⟩
  have h_cpt : HasCompactSupport (intervalCutoff a b) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc h_supp_sub
  have h_tsupp : tsupport (intervalCutoff a b) ⊆ Ioo (2 * a - b) (2 * b - a) :=
    (closure_minimal h_supp_sub isClosed_Icc).trans fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_one : ∀ x ∈ Icc a b, intervalCutoff a b x = 1 := by
    intro x hx; apply unitReflBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have h_pos : 0 ≤ 2 / (b - a) := by positivity
    have h_low : -(b - a) / 2 ≤ x - (a + b) / 2 := by linarith [hx.1]
    have h_high : x - (a + b) / 2 ≤ (b - a) / 2 := by linarith [hx.2]
    refine ⟨?_, ?_⟩
    · calc (-1 : ℝ) = (2 / (b - a)) * (-(b - a) / 2) := by field_simp
        _ ≤ (2 / (b - a)) * (x - (a + b) / 2) := mul_le_mul_of_nonneg_left h_low h_pos
    · calc (2 / (b - a)) * (x - (a + b) / 2) ≤ (2 / (b - a)) * ((b - a) / 2) :=
          mul_le_mul_of_nonneg_left h_high h_pos
        _ = 1 := by field_simp
  have h_norm : ∀ x, ‖intervalCutoff a b x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs]; change |unitReflBump ((2 / (b - a)) * (x - (a + b) / 2))| ≤ 1
    rw [abs_of_nonneg (unitReflBump.nonneg' _)]; exact unitReflBump.le_one
  exact ⟨h_smooth, h_cpt, h_tsupp, h_one, h_norm⟩

/-- **Theorem 8.6 (Brezis, p. 209)** on a bounded interval `(a, b)`: for every interval length
`L > 0`, there is a constant `C > 0` depending only on `L = b - a` such that for any `1 ≤ p ≤ ∞`
and any `u ∈ W^{1,p}(a, b)` with weak derivative `g`, there exists an extension `U ∈ W^{1,p}(ℝ)`
with weak derivative `G` agreeing with `(u, g)` on `(a, b)` and satisfying
`‖U‖_{L^p(ℝ)} ≤ C ‖u‖_{L^p(a,b)}` and `‖U‖_{W^{1,p}(ℝ)} ≤ C ‖u‖_{W^{1,p}(a,b)}`. -/
theorem interval_sobolev_extension {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, b - a = L →
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {u g : ℝ → ℝ},
        MemLp u p (volume.restrict (Set.Ioo a b)) →
        MemLp g p (volume.restrict (Set.Ioo a b)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
        ∃ U G : ℝ → ℝ,
          MemLp U p volume ∧
          MemLp G p volume ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            ∫ x, U x * deriv φ x = -∫ x, G x * φ x) ∧
          (∀ x ∈ Set.Ioo a b, U x = u x ∧ G x = g x) ∧
          eLpNorm U p volume ≤
            ENNReal.ofReal C * eLpNorm u p (volume.restrict (Set.Ioo a b)) ∧
          eLpNorm U p volume + eLpNorm G p volume ≤
            ENNReal.ofReal C *
              (eLpNorm u p (volume.restrict (Set.Ioo a b)) +
                eLpNorm g p (volume.restrict (Set.Ioo a b))) := by
  have hd_cont : Continuous (deriv (unitReflBump : ℝ → ℝ)) :=
    (unitReflBump.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := hd_cont.bounded_above_of_compact_support unitReflBump.hasCompactSupport.deriv
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  let K₁ : ℝ := (2 / L) * M
  have hK₁_nonneg : 0 ≤ K₁ := by positivity
  let C : ℝ := 6 + 3 * K₁
  refine ⟨C, by linarith, ?_⟩
  intro a b habL p hp u g hu hg hweak
  have hab : a < b := by linarith
  obtain ⟨hη_c1, hη_cpt, hη_sub, hη_one, hη_norm⟩ := intervalCutoff_properties hab
  let η := intervalCutoff a b
  obtain ⟨hU_lp, hG_lp, hUG_weak, hUG_restr⟩ :=
    (interval_sobolev_extension_reflection hab hp hη_c1 hη_cpt hη_sub hη_one).1 hu hg hweak
  let U : ℝ → ℝ := fun x =>
    η x * if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)
  let G : ℝ → ℝ := fun x =>
    deriv η x * (if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)) +
    η x * (if x < a then -g (2 * a - x) else if x ≤ b then g x else -g (2 * b - x))
  have hdη_norm : ∀ x, ‖deriv η x‖ ≤ K₁ := by
    intro x
    have h_aff : HasDerivAt (fun t => (2 / (b - a)) * (t - (a + b) / 2))
        ((2 / (b - a)) * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x ((a + b) / 2))).const_mul (2 / (b - a))
    have h_comp : HasDerivAt η
        (deriv (unitReflBump : ℝ → ℝ) ((2 / (b - a)) * (x - (a + b) / 2)) *
          ((2 / (b - a)) * (1 - 0))) x :=
      (((unitReflBump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp x h_aff
    have h_deriv_eq : deriv η x =
        deriv (unitReflBump : ℝ → ℝ) ((2 / (b - a)) * (x - (a + b) / 2)) * (2 / L) := by
      rw [h_comp.deriv, habL]; ring
    rw [h_deriv_eq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / L), mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM₀ _).trans (le_max_left _ _)) (by positivity)
  have hη_zero : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hts => hx (hη_sub hts)
  have hdη_sub : tsupport (deriv η) ⊆ Ioo (2 * a - b) (2 * b - a) :=
    tsupport_deriv_subset.trans hη_sub
  have hdη_zero : ∀ x, x ∉ Ioo (2 * a - b) (2 * b - a) → deriv η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hts => hx (hdη_sub hts)
  obtain ⟨hSu_lp, hSu_norm⟩ :=
    memLp_and_eLpNorm_threeFoldSum hp 1 1 (by norm_num) (by norm_num) hu
  obtain ⟨hSg_lp, hSg_norm⟩ :=
    memLp_and_eLpNorm_threeFoldSum hp (-1) (-1) (by norm_num) (by norm_num) hg
  have hU_ae : U =ᵐ[volume] fun x => η x * threeFoldSum a b 1 1 u x :=
    mul_reflFun_ae_eq_threeFoldSum hab hη_zero
  have hG_ae : G =ᵐ[volume] fun x =>
      deriv η x * threeFoldSum a b 1 1 u x + η x * threeFoldSum a b (-1) (-1) g x :=
    (mul_reflFun_ae_eq_threeFoldSum hab hdη_zero).add
      (mul_reflDeriv_ae_eq_threeFoldSum hab hη_zero)
  have hU_bound3 : eLpNorm U p volume ≤ 3 * eLpNorm u p (volume.restrict (Ioo a b)) := by
    rw [eLpNorm_congr_ae hU_ae]
    have h1 := eLpNorm_mul_le_of_norm_le hη_c1.continuous.aestronglyMeasurable hSu_lp hη_norm
    rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.trans hSu_norm
  have hdηSu_bound : eLpNorm (fun x => deriv η x * threeFoldSum a b 1 1 u x) p volume ≤
      ENNReal.ofReal K₁ * (3 * eLpNorm u p (volume.restrict (Ioo a b))) :=
    (eLpNorm_mul_le_of_norm_le (hη_c1.continuous_deriv le_rfl).aestronglyMeasurable
      hSu_lp hdη_norm).trans (by gcongr)
  have hηSg_bound : eLpNorm (fun x => η x * threeFoldSum a b (-1) (-1) g x) p volume ≤
      3 * eLpNorm g p (volume.restrict (Ioo a b)) := by
    have h1 := eLpNorm_mul_le_of_norm_le hη_c1.continuous.aestronglyMeasurable hSg_lp hη_norm
    rw [ENNReal.ofReal_one, one_mul] at h1; exact h1.trans hSg_norm
  have hG_bound : eLpNorm G p volume ≤
      ENNReal.ofReal K₁ * (3 * eLpNorm u p (volume.restrict (Ioo a b))) +
        3 * eLpNorm g p (volume.restrict (Ioo a b)) := by
    rw [eLpNorm_congr_ae hG_ae]; refine (eLpNorm_add_le hp).trans ?_; gcongr
  have h3_le_C : (3 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  have h3K_le_C : 3 + ENNReal.ofReal K₁ * 3 ≤ ENNReal.ofReal C := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul hK₁_nonneg,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  refine ⟨U, G, hU_lp, hG_lp, hUG_weak, hUG_restr, hU_bound3.trans (by gcongr), ?_⟩
  calc
    eLpNorm U p volume + eLpNorm G p volume
        ≤ 3 * eLpNorm u p (volume.restrict (Ioo a b)) +
          (ENNReal.ofReal K₁ * (3 * eLpNorm u p (volume.restrict (Ioo a b))) +
            3 * eLpNorm g p (volume.restrict (Ioo a b))) := by gcongr
    _ = (3 + ENNReal.ofReal K₁ * 3) * eLpNorm u p (volume.restrict (Ioo a b)) +
          3 * eLpNorm g p (volume.restrict (Ioo a b)) := by ring
    _ ≤ ENNReal.ofReal C * eLpNorm u p (volume.restrict (Ioo a b)) +
          ENNReal.ofReal C * eLpNorm g p (volume.restrict (Ioo a b)) := by gcongr
    _ = ENNReal.ofReal C *
          (eLpNorm u p (volume.restrict (Ioo a b)) +
            eLpNorm g p (volume.restrict (Ioo a b))) := by ring

/-! ### Theorem 8.7: Smooth Approximation by Convolution on `(a, b)` -/

/-- **Theorem 8.7 (Brezis, p. 211)**: for `1 ≤ p < ∞` and any `u ∈ W^{1,p}(a, b)` with weak
derivative `g` on a bounded interval `(a, b)` (`a < b`), there is a sequence of `C^∞` functions with
compact support in `ℝ` whose restrictions converge to `u` in `W^{1,p}(a, b)`. -/
theorem interval_sobolev_density {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u g : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict (Set.Ioo a b)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - g x) p (volume.restrict (Set.Ioo a b)))
        atTop (𝓝 0) := by
  obtain ⟨hη_c1, hη_cpt, hη_sub, hη_one, _⟩ := intervalCutoff_properties hab
  let η := intervalCutoff a b
  let U : ℝ → ℝ := fun x =>
    η x * if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)
  let G : ℝ → ℝ := fun x =>
    deriv η x * (if x < a then u (2 * a - x) else if x ≤ b then u x else u (2 * b - x)) +
    η x * (if x < a then -g (2 * a - x) else if x ≤ b then g x else -g (2 * b - x))
  obtain ⟨hU_lp, hG_lp, hUG_weak, hUG_restr⟩ :=
    (interval_sobolev_extension_reflection hab hp hη_c1 hη_cpt hη_sub hη_one).1 hu hg hweak
  have hU_supp : HasCompactSupport U := hη_cpt.mul_right
  let φ : ℕ → ℝ → ℝ := fun n =>
    ((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (shrinkingBump1D n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (shrinkingBump1D n).contDiff_normed
      (hU_lp.locallyIntegrable hp)
  · intro n
    exact (shrinkingBump1D n).hasCompactSupport_normed.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hU_supp
  · have h_glob := tendsto_eLpNorm_normedConvolution_sub hp hp_top hU_lp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_glob
      (fun _ => zero_le) fun n => ?_
    have h_ae : (fun x => φ n x - u x) =ᵐ[volume.restrict (Ioo a b)]
        fun x => φ n x - U x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hUx : U x = u x := (hUG_restr x hx).1
      rw [hUx]
    rw [eLpNorm_congr_ae h_ae]; exact eLpNorm_restrict_le _ _ _ _
  · have h_glob := tendsto_eLpNorm_normedConvolution_sub hp hp_top hG_lp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_glob
      (fun _ => zero_le) fun n => ?_
    have h_ae : (fun x => deriv (φ n) x - g x) =ᵐ[volume.restrict (Ioo a b)]
        fun x =>
          (((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x -
            G x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hGx : G x = g x := (hUG_restr x hx).2
      rw [hGx,
        deriv_convolution_eq_convolution_weakDeriv (hU_lp.locallyIntegrable hp) hUG_weak
          (shrinkingBump1D n).contDiff_normed (shrinkingBump1D n).hasCompactSupport_normed x]
    rw [eLpNorm_congr_ae h_ae]; exact eLpNorm_restrict_le _ _ _ _

end AnalysisBase.Sobolev
