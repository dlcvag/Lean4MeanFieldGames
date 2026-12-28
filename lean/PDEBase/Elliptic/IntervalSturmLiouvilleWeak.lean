/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative
import AnalysisBase.Sobolev.IntervalCalculus

/-!
# Weak Sturm–Liouville Dirichlet Problem on `(0, 1)` with Continuous Coefficient

This module holds the Hilbert space models of `H₀¹(0, 1)` and `H¹(0, 1)`, the bounded
multiplication operators on `L²(0, 1)` and the Poincaré estimate used by the interval
Sturm–Liouville, Neumann and Dirichlet modules, together with the weak existence theorem for
`-(p u')' + q u = f`, `u(0) = u(1) = 0`, which assumes only that `p` is continuous on `[0, 1]`:

* `PDEBase.Elliptic.interval_sturm_liouville_weak_solution_of_continuousOn`: existence,
  uniqueness and energy minimization in `H₀¹(0, 1)` for `p` continuous with `p ≥ α > 0`, `q`
  continuous with `q ≥ 0`, and `f ∈ L²(0, 1)`.

The statement with `p ∈ C¹` is `interval_sturm_liouville_dirichlet_weak_solution`, in
`PDEBase.Elliptic.IntervalSturmLiouville`, and the case `p = q = 1` is
`interval_dirichlet_weak_solution`, in `PDEBase.Elliptic.IntervalDirichlet`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace AnalysisBase.Sobolev
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.Elliptic

/-- The measure `dx` on `(0, 1)`. -/
abbrev μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩

instance : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioo]⟩

lemma integral_01_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[μI] g) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

lemma memLp_two_of_continuousOn {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    MemLp w 2 μI := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hw_meas : AEStronglyMeasurable w μI :=
    hw.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine MemLp.of_bound hw_meas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

lemma memLp_two_mul_continuousOn {m g : ℝ → ℝ}
    (hm : ContinuousOn m (Icc (0 : ℝ) 1)) (hg : MemLp g 2 μI) :
    MemLp (fun x => m x * g x) 2 μI := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  have hm_meas : AEStronglyMeasurable m μI :=
    hm.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine hg.of_le_mul (c := C) (hm_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

lemma integrable_of_memLp_two {w : ℝ → ℝ} (hw : MemLp w 2 μI) : Integrable w μI :=
  hw.integrable one_le_two

lemma intervalIntegrable_mul_of_memLp_two {a b : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) :
    IntervalIntegrable (fun x => a x * b x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (ha.integrable_mul hb)

lemma intervalIntegrable_sq_of_memLp_two {a : ℝ → ℝ} (ha : MemLp a 2 μI) :
    IntervalIntegrable (fun x => a x ^ 2) volume 0 1 := by
  simpa [sq] using intervalIntegrable_mul_of_memLp_two ha ha

lemma intervalIntegrable_weighted_mul {m a b : ℝ → ℝ}
    (hm : ContinuousOn m (Icc (0 : ℝ) 1)) (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) :
    IntervalIntegrable (fun x => m x * a x * b x) volume 0 1 := by
  have heq : (fun x => m x * a x * b x) = fun x => (m x * a x) * b x := by ext x; ring
  rw [heq]
  exact intervalIntegrable_mul_of_memLp_two (memLp_two_mul_continuousOn hm ha) hb

lemma intervalIntegrable_weighted_sq {m a : ℝ → ℝ}
    (hm : ContinuousOn m (Icc (0 : ℝ) 1)) (ha : MemLp a 2 μI) :
    IntervalIntegrable (fun x => m x * a x ^ 2) volume 0 1 := by
  have heq : (fun x => m x * a x ^ 2) = fun x => m x * a x * a x := by ext x; ring
  rw [heq]
  exact intervalIntegrable_weighted_mul hm ha ha

lemma integral_sub_mul_of_memLp_two {a b c : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) (hc : MemLp c 2 μI) :
    (∫ x in (0 : ℝ)..1, (a x - b x) * c x) =
      (∫ x in (0 : ℝ)..1, a x * c x) - ∫ x in (0 : ℝ)..1, b x * c x := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_of_memLp_two ha hc)
    (intervalIntegrable_mul_of_memLp_two hb hc)]
  exact intervalIntegral.integral_congr fun x _ => by ring

lemma integral_mul_sub_of_memLp_two {a b c : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) (hc : MemLp c 2 μI) :
    (∫ x in (0 : ℝ)..1, a x * (b x - c x)) =
      (∫ x in (0 : ℝ)..1, a x * b x) - ∫ x in (0 : ℝ)..1, a x * c x := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_of_memLp_two ha hb)
    (intervalIntegrable_mul_of_memLp_two ha hc)]
  exact intervalIntegral.integral_congr fun x _ => by ring

lemma integral_add_mul_of_memLp_two {a b c : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) (hc : MemLp c 2 μI) :
    (∫ x in (0 : ℝ)..1, (a x + b x) * c x) =
      (∫ x in (0 : ℝ)..1, a x * c x) + ∫ x in (0 : ℝ)..1, b x * c x := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_of_memLp_two ha hc)
    (intervalIntegrable_mul_of_memLp_two hb hc)]
  exact intervalIntegral.integral_congr fun x _ => by ring

lemma eqOn_Icc_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hae : f =ᵐ[μI] g) : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x - g x| := abs_sub_pos.mpr hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousWithinAt_iff.mp ((hf.sub hg) x hx) _ hpos
  let c := max 0 (x - r / 2)
  let d := min 1 (x + r / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have h_pos_meas : 0 < volume (Ioo c d) := by simp [Real.volume_Ioo, hcd]
  have h_null : volume (Ioo c d) = 0 := by
    refine measure_mono_null (fun y hy => ?_) ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hy_dist : dist y x < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_trans (le_max_right 0 (x - r / 2)) hy.1.le],
             by linarith [le_trans hy.2.le (min_le_right 1 (x + r / 2))]⟩
    intro h_imp
    have h_lt := hr_sub (Ioo_subset_Icc_self hy_Ioo) hy_dist
    rw [Real.dist_eq] at h_lt
    change |(f y - g y) - (f x - g x)| < |f x - g x| at h_lt
    rw [h_imp hy_Ioo, sub_self, zero_sub, abs_neg] at h_lt
    exact lt_irrefl _ h_lt
  exact h_pos_meas.ne' h_null

/-- The primitive `x ↦ ∫₀ˣ g` of `g`. -/
def primitive0 (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, g s

lemma primitive0_zero (g : ℝ → ℝ) : primitive0 g 0 = 0 := intervalIntegral.integral_same

lemma absolutelyContinuousOnInterval_primitive0 {g : ℝ → ℝ} (hg : Integrable g μI) :
    AbsolutelyContinuousOnInterval (primitive0 g) 0 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    hg).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc

lemma continuousOn_primitive0 {g : ℝ → ℝ} (hg : Integrable g μI) :
    ContinuousOn (primitive0 g) (Icc (0 : ℝ) 1) := by
  simpa [uIcc_of_le zero_le_one] using (absolutelyContinuousOnInterval_primitive0 hg).continuousOn

lemma ae_deriv_primitive0 {g : ℝ → ℝ} (hg : Integrable g μI) :
    ∀ᵐ x ∂μI, deriv (primitive0 g) x = g x := by
  have hg_iv : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg
  filter_upwards [ae_restrict_of_ae hg_iv.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  have hx_uIcc : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hx_mem
  exact (hx hx_uIcc 0 left_mem_uIcc).deriv

lemma primitive0_eq_of_ae_eq {f g : ℝ → ℝ} (h : f =ᵐ[μI] g)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : primitive0 f x = primitive0 g x := by
  dsimp [primitive0]
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with s hs hs_mem
  exact hs ⟨hs_mem.1, lt_of_lt_of_le hs_mem.2 hx.2⟩

lemma ibp_primitive0_c1 {g : ℝ → ℝ} (hg : Integrable g μI)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in (0 : ℝ)..1, primitive0 g x * deriv φ x =
      primitive0 g 1 * φ 1 - ∫ x in (0 : ℝ)..1, g x * φ x := by
  have hibp := (absolutelyContinuousOnInterval_primitive0 hg).integral_mul_deriv_eq_deriv_mul
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have h_rhs : (∫ x in (0 : ℝ)..1, deriv (primitive0 g) x * φ x) =
      ∫ x in (0 : ℝ)..1, g x * φ x := by
    refine integral_01_congr_ae ?_
    filter_upwards [ae_deriv_primitive0 hg] with x hx using by rw [hx]
  rw [primitive0_zero, zero_mul, sub_zero, h_rhs] at hibp
  exact hibp

lemma ibp_c1_tsupport_Ioo {w φ : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hφ : ContDiff ℝ 1 φ) (hφ_sub : tsupport φ ⊆ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, deriv w x * φ x := by
  have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).1.ne' rfl
  have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
  have hibp : ∫ x in (0 : ℝ)..1, w x * deriv φ x =
      w 1 * φ 1 - w 0 * φ 0 - ∫ x in (0 : ℝ)..1, deriv w x * φ x :=
    hw.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
      hφ.contDiffOn.absolutelyContinuousOnInterval
  rw [hφ0, hφ1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  exact hibp

lemma ae_eq_const_of_weakDeriv {u g : ℝ → ℝ} (hu_int : Integrable u μI)
    (hg : Integrable g μI)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, g x * φ x) :
    ∃ c : ℝ, (fun x => u x - primitive0 g x) =ᵐ[μI] fun _ => c := by
  have hP_int : Integrable (primitive0 g) μI :=
    integrable_of_memLp_two (memLp_two_of_continuousOn (continuousOn_primitive0 hg))
  have hsub_on : IntegrableOn (fun x => u x - primitive0 g x) (Ioo (0 : ℝ) 1) volume :=
    hu_int.sub hP_int
  refine interval_weak_derivative_zero_constant zero_lt_one
    hsub_on.locallyIntegrableOn fun φ hφ hφ_supp hφ_sub => ?_
  have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ_sub h).2.ne rfl
  have hP_weak := ibp_primitive0_c1 hg hφ
  rw [hφ1, mul_zero, zero_sub] at hP_weak
  have hdφ_cont : ContinuousOn (deriv φ) (Icc (0 : ℝ) 1) :=
    (hφ.continuous_deriv le_rfl).continuousOn
  have hdφ := memLp_two_of_continuousOn hdφ_cont
  have huφ' : IntervalIntegrable (fun x => u x * deriv φ x) volume 0 1 := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_cont
    have hm : AEStronglyMeasurable (deriv φ) μI :=
      hdφ_cont.aestronglyMeasurable measurableSet_Icc
        |>.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (Integrable.mono' (hu_int.norm.mul_const C) (hu_int.1.mul hm) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  have hPφ : IntervalIntegrable (fun x => primitive0 g x * deriv φ x) volume 0 1 :=
    intervalIntegrable_mul_of_memLp_two (memLp_two_of_continuousOn (continuousOn_primitive0 hg)) hdφ
  have hsub : (fun x => (u x - primitive0 g x) * deriv φ x) =
      fun x => u x * deriv φ x - primitive0 g x * deriv φ x := by ext x; ring
  rw [hsub, intervalIntegral.integral_sub huφ' hPφ, hweak φ hφ hφ_supp hφ_sub, hP_weak, sub_self]

lemma ftc_of_weakDeriv {u g : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hg : MemLp g 2 μI)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, g x * φ x) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 + primitive0 g x := by
  have hu : MemLp u 2 μI := memLp_two_of_continuousOn hu_cont
  have hftc := (interval_sobolev_continuous_representative zero_lt_one one_le_two hu hg hweak).2
    u hu_cont Filter.EventuallyEq.rfl
  intro x hx
  have h := hftc x hx 0 (left_mem_Icc.mpr zero_le_one)
  dsimp [primitive0]
  linarith

lemma weakDeriv_sub {u u' v v' : ℝ → ℝ}
    (hu : MemLp u 2 μI) (hu' : MemLp u' 2 μI) (hv : MemLp v 2 μI) (hv' : MemLp v' 2 μI)
    (hu_w : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hv_w : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, (u x - v x) * deriv φ x =
        -∫ x in (0 : ℝ)..1, (u' x - v' x) * φ x := by
  intro φ hφ hφ_supp hφ_sub
  have hdφ := memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn
  have hφ2 := memLp_two_of_continuousOn hφ.continuous.continuousOn
  rw [integral_sub_mul_of_memLp_two hu hv hdφ, integral_sub_mul_of_memLp_two hu' hv' hφ2,
    hu_w φ hφ hφ_supp hφ_sub, hv_w φ hφ hφ_supp hφ_sub]
  ring

/-- The retraction `ℝ → [0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp only [clamp01, min_eq_right hx.2, max_eq_right hx.1]

/-- Extends `p ∈ C¹(ℝ)` satisfying `p ≥ α > 0` on `[0, 1]` to `p_ext ∈ C¹(ℝ)` agreeing with `p`
on a neighborhood of `[0, 1]` and bounded below by `α / 2 > 0` everywhere on `ℝ`. -/
lemma exists_c1_pos_extension {p : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x) :
    ∃ p_ext : ℝ → ℝ, ContDiff ℝ 1 p_ext ∧ (∀ x : ℝ, α / 2 ≤ p_ext x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, p_ext x = p x ∧ deriv p_ext x = deriv p x) := by
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    isCompact_Icc.exists_thickening_subset_open (isOpen_lt continuous_const hp.continuous)
      (fun x hx => show α / 2 < p x by linarith [hp_coer x hx])
  let B : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 + δ / 4, 1 / 2 + δ / 2, by linarith, by linarith⟩
  let p_ext : ℝ → ℝ := fun x => B x * p x + (1 - B x) * α
  have hB_c1 : ContDiff ℝ 1 B := B.contDiff
  have hp_ext_c1 : ContDiff ℝ 1 p_ext :=
    (hB_c1.mul hp).add ((contDiff_const.sub hB_c1).mul contDiff_const)
  have hp_ext_lb : ∀ x : ℝ, α / 2 ≤ p_ext x := fun x => by
    rcases lt_or_ge (dist x (1 / 2)) B.rOut with hlt | hge
    · have hx_thick : x ∈ Metric.thickening δ (Icc (0 : ℝ) 1) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨clamp01 x, clamp01_mem_Icc x, ?_⟩
        rw [Real.dist_eq] at hlt ⊢
        have hlt' : |x - 1 / 2| < 1 / 2 + δ / 2 := hlt
        rw [abs_lt] at hlt' ⊢
        rcases lt_trichotomy x 0 with hx0 | rfl | hx0
        · have hc : clamp01 x = 0 := by
            simp [clamp01, min_eq_right (by linarith : x ≤ 1), max_eq_left hx0.le]
          rw [hc]
          constructor <;> linarith
        · simp [clamp01, hδ_pos]
        · rcases le_or_gt x 1 with hx1 | hx1
          · rw [clamp01_eq_of_mem ⟨hx0.le, hx1⟩]
            simp [hδ_pos]
          · have hc : clamp01 x = 1 := by
              simp [clamp01, min_eq_left hx1.le]
            rw [hc]
            constructor <;> linarith
      have hpx : α / 2 < p x := hthick hx_thick
      have hB0 : 0 ≤ B x := B.nonneg
      have hB1 : B x ≤ 1 := B.le_one
      dsimp [p_ext]
      nlinarith
    · have hB0 : B x = 0 := B.zero_of_le_dist hge
      dsimp [p_ext]
      rw [hB0]
      linarith
  have hp_ext_nhds : ∀ x ∈ Icc (0 : ℝ) 1, p_ext =ᶠ[𝓝 x] p := fun x hx => by
    filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : -δ / 4 < x)
      (by linarith [hx.2] : x < 1 + δ / 4)] with y hy
    have hy_ball : y ∈ Metric.closedBall (1 / 2 : ℝ) B.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |y - 1 / 2| ≤ 1 / 2 + δ / 4
      rw [abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hBy : B y = 1 := B.one_of_mem_closedBall hy_ball
    dsimp [p_ext]
    rw [hBy]
    ring
  refine ⟨p_ext, hp_ext_c1, hp_ext_lb, fun x hx => ?_⟩
  exact ⟨(hp_ext_nhds x hx).self_of_nhds, (hp_ext_nhds x hx).deriv_eq⟩

/-! ### Hilbert Space Models of `H₀¹(0, 1)` and `H¹(0, 1)` -/

/-- The Hilbert space `L²(0, 1) × L²(0, 1)` of pairs (function, derivative). -/
abbrev H2Space := WithLp 2 (Lp ℝ 2 μI × Lp ℝ 2 μI)

/-- The test vector `(φ', φ)` of a `C¹` function `φ`. -/
def testVec (φ : {φ : ℝ → ℝ // ContDiff ℝ 1 φ}) : H2Space :=
  WithLp.toLp 2
    ((memLp_two_of_continuousOn (φ.2.continuous_deriv le_rfl).continuousOn).toLp (deriv φ.1),
     (memLp_two_of_continuousOn φ.2.continuous.continuousOn).toLp φ.1)

lemma inner_H2Space_eq (z w : H2Space) :
    ⟪z, w⟫ = (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * (WithLp.ofLp w).1 x) +
      (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * (WithLp.ofLp w).2 x) := by
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, μI]
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-- The graph model of `H₀¹(0, 1)`: pairs `(v, v')`, `v'` the weak derivative, zero traces. -/
def H01Submodule : Submodule ℝ H2Space :=
  ⨅ φ : {φ : ℝ → ℝ // ContDiff ℝ 1 φ}, (innerSL ℝ (testVec φ)).ker

lemma isClosed_H01Submodule : IsClosed (H01Submodule : Set H2Space) := by
  have h_eq : (H01Submodule : Set H2Space) =
      ⋂ φ : {φ : ℝ → ℝ // ContDiff ℝ 1 φ}, ((innerSL ℝ (testVec φ)).ker : Set H2Space) := by
    ext z; simp [H01Submodule]
  rw [h_eq]
  exact isClosed_iInter fun φ => (innerSL ℝ (testVec φ)).isClosed_ker

instance : CompleteSpace H01Submodule := isClosed_H01Submodule.completeSpace_coe

lemma mem_H01Submodule_iff (z : H2Space) :
    z ∈ H01Submodule ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * deriv φ x) +
          (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * φ x) = 0 := by
  simp only [H01Submodule, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, Subtype.forall]
  refine forall₂_congr fun φ hφ => ?_
  rw [real_inner_comm, inner_H2Space_eq]
  have h_c1 : (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * (WithLp.ofLp (testVec ⟨φ, hφ⟩)).1 x) =
      ∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * deriv φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn)] with x hx
    dsimp [testVec]; rw [hx])
  have h_c2 : (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * (WithLp.ofLp (testVec ⟨φ, hφ⟩)).2 x) =
      ∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_two_of_continuousOn hφ.continuous.continuousOn)] with x hx
    dsimp [testVec]; rw [hx])
  rw [h_c1, h_c2]

lemma mem_H01Submodule_of_weakDeriv_zero_boundary {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hv : MemLp v 2 μI) (hv' : MemLp v' 2 μI)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) :
    WithLp.toLp 2 (hv.toLp v, hv'.toLp v') ∈ H01Submodule := by
  rw [mem_H01Submodule_iff]
  intro φ hφ
  have hv_eq := ftc_of_weakDeriv hv_cont hv' hweak
  have hv_prim : ∀ x ∈ Icc (0 : ℝ) 1, v x = primitive0 v' x := fun x hx => by
    rw [hv_eq x hx, hv0, zero_add]
  have hP1 : primitive0 v' 1 = 0 := by rw [← hv_prim 1 (right_mem_Icc.mpr zero_le_one), hv1]
  have hibp := ibp_primitive0_c1 (integrable_of_memLp_two hv') hφ
  rw [hP1, zero_mul, zero_sub] at hibp
  have h_c1 : (∫ x in (0 : ℝ)..1,
      (WithLp.ofLp (WithLp.toLp 2 (hv.toLp v, hv'.toLp v'))).1 x * deriv φ x) =
      ∫ x in (0 : ℝ)..1, primitive0 v' x * deriv φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp hv, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hx, hv_prim x (Ioo_subset_Icc_self hx_mem)])
  have h_c2 : (∫ x in (0 : ℝ)..1,
      (WithLp.ofLp (WithLp.toLp 2 (hv.toLp v, hv'.toLp v'))).2 x * φ x) =
      ∫ x in (0 : ℝ)..1, v' x * φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp hv'] with x hx using by rw [hx])
  linarith

lemma extract_H01Submodule {z : H2Space} (hz : z ∈ H01Submodule) :
    let u' : ℝ → ℝ := (WithLp.ofLp z).2
    let u : ℝ → ℝ := primitive0 u'
    ContinuousOn u (Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧ MemLp u 2 μI ∧ MemLp u' 2 μI ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      ((WithLp.ofLp z).1 : ℝ → ℝ) =ᵐ[μI] u := by
  intro u' u
  have hz_iff := (mem_H01Submodule_iff z).mp hz
  have hu' : MemLp u' 2 μI := Lp.memLp (WithLp.ofLp z).2
  have hu'_int : Integrable u' μI := integrable_of_memLp_two hu'
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := continuousOn_primitive0 hu'_int
  have hu0 : u 0 = 0 := primitive0_zero u'
  have hu1 : u 1 = 0 := by
    have h_const := hz_iff (fun _ => 1) contDiff_const
    simp only [deriv_const', mul_zero, intervalIntegral.integral_zero, zero_add, mul_one] at h_const
    exact h_const
  have hu : MemLp u 2 μI := memLp_two_of_continuousOn hu_cont
  have hu_weak_all : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x := fun φ hφ => by
    have hibp := ibp_primitive0_c1 hu'_int hφ
    change u 1 = 0 at hu1
    change ∫ x in (0 : ℝ)..1, u x * deriv φ x = u 1 * φ 1 - ∫ x in (0 : ℝ)..1, u' x * φ x at hibp
    rw [hu1, zero_mul, zero_sub] at hibp
    exact hibp
  have hu1_lp : MemLp ((WithLp.ofLp z).1 : ℝ → ℝ) 2 μI := Lp.memLp (WithLp.ofLp z).1
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_weakDeriv (integrable_of_memLp_two hu1_lp) hu'_int
    (fun φ hφ _ _ => by linarith [hz_iff φ hφ])
  have hc0 : c = 0 := by
    have h1 := hz_iff (fun x => x) contDiff_id
    have h2 := hu_weak_all (fun x => x) contDiff_id
    rw [deriv_id''] at h1 h2
    have hid := integral_sub_mul_of_memLp_two hu1_lp hu (memLp_const 1)
    have h_zero : ∫ x in (0 : ℝ)..1, (((WithLp.ofLp z).1 : ℝ → ℝ) x - u x) * 1 = 0 := by linarith
    simp only [mul_one] at h_zero
    rwa [integral_01_congr_ae hc_ae, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul] at h_zero
  refine ⟨hu_cont, hu0, hu1, hu, hu', fun φ hφ _ _ => hu_weak_all φ hφ, ?_⟩
  filter_upwards [hc_ae] with x hx
  change ((WithLp.ofLp z).1 : ℝ → ℝ) x - u x = c at hx
  linarith

/-- Subtype of `C¹` test functions. -/
abbrev H1TestSubtype :=
  {φ : ℝ → ℝ // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo (0 : ℝ) 1}

/-- The graph model of `H¹(0, 1)`. -/
def H1Submodule : Submodule ℝ H2Space :=
  ⨅ φ : H1TestSubtype, (innerSL ℝ (testVec ⟨φ.1, φ.2.1⟩)).ker

lemma isClosed_H1Submodule : IsClosed (H1Submodule : Set H2Space) := by
  have h_eq : (H1Submodule : Set H2Space) =
      ⋂ φ : H1TestSubtype, ((innerSL ℝ (testVec ⟨φ.1, φ.2.1⟩)).ker : Set H2Space) := by
    ext z; simp [H1Submodule]
  rw [h_eq]
  exact isClosed_iInter fun φ => (innerSL ℝ (testVec ⟨φ.1, φ.2.1⟩)).isClosed_ker

instance : CompleteSpace H1Submodule := isClosed_H1Submodule.completeSpace_coe

lemma mem_H1Submodule_iff (z : H2Space) :
    z ∈ H1Submodule ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
        (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * deriv φ x) +
          (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * φ x) = 0 := by
  simp only [H1Submodule, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, Subtype.forall]
  have h_eq : ∀ φ : ℝ → ℝ, ∀ hφ : ContDiff ℝ 1 φ,
      ⟪testVec ⟨φ, hφ⟩, z⟫ = (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * deriv φ x) +
        (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * φ x) := fun φ hφ => by
    rw [real_inner_comm, inner_H2Space_eq]
    have h_c1 : (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * (WithLp.ofLp (testVec ⟨φ, hφ⟩)).1 x) =
        ∫ x in (0 : ℝ)..1, (WithLp.ofLp z).1 x * deriv φ x := integral_01_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp
        (memLp_two_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn)] with x hx
      dsimp [testVec]; rw [hx])
    have h_c2 : (∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * (WithLp.ofLp (testVec ⟨φ, hφ⟩)).2 x) =
        ∫ x in (0 : ℝ)..1, (WithLp.ofLp z).2 x * φ x := integral_01_congr_ae (by
      filter_upwards [MemLp.coeFn_toLp
        (memLp_two_of_continuousOn hφ.continuous.continuousOn)] with x hx
      dsimp [testVec]; rw [hx])
    rw [h_c1, h_c2]
  exact ⟨fun h φ hφ hsupp hsub => h_eq φ hφ ▸ h φ ⟨hφ, hsupp, hsub⟩,
    fun h φ hφ => (h_eq φ hφ.1).trans (h φ hφ.1 hφ.2.1 hφ.2.2)⟩

lemma mem_H1Submodule_of_weakDeriv {v v' : ℝ → ℝ}
    (hv : MemLp v 2 μI) (hv' : MemLp v' 2 μI)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) :
    WithLp.toLp 2 (hv.toLp v, hv'.toLp v') ∈ H1Submodule := by
  rw [mem_H1Submodule_iff]
  intro φ hφ hφ_supp hφ_sub
  have h_c1 : (∫ x in (0 : ℝ)..1,
      (WithLp.ofLp (WithLp.toLp 2 (hv.toLp v, hv'.toLp v'))).1 x * deriv φ x) =
      ∫ x in (0 : ℝ)..1, v x * deriv φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp hv] with x hx using by rw [hx])
  have h_c2 : (∫ x in (0 : ℝ)..1,
      (WithLp.ofLp (WithLp.toLp 2 (hv.toLp v, hv'.toLp v'))).2 x * φ x) =
      ∫ x in (0 : ℝ)..1, v' x * φ x := integral_01_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp hv'] with x hx using by rw [hx])
  linarith [hweak φ hφ hφ_supp hφ_sub]

lemma extract_H1Submodule {z : H2Space} (hz : z ∈ H1Submodule) :
    ∃ u : ℝ → ℝ,
      let u' : ℝ → ℝ := (WithLp.ofLp z).2
      ContinuousOn u (Icc (0 : ℝ) 1) ∧ MemLp u 2 μI ∧ MemLp u' 2 μI ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
          ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
        ((WithLp.ofLp z).1 : ℝ → ℝ) =ᵐ[μI] u := by
  have hz_iff := (mem_H1Submodule_iff z).mp hz
  have hu1_lp : MemLp ((WithLp.ofLp z).1 : ℝ → ℝ) 2 μI := Lp.memLp (WithLp.ofLp z).1
  have hu2_lp : MemLp ((WithLp.ofLp z).2 : ℝ → ℝ) 2 μI := Lp.memLp (WithLp.ofLp z).2
  have hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
      ∫ x in (0 : ℝ)..1, ((WithLp.ofLp z).1 : ℝ → ℝ) x * deriv φ x =
        -∫ x in (0 : ℝ)..1, ((WithLp.ofLp z).2 : ℝ → ℝ) x * φ x := fun φ hφ hsupp hsub => by
    linarith [hz_iff φ hφ hsupp hsub]
  obtain ⟨u, hu_cont, hu_ae, _⟩ :=
    (interval_sobolev_continuous_representative zero_lt_one one_le_two hu1_lp hu2_lp hw).1
  have hu_lp : MemLp u 2 μI := memLp_two_of_continuousOn hu_cont
  refine ⟨u, hu_cont, hu_lp, hu2_lp, fun φ hφ hsupp hsub => ?_, hu_ae⟩
  have hcongr : (∫ x in (0 : ℝ)..1, u x * deriv φ x) =
      ∫ x in (0 : ℝ)..1, ((WithLp.ofLp z).1 : ℝ → ℝ) x * deriv φ x :=
    integral_01_congr_ae (by filter_upwards [hu_ae] with x hx using by rw [hx])
  rw [hcongr]
  exact hw φ hφ hsupp hsub

/-! ### Bounded Multiplication Operators on `L²(0, 1)` and Poincaré Estimate -/

/-- Multiplication by a continuous function on `[0, 1]`, as a linear map on `L²(0, 1)`. -/
def mulLpLinearMap (m : ℝ → ℝ) (hm : ContinuousOn m (Icc (0 : ℝ) 1)) :
    Lp ℝ 2 μI →ₗ[ℝ] Lp ℝ 2 μI where
  toFun g := (memLp_two_mul_continuousOn hm (Lp.memLp g)).toLp (fun x => m x * g x)
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp (g₁ + g₂))),
      Lp.coeFn_add (memLp_two_mul_continuousOn hm (Lp.memLp g₁) |>.toLp _)
        (memLp_two_mul_continuousOn hm (Lp.memLp g₂) |>.toLp _),
      MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp g₁)),
      MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp g₂)),
      Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hg
    rw [h12, hg, Pi.add_apply, hadd, Pi.add_apply, h1, h2]
    ring
  map_smul' c g := by
    simp only [RingHom.id_apply]
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((memLp_two_mul_continuousOn hm (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp g)),
      Lp.coeFn_smul c g] with x hcg hsmul hg hcs
    rw [hcg, hcs, Pi.smul_apply, smul_eq_mul, hsmul, Pi.smul_apply, smul_eq_mul, hg]
    ring

/-- Multiplication by a continuous function on `[0, 1]`, as a bounded operator on `L²(0, 1)`. -/
def mulLpCLM (m : ℝ → ℝ) (hm : ContinuousOn m (Icc (0 : ℝ) 1)) :
    Lp ℝ 2 μI →L[ℝ] Lp ℝ 2 μI :=
  (mulLpLinearMap m hm).mkContinuous
    (max (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hm)) 0) fun g => by
      have hC_spec := Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hm)
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp g)),
        ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
      have hC : |m x| ≤ max (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hm)) 0 :=
        (Real.norm_eq_abs _ ▸ hC_spec x (Ioo_subset_Icc_self hx_mem)).trans (le_max_left _ _)
      dsimp [mulLpLinearMap]
      rw [hx, abs_mul]
      exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)

lemma mulLpCLM_coeFn (m : ℝ → ℝ) (hm : ContinuousOn m (Icc (0 : ℝ) 1))
    (g : Lp ℝ 2 μI) :
    (mulLpCLM m hm g : ℝ → ℝ) =ᵐ[μI] fun x => m x * g x := by
  rw [mulLpCLM, LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp (memLp_two_mul_continuousOn hm (Lp.memLp g))

lemma inner_mulLpCLM_eq (m : ℝ → ℝ) (hm : ContinuousOn m (Icc (0 : ℝ) 1))
    (g h : Lp ℝ 2 μI) :
    ⟪mulLpCLM m hm g, h⟫ = ∫ x in (0 : ℝ)..1, m x * g x * h x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [mulLpCLM_coeFn m hm g] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  ring

lemma poincare_sq_primitive0 {g : ℝ → ℝ} (hg : MemLp g 2 μI) :
    ∫ x in (0 : ℝ)..1, (primitive0 g x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  have hg_int : Integrable g μI := integrable_of_memLp_two hg
  have hg_norm_iv : IntervalIntegrable (fun s => ‖g s‖) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg_int.norm
  let I : ℝ := ∫ s in (0 : ℝ)..1, ‖g s‖
  have hI_nonneg : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hI_sq : I ^ 2 ≤ ∫ s in (0 : ℝ)..1, g s ^ 2 := by
    have hg_sq := intervalIntegrable_sq_of_memLp_two hg
    have h1 := hg_sq.sub (hg_norm_iv.const_mul (2 * I))
    have h2 : IntervalIntegrable (fun _ => I ^ 2) volume 0 1 := intervalIntegrable_const
    have h_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (‖g s‖ - I) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h_expand : (∫ s in (0 : ℝ)..1, (‖g s‖ - I) ^ 2) =
        (∫ s in (0 : ℝ)..1, g s ^ 2) - 2 * I * I + I ^ 2 := by
      have heq : (fun s => (‖g s‖ - I) ^ 2) =
          fun s => (g s ^ 2 - 2 * I * ‖g s‖) + I ^ 2 := by
        ext s
        have hnsq : ‖g s‖ ^ 2 = g s ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        linarith [show (‖g s‖ - I) ^ 2 = ‖g s‖ ^ 2 - 2 * I * ‖g s‖ + I ^ 2 by ring]
      rw [heq, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_sub hg_sq (hg_norm_iv.const_mul (2 * I)),
        intervalIntegral.integral_const_mul]
      simp [I]
    linarith
  have hpt_sq : ∀ x ∈ Icc (0 : ℝ) 1, (primitive0 g x) ^ 2 ≤ I ^ 2 := fun x hx => by
    have habs : |primitive0 g x| ≤ I := by
      dsimp [primitive0, I]
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
      have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 hx.2⟩
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
          hsub.eventuallyLE)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hI_nonneg])
  calc ∫ x in (0 : ℝ)..1, (primitive0 g x) ^ 2
      ≤ ∫ _ in (0 : ℝ)..1, I ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_sq_of_memLp_two
            (memLp_two_of_continuousOn (continuousOn_primitive0 hg_int)))
          intervalIntegrable_const hpt_sq
    _ = I ^ 2 := by simp
    _ ≤ ∫ s in (0 : ℝ)..1, g s ^ 2 := hI_sq

/-! ### Weak existence -/

/-- **Weak Sturm–Liouville Dirichlet Solution, Continuous Coefficient** (Brezis, *Functional
Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.4, Example 2, printed
pp. 223–224, equations (18)–(19);
`Interval-Sturm-Liouville-Dirichlet-Weak-Solution`).
For `p` continuous on `[0, 1]` with `p ≥ α > 0`, `q` continuous on `[0, 1]` with `q ≥ 0`, and
`f ∈ L²(0, 1)`, there exists a unique `u ∈ H₀¹(0, 1)` (continuous on `[0, 1]` with `u(0) = u(1) = 0`
and weak derivative `u' ∈ L²(0, 1)`) solving `∫₀¹ p u' v' + ∫₀¹ q u v = ∫₀¹ f v` for all
`v ∈ H₀¹(0, 1)`, and `u` minimizes `½ ∫₀¹ (p v'² + q v²) - ∫₀¹ f v` over `H₀¹(0, 1)`. -/
theorem interval_sturm_liouville_weak_solution_of_continuousOn {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp_cont : ContinuousOn p (Set.Icc 0 1)) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧ MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * u' x ^ 2 + q x * u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * v' x ^ 2 + q x * v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ w w' : ℝ → ℝ,
          ContinuousOn w (Set.Icc 0 1) → w 0 = 0 → w 1 = 0 →
          MemLp w 2 (volume.restrict (Set.Ioo 0 1)) → MemLp w' 2 (volume.restrict (Set.Ioo 0 1)) →
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, w' x * φ x) →
          (∫ x in (0 : ℝ)..1, p x * v' x * w' x) + (∫ x in (0 : ℝ)..1, q x * v x * w x) =
            ∫ x in (0 : ℝ)..1, f x * w x) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ v' =ᵐ[volume.restrict (Set.Ioo 0 1)] u') := by
  let equivProd :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μI) (Lp ℝ 2 μI)).toContinuousLinearMap
  let proj1 : H01Submodule →L[ℝ] Lp ℝ 2 μI :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μI) (Lp ℝ 2 μI)).comp (equivProd.comp H01Submodule.subtypeL)
  let proj2 : H01Submodule →L[ℝ] Lp ℝ 2 μI :=
    (ContinuousLinearMap.snd ℝ (Lp ℝ 2 μI) (Lp ℝ 2 μI)).comp (equivProd.comp H01Submodule.subtypeL)
  let B : H01Submodule →L[ℝ] H01Submodule →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp ((mulLpCLM p hp_cont).comp proj2) proj2 +
      (innerSL ℝ).bilinearComp ((mulLpCLM q hq).comp proj1) proj1
  have hB_apply : ∀ z w : H01Submodule,
      B z w = (∫ x in (0 : ℝ)..1, p x * (WithLp.ofLp (z : H2Space)).2 x *
          (WithLp.ofLp (w : H2Space)).2 x) +
        (∫ x in (0 : ℝ)..1, q x * (WithLp.ofLp (z : H2Space)).1 x *
          (WithLp.ofLp (w : H2Space)).1 x) := fun z w => by
    change ⟪mulLpCLM p hp_cont (WithLp.ofLp (z : H2Space)).2, (WithLp.ofLp (w : H2Space)).2⟫ +
        ⟪mulLpCLM q hq (WithLp.ofLp (z : H2Space)).1, (WithLp.ofLp (w : H2Space)).1⟫ = _
    rw [inner_mulLpCLM_eq, inner_mulLpCLM_eq]
  have hCoercive : IsCoercive B := by
    refine ⟨α / 2, by positivity, fun z => ?_⟩
    obtain ⟨_, _, _, hu_z, hu'_z, _, hu_z_ae⟩ := extract_H01Submodule z.2
    have hnorm_sq : ‖z‖ * ‖z‖ =
        (∫ x in (0 : ℝ)..1, (primitive0 ((WithLp.ofLp (z : H2Space)).2) x) ^ 2) +
          (∫ x in (0 : ℝ)..1, ((WithLp.ofLp (z : H2Space)).2 x) ^ 2) := by
      rw [← real_inner_self_eq_norm_mul_norm]
      change ⟪(z : H2Space), (z : H2Space)⟫ = _
      rw [inner_H2Space_eq]
      congr 1
      · refine integral_01_congr_ae ?_
        filter_upwards [hu_z_ae] with x hx
        rw [hx, sq]
      · exact intervalIntegral.integral_congr fun x _ => (sq _).symm
    have hpoinc := poincare_sq_primitive0 hu'_z
    have hp_lo : α * (∫ x in (0 : ℝ)..1, ((WithLp.ofLp (z : H2Space)).2 x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, p x * (WithLp.ofLp (z : H2Space)).2 x *
          (WithLp.ofLp (z : H2Space)).2 x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_sq_of_memLp_two hu'_z).const_mul α)
        (intervalIntegrable_weighted_mul hp_cont hu'_z hu'_z) fun x hx => ?_
      have hpx := hp_coer x hx
      have hsq : 0 ≤ ((WithLp.ofLp (z : H2Space)).2 x) ^ 2 := sq_nonneg _
      calc α * ((WithLp.ofLp (z : H2Space)).2 x) ^ 2
          ≤ p x * ((WithLp.ofLp (z : H2Space)).2 x) ^ 2 := mul_le_mul_of_nonneg_right hpx hsq
        _ = p x * (WithLp.ofLp (z : H2Space)).2 x * (WithLp.ofLp (z : H2Space)).2 x := by ring
    have hq_lo : 0 ≤ ∫ x in (0 : ℝ)..1, q x * (WithLp.ofLp (z : H2Space)).1 x *
        (WithLp.ofLp (z : H2Space)).1 x := by
      refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
      have hqx := hq_nonneg x hx
      have hsq : 0 ≤ ((WithLp.ofLp (z : H2Space)).1 x) ^ 2 := sq_nonneg _
      have heq : q x * (WithLp.ofLp (z : H2Space)).1 x * (WithLp.ofLp (z : H2Space)).1 x =
          q x * ((WithLp.ofLp (z : H2Space)).1 x) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg hqx hsq
    rw [hB_apply]
    nlinarith
  let fVec : H2Space := WithLp.toLp 2 (hf.toLp f, 0)
  let rhs : H01Submodule →L[ℝ] ℝ := (innerSL ℝ fVec).comp H01Submodule.subtypeL
  let z₀ : H01Submodule :=
    hCoercive.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H01Submodule).symm rhs)
  have hz₀_eq : ∀ vz : H01Submodule, B z₀ vz = rhs vz := fun vz => by
    have h1 := hCoercive.continuousLinearEquivOfBilin.apply_symm_apply
      ((InnerProductSpace.toDual ℝ H01Submodule).symm rhs)
    have h2 := congr_arg (fun w : H01Submodule => ⟪w, vz⟫) h1
    rwa [IsCoercive.continuousLinearEquivOfBilin_apply,
      InnerProductSpace.toDual_symm_apply] at h2
  let u' : ℝ → ℝ := (WithLp.ofLp (z₀ : H2Space)).2
  let u : ℝ → ℝ := primitive0 u'
  obtain ⟨hu_cont, hu0, hu1, hu, hu', hu_weak, hu_ae⟩ := extract_H01Submodule z₀.2
  change ContinuousOn u (Icc 0 1) at hu_cont
  change u 0 = 0 at hu0
  change u 1 = 0 at hu1
  change MemLp u 2 μI at hu
  change MemLp u' 2 μI at hu'
  have h_weak_eq : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → v 0 = 0 → v 1 = 0 → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x := by
    intro v v' hv_cont hv0 hv1 hv hv' hv_weak
    let vz : H01Submodule := ⟨WithLp.toLp 2 (hv.toLp v, hv'.toLp v'),
      mem_H01Submodule_of_weakDeriv_zero_boundary hv_cont hv0 hv1 hv hv' hv_weak⟩
    have h_app := hz₀_eq vz
    rw [hB_apply] at h_app
    have h_rhs : rhs vz = ∫ x in (0 : ℝ)..1, f x * v x := by
      change ⟪fVec, (vz : H2Space)⟫ = _
      rw [WithLp.prod_inner_apply]
      change ⟪hf.toLp f, hv.toLp v⟫ + ⟪(0 : Lp ℝ 2 μI), hv'.toLp v'⟫ = _
      rw [inner_zero_left, add_zero, L2.inner_def,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hv] with x hfx hvx
      simp [RCLike.inner_apply, hfx, hvx, mul_comm]
    have h_lhs1 : (∫ x in (0 : ℝ)..1, p x * (WithLp.ofLp (z₀ : H2Space)).2 x *
        (WithLp.ofLp (vz : H2Space)).2 x) = ∫ x in (0 : ℝ)..1, p x * u' x * v' x :=
      integral_01_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hv'] with x hv'x
        change p x * u' x * (hv'.toLp v' : ℝ → ℝ) x = _
        rw [hv'x])
    have h_lhs2 : (∫ x in (0 : ℝ)..1, q x * (WithLp.ofLp (z₀ : H2Space)).1 x *
        (WithLp.ofLp (vz : H2Space)).1 x) = ∫ x in (0 : ℝ)..1, q x * u x * v x :=
      integral_01_congr_ae (by
        filter_upwards [hu_ae, MemLp.coeFn_toLp hv] with x hux hvx
        change q x * ((WithLp.ofLp (z₀ : H2Space)).1 : ℝ → ℝ) x * (hv.toLp v : ℝ → ℝ) x = _
        rw [hux, hvx])
    linarith
  refine ⟨u, u', hu_cont, hu0, hu1, hu, hu', hu_weak, ?_, ?_⟩
  · intro v v' hv_cont hv0 hv1 hv hv' hv_weak
    refine ⟨h_weak_eq v v' hv_cont hv0 hv1 hv hv' hv_weak, ?_⟩
    have h_eq_diff := h_weak_eq (fun x => v x - u x) (fun x => v' x - u' x)
      (hv_cont.sub hu_cont) (by rw [hv0, hu0, sub_self]) (by rw [hv1, hu1, sub_self])
      (hv.sub hu) (hv'.sub hu') (weakDeriv_sub hv hv' hu hu' hv_weak hu_weak)
    have hpu'v' := intervalIntegrable_weighted_mul hp_cont hu' hv'
    have hpu'u' := intervalIntegrable_weighted_sq hp_cont hu'
    have hpv'v' := intervalIntegrable_weighted_sq hp_cont hv'
    have hquv := intervalIntegrable_weighted_mul hq hu hv
    have hquu := intervalIntegrable_weighted_sq hq hu
    have hqvv := intervalIntegrable_weighted_sq hq hv
    have h_diff_nonneg :
        0 ≤ ∫ x in (0 : ℝ)..1, (p x * (v' x - u' x) ^ 2 + q x * (v x - u x) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        add_nonneg (mul_nonneg (le_trans hα.le (hp_coer x hx)) (sq_nonneg _))
          (mul_nonneg (hq_nonneg x hx) (sq_nonneg _))
    have h_alg1 : (∫ x in (0 : ℝ)..1, p x * u' x * (v' x - u' x)) =
        (∫ x in (0 : ℝ)..1, p x * u' x * v' x) - ∫ x in (0 : ℝ)..1, p x * u' x ^ 2 := by
      rw [← intervalIntegral.integral_sub hpu'v' hpu'u']
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_alg2 : (∫ x in (0 : ℝ)..1, q x * u x * (v x - u x)) =
        (∫ x in (0 : ℝ)..1, q x * u x * v x) - ∫ x in (0 : ℝ)..1, q x * u x ^ 2 := by
      rw [← intervalIntegral.integral_sub hquv hquu]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_alg3 := integral_mul_sub_of_memLp_two hf hv hu
    have h_alg4 : (∫ x in (0 : ℝ)..1, (p x * (v' x - u' x) ^ 2 + q x * (v x - u x) ^ 2)) =
        (∫ x in (0 : ℝ)..1, (p x * v' x ^ 2 + q x * v x ^ 2)) +
          (∫ x in (0 : ℝ)..1, (p x * u' x ^ 2 + q x * u x ^ 2)) -
          2 * ((∫ x in (0 : ℝ)..1, p x * u' x * v' x) +
            (∫ x in (0 : ℝ)..1, q x * u x * v x)) := by
      have hu2 := hpu'u'.add hquu
      have hv2 := hpv'v'.add hqvv
      have huv := hpu'v'.add hquv
      rw [← intervalIntegral.integral_add hpu'v' hquv, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hv2 hu2,
        ← intervalIntegral.integral_sub (hv2.add hu2) (huv.const_mul 2)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_split_u := intervalIntegral.integral_add hpu'u' hquu
    linarith
  · intro v v' hv_cont hv0 hv1 hv hv' hv_weak hv_sol
    have hw_sub : MemLp (fun x => v x - u x) 2 μI := hv.sub hu
    have hw'_sub : MemLp (fun x => v' x - u' x) 2 μI := hv'.sub hu'
    have hw_sub_weak := weakDeriv_sub hv hv' hu hu' hv_weak hu_weak
    have h_u_test := h_weak_eq (fun x => v x - u x) (fun x => v' x - u' x)
      (hv_cont.sub hu_cont) (by rw [hv0, hu0, sub_self]) (by rw [hv1, hu1, sub_self])
      hw_sub hw'_sub hw_sub_weak
    have h_v_test := hv_sol (fun x => v x - u x) (fun x => v' x - u' x)
      (hv_cont.sub hu_cont) (by rw [hv0, hu0, sub_self]) (by rw [hv1, hu1, sub_self])
      hw_sub hw'_sub hw_sub_weak
    have h_p_diff : (∫ x in (0 : ℝ)..1, p x * (v' x - u' x) ^ 2) =
        (∫ x in (0 : ℝ)..1, p x * v' x * (v' x - u' x)) -
          ∫ x in (0 : ℝ)..1, p x * u' x * (v' x - u' x) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_weighted_mul hp_cont hv' hw'_sub)
        (intervalIntegrable_weighted_mul hp_cont hu' hw'_sub)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_q_diff : (∫ x in (0 : ℝ)..1, q x * (v x - u x) ^ 2) =
        (∫ x in (0 : ℝ)..1, q x * v x * (v x - u x)) -
          ∫ x in (0 : ℝ)..1, q x * u x * (v x - u x) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_weighted_mul hq hv hw_sub)
        (intervalIntegrable_weighted_mul hq hu hw_sub)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    have h_q_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, q x * (v x - u x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx =>
        mul_nonneg (hq_nonneg x hx) (sq_nonneg _)
    have h_p_lo : α * (∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, p x * (v' x - u' x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_sq_of_memLp_two hw'_sub).const_mul α)
        (intervalIntegrable_weighted_sq hp_cont hw'_sub) fun x hx =>
          mul_le_mul_of_nonneg_right (hp_coer x hx) (sq_nonneg _)
    have h_sq_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h_sq_zero : ∫ x in (0 : ℝ)..1, (v' x - u' x) ^ 2 = 0 := by nlinarith
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h_sq_zero
    have h_int_sq : Integrable (fun x => (v' x - u' x) ^ 2) μI := by
      convert hw'_sub.integrable_mul hw'_sub using 1
      ext x; exact sq (v' x - u' x)
    have h_ae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (v' x - u' x)) h_int_sq).mp h_sq_zero
    have hv'_ae : v' =ᵐ[μI] u' := by
      filter_upwards [h_ae_sq] with x hx using sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hv_eq := ftc_of_weakDeriv hv_cont hv' hv_weak
    exact ⟨fun x hx => by
      rw [hv_eq x hx, hv0, zero_add]
      exact primitive0_eq_of_ae_eq hv'_ae hx, hv'_ae⟩

end PDEBase.Elliptic
