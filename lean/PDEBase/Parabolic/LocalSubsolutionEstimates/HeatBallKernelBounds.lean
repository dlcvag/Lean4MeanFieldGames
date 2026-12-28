/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatKernelIntegrals
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatKernelFacts

/-!
# Heat flow of a small bump: lower bound inside, upper bound near the boundary

For a continuous `g` with `0 ≤ g ≤ 1`, `g = 1` on a measurable set `E ⊆ ball 0 (1 / 32)` and
`g = 0` off `ball 0 (1 / 16)`, the heat flow `h τ x = ∫ Φ(x - y, τ) g(y) dy` satisfies, at a time
`s` that is small in terms of the dimension,

* `h s x ≥ vol(E) * m_low` for `‖x‖ ≤ 1 / 2`, and
* `h τ x ≤ vol(ball 0 (1 / 16)) * m_up` for `0 < τ ≤ s` and `‖x‖ = 1`,

where `m_up` is much smaller than `m_low`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- The Gaussian prefactor-times-exponential `τ ↦ (4 π τ)^(-n/2) exp (-c / τ)` is nondecreasing on
`(0, s]` when `n / 2 ≤ c / s`. -/
lemma gaussTail_mono {n : ℕ} {c s τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hτs : τ ≤ s)
    (hs : (n : ℝ) / 2 ≤ c / s) :
    (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-c / τ) ≤
      (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-c / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le hτ hτs
  set q : ℝ := s / τ with hq
  have hq1 : 1 ≤ q := (one_le_div hτ).mpr hτs
  have hq0 : 0 < q := by linarith
  have h4 : 4 * Real.pi * s = (4 * Real.pi * τ) * q := by
    rw [hq]; field_simp
  have hpow : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
      (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * (q ^ ((n : ℝ) / 2))⁻¹ := by
    rw [h4, Real.mul_rpow (by positivity) hq0.le,
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hq0.le]
  have h1 : q ≤ Real.exp (q - 1) := by linarith [Real.add_one_le_exp (q - 1)]
  have h2 : q ^ ((n : ℝ) / 2) ≤ Real.exp ((n / 2) * (q - 1)) := by
    calc q ^ ((n : ℝ) / 2) ≤ (Real.exp (q - 1)) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow hq0.le h1 (by positivity)
      _ = Real.exp ((q - 1) * ((n : ℝ) / 2)) := (Real.exp_mul _ _).symm
      _ = Real.exp ((n / 2) * (q - 1)) := by ring_nf
  have h3 : Real.exp ((n / 2) * (q - 1)) ≤ Real.exp ((c / s) * (q - 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (by linarith))
  have h5 : c / τ - c / s = (c / s) * (q - 1) := by
    rw [hq]; field_simp
  have h6 : q ^ ((n : ℝ) / 2) * Real.exp (-c / τ) ≤ Real.exp (-c / s) := by
    have : q ^ ((n : ℝ) / 2) ≤ Real.exp (c / τ - c / s) := by rw [h5]; exact h2.trans h3
    calc q ^ ((n : ℝ) / 2) * Real.exp (-c / τ)
        ≤ Real.exp (c / τ - c / s) * Real.exp (-c / τ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (-c / s) := by rw [← Real.exp_add]; congr 1; ring
  have hqp : 0 < q ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hq0 _
  rw [hpow]
  have hA : 0 < (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  calc (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-c / τ)
      = (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * (q ^ ((n : ℝ) / 2))⁻¹ *
          (q ^ ((n : ℝ) / 2) * Real.exp (-c / τ)) := by field_simp
    _ ≤ (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * (q ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-c / s) := by
        gcongr

/-- Heat kernel bound: for `‖z‖ ≤ R` the kernel is at least its value at radius `R`. -/
lemma hk_ge_of_norm_le {n : ℕ} {s R : ℝ} (hs : 0 < s) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ ≤ R) (hR : 0 ≤ R) :
    (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-R ^ 2 / (4 * s)) ≤ hk s z := by
  rw [hk_apply]
  gcongr

/-- Heat kernel bound: for `R ≤ ‖z‖` the kernel is at most its value at radius `R`. -/
lemma hk_le_of_le_norm {n : ℕ} {s R : ℝ} (hs : 0 < s) {z : EuclideanSpace ℝ (Fin n)}
    (hz : R ≤ ‖z‖) (hR : 0 ≤ R) :
    hk s z ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-R ^ 2 / (4 * s)) := by
  rw [hk_apply]
  gcongr

/-- A continuous bump `g` with `0 ≤ g ≤ 1`, equal to `1` on `E` and supported in `ball 0 (1 / 16)`.
-/
structure IsBump {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  cont : Continuous g
  nonneg : ∀ y, 0 ≤ g y
  le_one : ∀ y, g y ≤ 1
  eq_one : ∀ y ∈ E, g y = 1
  supp : ∀ y, g y ≠ 0 → ‖y‖ < 1 / 16

lemma IsBump.memLp {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) : MemLp g ⊤ volume :=
  memLp_top_of_bound hg.cont.aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg y)]; exact hg.le_one y)

/-- Lower bound for the heat flow of a bump at points of `closedBall 0 (1 / 2)`. -/
lemma heatCauchy_bump_lower {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) (hE : MeasurableSet E)
    (hEsub : E ⊆ ball 0 (1 / 32)) {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1 / 2) :
    (volume E).toReal *
        ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)))
      ≤ heatCauchy g x s := by
  have hEfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hEsub)
  have hint := heatCauchy_integrable hg.cont hg.memLp x hs
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n (x - y) s * g y :=
    Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_nonneg _ hs) (hg.nonneg y)
  have hker_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n (x - y) s) volume :=
    (integrable_heatKernel hs).comp_sub_left x
  calc (volume E).toReal * ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
        Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s)))
      = ∫ y in E, ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
          Real.exp (-(17 / 32 : ℝ) ^ 2 / (4 * s))) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ ∫ y in E, heatKernel n (x - y) s := by
        refine setIntegral_mono_on (integrableOn_const hEfin) hker_int.integrableOn hE
          fun y hy ↦ ?_
        have hy' : ‖y‖ ≤ 1 / 32 := (mem_ball_zero_iff.mp (hEsub hy)).le
        have hxy : ‖x - y‖ ≤ 17 / 32 := by
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ 17 / 32 := by linarith
        exact hk_ge_of_norm_le hs hxy (by norm_num)
    _ = ∫ y in E, heatKernel n (x - y) s * g y :=
        setIntegral_congr_fun hE fun y hy ↦ by simp [hg.eq_one y hy]
    _ ≤ ∫ y, heatKernel n (x - y) s * g y :=
        setIntegral_le_integral hint hnn
    _ = heatCauchy g x s := rfl

/-- Upper bound for the heat flow of a bump at points far from its support. -/
lemma heatCauchy_bump_upper {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) {s τ : ℝ} (hτ : 0 < τ) (hτs : τ ≤ s)
    (hsn : (n : ℝ) / 2 ≤ (15 / 16 : ℝ) ^ 2 / 4 / s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : 1 ≤ ‖x‖) :
    heatCauchy g x τ ≤ ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
      Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * s))) * (volume (ball (0 : EuclideanSpace ℝ (Fin n))
        (1 / 16))).toReal := by
  have hs : 0 < s := lt_of_lt_of_le hτ hτs
  have hzero : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16),
      heatKernel n (x - y) τ * g y = 0 := fun y hy ↦ by
    have : g y = 0 := by
      by_contra hne
      exact hy (mem_ball_zero_iff.mpr (hg.supp y hne))
    simp [this]
  have hrew : heatCauchy g x τ =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16), heatKernel n (x - y) τ * g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  rw [hrew]
  refine (le_abs_self _).trans ?_
  have := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (s := ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))
    (f := fun y ↦ heatKernel n (x - y) τ * g y)
    (C := (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * s)))
    measure_ball_lt_top (fun y hy ↦ by
      have hy' : ‖y‖ < 1 / 16 := mem_ball_zero_iff.mp hy
      have hxy : 15 / 16 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      have hker : heatKernel n (x - y) τ ≤ (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) *
          Real.exp (-(15 / 16 : ℝ) ^ 2 / (4 * τ)) := hk_le_of_le_norm hτ hxy (by norm_num)
      have hmono := gaussTail_mono (n := n) (c := (15 / 16 : ℝ) ^ 2 / 4) (s := s) (τ := τ)
        (by norm_num) hτ hτs hsn
      have e1 : -(15 / 16 : ℝ) ^ 2 / (4 * τ) = -((15 / 16 : ℝ) ^ 2 / 4) / τ := by
        field_simp
      have e2 : -(15 / 16 : ℝ) ^ 2 / (4 * s) = -((15 / 16 : ℝ) ^ 2 / 4) / s := by
        field_simp
      rw [e1] at hker
      rw [e2]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ hτ) (hg.nonneg y))]
      calc heatKernel n (x - y) τ * g y ≤ heatKernel n (x - y) τ * 1 :=
            mul_le_mul_of_nonneg_left (hg.le_one y) (heatKernel_nonneg _ hτ)
        _ ≤ _ := by rw [mul_one]; exact hker.trans hmono)
  rwa [Real.norm_eq_abs, Measure.real] at this

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
