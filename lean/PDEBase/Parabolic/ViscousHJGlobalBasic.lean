/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularityHJ

/-!
# Tools for the second-derivative bound and the continuation of viscous Hamilton–Jacobi solutions

First file of the packet `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` (items 2 and 3, stage 3).  The plan is
in `ViscousHJGlobalSecond.lean` (second-derivative bounds) and `ViscousHJGlobalContinue.lean`
(continuation).  This file collects the elementary tools they share:

* `norm_heatDuhamelBoundedGrad_le_integral_meas`: the gradient bound of the Duhamel integral
  `‖D ∫₀ᵗ S(t - s) h(s) ds‖ ≤ c₁ ∫₀ᵗ (ε (t - s))^{-1/2} m(s) ds` for a *measurable* bounded
  majorant `m` of the slices of `h` (the library's version needs `m` continuous; the sup in `x`
  of `‖D²u(·, s)‖` is only lower semicontinuous in `s`);
* `norm_lamDeriv_apply_le`: the size of the `x`-derivative of the forcing `-(λ u + H(x, Du))`;
* `IsHeatRegular.mono`, `IsClosedHJSolution.mono`, `IsClosedHJSolution.shift0`: restriction in
  time and translation in time of a classical solution on `ℝⁿ × [0, T]`;
* `secondSup`: the supremum in `x` of `‖D²u(x, s)‖`, a measurable function of `s`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators Interval

noncomputable section

namespace PDEBase.Parabolic

section DuhamelMeasurable

variable {n : ℕ} {ε : ℝ} {h : Eucl n × ℝ → ℝ} {a b : ℝ}

/-- `‖D v(x, t)‖ ≤ c₁ ∫₀ᵗ (ε (t - s))^{-1/2} m(s) ds` when `‖h(·, s)‖ ≤ m(s)` for `0 < s ≤ t`,
with `m` measurable and bounded on `[0, t]` (`c₁ = 2^{n/2}`).  This is
`norm_heatDuhamelBoundedGrad_le_integral` with `m` only measurable, and the same proof. -/
theorem norm_heatDuhamelBoundedGrad_le_integral_meas (hε : 0 < ε) (hh : IsSingularForcing h a b)
    {m : ℝ → ℝ} (hm : Measurable m) {t : ℝ} (ht : 0 < t)
    (hmb : ∃ Mm : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ‖m s‖ ≤ Mm)
    (hmh : ∀ y s, 0 < s → s ≤ t → ‖h (y, s)‖ ≤ m s) (x : Eucl n) :
    ‖heatDuhamelBoundedGrad ε h x t‖ ≤
      2 ^ ((n : ℝ) / 2) * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
  have hεt : 0 < ε * t := mul_pos hε ht
  set c₁ : ℝ := 2 ^ ((n : ℝ) / 2) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  obtain ⟨Mm, hMm⟩ := hmb
  set g : ℝ → ℝ := fun u => c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u)) with hg
  have hgint : IntervalIntegrable g volume 0 1 := by
    have hdom : IntervalIntegrable (fun u : ℝ => c₁ * Mm * (ε * t) ^ (-(1 / 2 : ℝ)) *
        u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegrable_rpow_neg' (1 / 2) (by norm_num)).const_mul _
    refine hdom.mono_fun' ?_ ?_
    · have : Measurable g := by
        simp only [hg]
        exact (measurable_const.mul
          ((measurable_const.mul (measurable_const.mul measurable_id)).pow_const _)).mul
          (hm.comp (measurable_const.mul (measurable_const.sub measurable_id)))
      exact this.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      have hmt : ‖m (t * (1 - u))‖ ≤ Mm :=
        hMm _ ⟨mul_nonneg ht.le hu1, by nlinarith [mul_pos ht hu.1]⟩
      have e2 : (ε * (t * u)) ^ (-(1 / 2 : ℝ)) = (ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
        rw [← mul_assoc, Real.mul_rpow hεt.le hu.1.le]
      have hp : 0 ≤ (ε * (t * u)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg (mul_pos hε (mul_pos ht hu.1)).le _
      have hu0 : 0 < u := hu.1
      rw [hg]
      show ‖c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u))‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hc₁0, Real.norm_of_nonneg hp, e2]
      have := mul_le_mul_of_nonneg_left hmt (by positivity :
        0 ≤ c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
      calc c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) * ‖m (t * (1 - u))‖
          ≤ c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) * Mm := this
        _ = _ := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (μ := volume)
    (f := fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
    (g := g) zero_le_one
    (ae_Ioc_of_Ioo (fun u hu => by
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hs : 0 < t * (1 - u) := mul_pos ht hu1
      have hst : t * (1 - u) ≤ t := by nlinarith [hu.1]
      have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
      obtain ⟨-, hn⟩ := heatCauchy_fderiv_norm_le (hh.slice_cont hs)
        (fun y => hmh y _ hs hst) x hθ
      refine hn.trans (le_of_eq ?_)
      show 2 ^ ((n : ℝ) / 2) / √(ε * (t * u)) * m (t * (1 - u)) =
        c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u))
      rw [← sqrt_inv_eq_rpow hθ, hc₁, div_eq_mul_inv])) hgint
  have hsub : t * ∫ u in (0 : ℝ)..1, g u =
      c₁ * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
    have h1 : ∫ u in (0 : ℝ)..1, g u = t⁻¹ * ∫ r in (0 : ℝ)..t,
        c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r) := by
      have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (fun r : ℝ => c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r)) ht.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at this
      rw [← this]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      simp only [hg]
      rw [mul_sub, mul_one]
    have h2 : ∫ r in (0 : ℝ)..t, c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r) =
        ∫ s in (0 : ℝ)..t, c₁ * (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun s : ℝ => c₁ * (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s) t
      simp only [sub_self, sub_zero, sub_sub_cancel] at this
      exact this
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  unfold heatDuhamelBoundedGrad
  rw [norm_smul, Real.norm_of_nonneg ht.le, ← hsub]
  exact mul_le_mul_of_nonneg_left hle ht.le

end DuhamelMeasurable

section LamDeriv

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

/-- `‖D_x(-(λ u + H(x, Du))) · e‖ ≤ ‖e‖ (λ R + C₁ max (1, ‖D²u‖))` when `‖Du‖ ≤ R` and
`‖DH‖ ≤ C₁` on `ℝⁿ × B(0, R)`: the size of the forcing of the equation of `∂_e u`.  Here
`ℓ = Du(x)` and `Qm = D²u(x)`. -/
theorem norm_lamDeriv_apply_le {lam R C0 C1 C2 : ℝ} (hlam : 0 ≤ lam)
    (hb : HamBounds H R C0 C1 C2) {x : Eucl n} {ℓ : Eucl n →L[ℝ] ℝ}
    {Qm : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)} (hℓ : ‖ℓ‖ ≤ R) (e : Eucl n) :
    ‖lamDeriv lam H x ℓ Qm e‖ ≤ ‖e‖ * (lam * R + C1 * max 1 ‖Qm‖) := by
  set M := fderiv ℝ (hamF H) (x, rieszSymm n ℓ) with hM
  have h1 : lamDeriv lam H x ℓ Qm e = -(lam * ℓ e) - M (e, rieszSymm n (Qm e)) := by
    unfold lamDeriv forcingDeriv
    simp [jacHam, hM]
    ring
  have hMn : ‖M‖ ≤ C1 := (hb x (rieszSymm n ℓ) (by rw [norm_rieszSymm]; exact hℓ)).2.1
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans hMn
  have hQe : ‖rieszSymm n (Qm e)‖ ≤ ‖Qm‖ * ‖e‖ := by
    rw [norm_rieszSymm]; exact ContinuousLinearMap.le_opNorm _ _
  have hpair : ‖(e, rieszSymm n (Qm e))‖ ≤ ‖e‖ * max 1 ‖Qm‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
    · calc ‖rieszSymm n (Qm e)‖ ≤ ‖Qm‖ * ‖e‖ := hQe
        _ ≤ max 1 ‖Qm‖ * ‖e‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ = ‖e‖ * max 1 ‖Qm‖ := mul_comm _ _
  have hR : 0 ≤ R := (norm_nonneg _).trans hℓ
  have hl : ‖lam * ℓ e‖ ≤ ‖e‖ * (lam * R) := by
    rw [norm_mul, Real.norm_of_nonneg hlam]
    calc lam * ‖ℓ e‖ ≤ lam * (‖ℓ‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hlam
      _ ≤ lam * (R * ‖e‖) := by gcongr
      _ = ‖e‖ * (lam * R) := by ring
  have hm : ‖M (e, rieszSymm n (Qm e))‖ ≤ C1 * (‖e‖ * max 1 ‖Qm‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hMn hpair (norm_nonneg _) hC1)
  rw [h1]
  calc ‖-(lam * ℓ e) - M (e, rieszSymm n (Qm e))‖
      ≤ ‖-(lam * ℓ e)‖ + ‖M (e, rieszSymm n (Qm e))‖ := norm_sub_le _ _
    _ ≤ ‖e‖ * (lam * R) + C1 * (‖e‖ * max 1 ‖Qm‖) := by rw [norm_neg]; exact add_le_add hl hm
    _ = ‖e‖ * (lam * R + C1 * max 1 ‖Qm‖) := by ring

/-- `‖Q.flip e‖ ≤ ‖Q‖ ‖e‖`. -/
theorem norm_flip_apply_le (Q : Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) (e : Eucl n) :
    ‖Q.flip e‖ ≤ ‖Q‖ * ‖e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.flip_apply]
  calc ‖Q v e‖ ≤ ‖Q v‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Q‖ * ‖v‖ * ‖e‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Q‖ * ‖e‖ * ‖v‖ := by ring

end LamDeriv

section Restriction

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- Restricting a classical solution to a shorter time interval. -/
theorem IsHeatRegular.mono {T T' : ℝ} {u : Eucl n × ℝ → ℝ} (hTT : T' ≤ T)
    (hu : IsHeatRegular T u) : IsHeatRegular T' u where
  x_smooth t ht := hu.x_smooth t ⟨ht.1, ht.2.trans hTT⟩
  t_smooth x := (hu.t_smooth x).mono (Ioc_subset_Ioc_right hTT)
  dx_cont i := (hu.dx_cont i).mono (prod_mono subset_rfl (Ioc_subset_Ioc_right hTT))
  dxx_cont i j := (hu.dxx_cont i j).mono (prod_mono subset_rfl (Ioc_subset_Ioc_right hTT))
  dt_cont := by
    refine (hu.dt_cont.mono (prod_mono subset_rfl (Ioc_subset_Ioc_right hTT))).congr
      (fun p hp => ?_)
    have hp' : p.2 ∈ Ioc (0 : ℝ) T := ⟨hp.2.1, hp.2.2.trans hTT⟩
    exact ((((hu.t_smooth p.1).differentiableOn (by norm_num)) p.2 hp').hasDerivWithinAt.mono
      (Ioc_subset_Ioc_right hTT)).derivWithin (uniqueDiffOn_Ioc 0 T' p.2 hp.2)
  cont := hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right hTT))

/-- Restricting a classical solution on `ℝⁿ × [0, T]` to `ℝⁿ × [0, T']`, `T' ≤ T`. -/
theorem IsClosedHJSolution.mono {T T' A0 A1 A2 : ℝ} {u : Eucl n × ℝ → ℝ} (hTT : T' ≤ T)
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) : IsClosedHJSolution ε lam H T' u A0 A1 A2
    where
  heat := hu.heat.mono hTT
  smooth t ht := hu.smooth t ⟨ht.1, ht.2.trans hTT⟩
  eq p hp := hu.eq p ⟨hp.1, hp.2.1, hp.2.2.trans_le hTT⟩
  dx1_cont := hu.dx1_cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right hTT))
  dx2_cont := hu.dx2_cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right hTT))
  bound0 x t ht := hu.bound0 x t ⟨ht.1, ht.2.trans hTT⟩
  bound1 x t ht := hu.bound1 x t ⟨ht.1, ht.2.trans hTT⟩
  bound2 x t ht := hu.bound2 x t ⟨ht.1, ht.2.trans hTT⟩

/-- Translating a classical solution on `ℝⁿ × [0, T]` in time by `τ₀ ∈ [0, T)`: the equation does
not depend on `t`, so `(x, s) ↦ u(x, τ₀ + s)` is a classical solution on `ℝⁿ × [0, T - τ₀]` with
the same bounds. -/
theorem IsClosedHJSolution.shift0 {T A0 A1 A2 τ₀ : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) (hτ₀ : 0 ≤ τ₀) (hτ₀T : τ₀ < T) :
    IsClosedHJSolution ε lam H (T - τ₀) (fun p => u (p.1, τ₀ + p.2)) A0 A1 A2 := by
  rcases hτ₀.eq_or_lt with h0 | hpos
  · subst h0
    have e1 : (fun p : Eucl n × ℝ => u (p.1, 0 + p.2)) = u := funext fun p => by simp
    rw [e1, sub_zero]
    exact hu
  have hmC : ∀ s ∈ Icc (0 : ℝ) (T - τ₀), τ₀ + s ∈ Icc (0 : ℝ) T := fun s hs =>
    ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmapC : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Icc 0 (T - τ₀))
      (univ ×ˢ Icc 0 T) := fun p hp => ⟨trivial, hmC p.2 hp.2⟩
  have h1 : ContinuousOn (fun p : Eucl n × ℝ =>
      dx1 (fun q : Eucl n × ℝ => u (q.1, τ₀ + q.2)) p.1 p.2) (univ ×ˢ Icc 0 (T - τ₀)) :=
    hu.dx1_cont.comp hφ.continuousOn hmapC
  have h2 : ContinuousOn (fun p : Eucl n × ℝ =>
      dx2 (fun q : Eucl n × ℝ => u (q.1, τ₀ + q.2)) p.1 p.2) (univ ×ˢ Icc 0 (T - τ₀)) :=
    hu.dx2_cont.comp hφ.continuousOn hmapC
  have h3 := hu.heat.shift hpos hτ₀T
  have h4 : ∀ t ∈ Icc (0 : ℝ) (T - τ₀),
      ContDiff ℝ 2 (fun x => u (x, τ₀ + t)) := fun t ht => hu.smooth (τ₀ + t) (hmC t ht)
  have h5 : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) (T - τ₀),
      deriv (fun s => u (p.1, τ₀ + s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, τ₀ + p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u (p.1, τ₀ + p.2) + H p.1 (gradient (fun y => u (y, τ₀ + p.2)) p.1) = 0 := by
    intro p hp
    have h := hu.eq (p.1, τ₀ + p.2) ⟨trivial, by have := hp.2.1; linarith,
      by have := hp.2.2; linarith⟩
    have hd : deriv (fun s => u (p.1, τ₀ + s)) p.2 = deriv (fun s => u (p.1, s)) (τ₀ + p.2) :=
      deriv_comp_const_add (f := fun s => u (p.1, s)) τ₀ p.2
    rw [hd]
    exact h
  have h6 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖u (x, τ₀ + t)‖ ≤ A0 :=
    fun x t ht => hu.bound0 x (τ₀ + t) (hmC t ht)
  have h7 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖dx1 u x (τ₀ + t)‖ ≤ A1 :=
    fun x t ht => hu.bound1 x (τ₀ + t) (hmC t ht)
  have h8 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) (T - τ₀), ‖dx2 u x (τ₀ + t)‖ ≤ A2 :=
    fun x t ht => hu.bound2 x (τ₀ + t) (hmC t ht)
  exact ⟨h3, h4, h5, h1, h2, h6, h7, h8⟩

end Restriction

section SecondSup

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- `s ↦ sup_x ‖D²u(x, s)‖` (with the time clamped to `[0, T]`, so that it is defined for all
`s : ℝ`). -/
def secondSup (T : ℝ) (u : Eucl n × ℝ → ℝ) (s : ℝ) : ℝ :=
  ⨆ x : Eucl n, ‖dx2 u x (clampTime T s)‖

variable {T A0 A1 A2 : ℝ} {u : Eucl n × ℝ → ℝ}

theorem IsClosedHJSolution.bddAbove_dx2 (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) (hT : 0 ≤ T)
    (s : ℝ) : BddAbove (range fun x : Eucl n => ‖dx2 u x (clampTime T s)‖) :=
  ⟨A2, by rintro _ ⟨x, rfl⟩; exact hu.bound2 x _ (clampTime_mem hT s)⟩

theorem IsClosedHJSolution.le_secondSup (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (hT : 0 ≤ T) (x : Eucl n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ‖dx2 u x s‖ ≤ secondSup T u s := by
  calc ‖dx2 u x s‖ = ‖dx2 u x (clampTime T s)‖ := by rw [clampTime_of_mem hs]
    _ ≤ secondSup T u s := le_ciSup (hu.bddAbove_dx2 hT s) x

theorem IsClosedHJSolution.secondSup_nonneg (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (hT : 0 ≤ T) (s : ℝ) : 0 ≤ secondSup T u s :=
  (norm_nonneg _).trans (le_ciSup (hu.bddAbove_dx2 hT s) (0 : Eucl n))

theorem IsClosedHJSolution.secondSup_le_A2 (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (hT : 0 ≤ T) (s : ℝ) : secondSup T u s ≤ A2 :=
  ciSup_le fun x => hu.bound2 x _ (clampTime_mem hT s)

theorem IsClosedHJSolution.measurable_secondSup (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (hT : 0 ≤ T) : Measurable (secondSup T u) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_ciSup (f := fun (x : Eucl n) (s : ℝ) => ‖dx2 u x (clampTime T s)‖)
    (fun s => hu.bddAbove_dx2 hT s) (fun x => Continuous.lowerSemicontinuous ?_)
  have hc : Continuous (fun p : Eucl n × ℝ => dx2 u p.1 (clampTime T p.2)) :=
    continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx2 u p.1 p.2) hT hu.dx2_cont
  exact (hc.comp (continuous_const.prodMk continuous_id)).norm

end SecondSup

end PDEBase.Parabolic

end
