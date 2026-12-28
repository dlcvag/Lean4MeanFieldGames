/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalCalculus

/-!
# Maximum Principle for the Neumann Problem on `(0, 1)`

This file formalizes the maximum principle and its immediate sign and `L^∞` corollaries for the
one-dimensional Neumann boundary value problem `-u'' + u = f` on `I = (0, 1)` in weak `H¹(0, 1)`
form, following Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 8.5 (the Dirichlet counterparts, Theorem 8.19 and Corollary 8.20, are in
`PDEBase.Elliptic.IntervalDirichlet`):

* `PDEBase.Elliptic.interval_neumann_maximum_principle` (Proposition 8.21, printed p. 230;
  `Interval-Neumann-Maximum-Principle`): essential upper and lower bounds on `[0, 1]` via
  Stampacchia truncation and the interval Sobolev chain rule
  `AnalysisBase.Sobolev.interval_sobolev_chain_rule`.
* `PDEBase.Elliptic.interval_neumann_sign` (Section 8.5, Corollary 8.20(i) Neumann counterpart /
  Proposition 8.21 sign consequence, printed p. 230; `Interval-Neumann-Sign`): nonnegativity and
  nonpositivity of `u` on `[0, 1]` from the almost-everywhere sign of `f`.
* `PDEBase.Elliptic.interval_neumann_linfty_bound` (Section 8.5, Corollary 8.20(ii) Neumann
  counterpart / Proposition 8.21 `L^∞` consequence, printed p. 230;
  `Interval-Neumann-Linfty-Bound`): pointwise bound `|u| ≤ M` from `|f| ≤ M` a.e. and the `L^∞`
  norm bound `‖u‖_{L^∞(0, 1)} ≤ ‖f‖_{L^∞(0, 1)}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEBase.Elliptic

private abbrev μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioo]⟩

private lemma intervalIntegrable_mul_of_memLp_two {a b : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) :
    IntervalIntegrable (fun x => a x * b x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (ha.integrable_mul hb)

private lemma integral_sub_mul_of_memLp_two {a b c : ℝ → ℝ}
    (ha : MemLp a 2 μI) (hb : MemLp b 2 μI) (hc : MemLp c 2 μI) :
    (∫ x in (0 : ℝ)..1, (a x - b x) * c x) =
      (∫ x in (0 : ℝ)..1, a x * c x) - ∫ x in (0 : ℝ)..1, b x * c x := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_of_memLp_two ha hc)
    (intervalIntegrable_mul_of_memLp_two hb hc)]
  exact intervalIntegral.integral_congr fun x _ => by ring

private lemma eqOn_Icc_of_ae_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) : ∀ x ∈ Icc a b, f x = g x := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x - g x| := abs_sub_pos.mpr hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousWithinAt_iff.mp ((hf.sub hg) x hx) _ hpos
  let c := max a (x - r / 2)
  let d := min b (x + r / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have h_pos_meas : 0 < volume (Ioo c d) := by simp [Real.volume_Ioo, hcd]
  have h_null : volume (Ioo c d) = 0 := by
    refine measure_mono_null (fun y hy => ?_) ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    have hy_Ioo : y ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
    have hy_dist : dist y x < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_trans (le_max_right a (x - r / 2)) hy.1.le],
             by linarith [le_trans hy.2.le (min_le_right b (x + r / 2))]⟩
    intro h_imp
    have h_lt := hr_sub (Ioo_subset_Icc_self hy_Ioo) hy_dist
    rw [Real.dist_eq] at h_lt
    change |(f y - g y) - (f x - g x)| < |f x - g x| at h_lt
    rw [h_imp hy_Ioo, sub_self, zero_sub, abs_neg] at h_lt
    exact lt_irrefl _ h_lt
  exact h_pos_meas.ne' h_null

private lemma eq_zero_on_Icc_of_nonneg_of_integral_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hg_int : ∫ x in a..b, g x ≤ 0) : ∀ x ∈ Icc a b, g x = 0 := by
  have h_zero : ∫ x in Ioo a b, g x = 0 := by
    have h_eq : ∫ x in a..b, g x = 0 :=
      le_antisymm hg_int (intervalIntegral.integral_nonneg hab.le hg_nonneg)
    rwa [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h_eq
  have hg_int_Ioo : IntegrableOn g (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hg_cont.intervalIntegrable_of_Icc hab.le)
  have h_ae_nonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
      hg_nonneg x (Ioo_subset_Icc_self hx)
  exact eqOn_Icc_of_ae_eq hab hg_cont continuousOn_const
    ((integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg hg_int_Ioo).mp h_zero)

/-! ### Stampacchia `C¹` truncation -/

private noncomputable def stampacchiaDeriv (s : ℝ) : ℝ := max 0 (min s 1)

private noncomputable def stampacchiaG (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, stampacchiaDeriv s

private lemma continuous_stampacchiaDeriv : Continuous stampacchiaDeriv :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma stampacchiaDeriv_nonneg (s : ℝ) : 0 ≤ stampacchiaDeriv s :=
  le_max_left 0 (min s 1)

private lemma stampacchiaDeriv_of_nonpos {s : ℝ} (hs : s ≤ 0) : stampacchiaDeriv s = 0 :=
  max_eq_left (le_trans (min_le_left s 1) hs)

private lemma hasDerivAt_stampacchiaG (t : ℝ) :
    HasDerivAt stampacchiaG (stampacchiaDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_stampacchiaDeriv.intervalIntegrable 0 t)
    (continuous_stampacchiaDeriv.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_stampacchiaDeriv.continuousAt

private lemma hasDerivAt_stampacchiaG_shift (K t : ℝ) :
    HasDerivAt (fun s => stampacchiaG (s - K)) (stampacchiaDeriv (t - K)) t := by
  have h1 : HasDerivAt (fun s => s - K) 1 t := (hasDerivAt_id t).sub_const K
  have h2 := (hasDerivAt_stampacchiaG (t - K)).comp t h1
  rwa [mul_one] at h2

private lemma deriv_stampacchiaG_shift (K t : ℝ) :
    deriv (fun s => stampacchiaG (s - K)) t = stampacchiaDeriv (t - K) :=
  (hasDerivAt_stampacchiaG_shift K t).deriv

private lemma contDiff_stampacchiaG_shift (K : ℝ) :
    ContDiff ℝ 1 (fun s => stampacchiaG (s - K)) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_stampacchiaG_shift K t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s => stampacchiaG (s - K)) = fun t => stampacchiaDeriv (t - K) :=
    funext (deriv_stampacchiaG_shift K)
  rw [hderiv]
  exact continuous_stampacchiaDeriv.comp (continuous_id.sub continuous_const)

private lemma stampacchiaG_of_nonpos {t : ℝ} (ht : t ≤ 0) : stampacchiaG t = 0 := by
  refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_ge ht] at hs
  exact stampacchiaDeriv_of_nonpos hs.2

private lemma stampacchiaG_nonneg (t : ℝ) : 0 ≤ stampacchiaG t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [stampacchiaG_of_nonpos ht]
  · exact intervalIntegral.integral_nonneg ht.le fun s _ => stampacchiaDeriv_nonneg s

private lemma stampacchiaG_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < stampacchiaG t := by
  by_contra hle
  push Not at hle
  have hzero := eq_zero_on_Icc_of_nonneg_of_integral_nonpos ht
    continuous_stampacchiaDeriv.continuousOn (fun s _ => stampacchiaDeriv_nonneg s) hle
  let s₀ := min t 1
  have hs₀_mem : s₀ ∈ Icc 0 t := ⟨le_min ht.le zero_le_one, min_le_left t 1⟩
  have hs₀_pos : 0 < s₀ := lt_min ht zero_lt_one
  have hs₀_val : stampacchiaDeriv s₀ = s₀ := by
    dsimp [stampacchiaDeriv, s₀]
    rw [min_eq_left (min_le_right t 1), max_eq_right (le_min ht.le zero_le_one)]
  linarith [hzero s₀ hs₀_mem]

private lemma mul_stampacchiaG_nonneg (t : ℝ) : 0 ≤ t * stampacchiaG t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [stampacchiaG_of_nonpos ht, mul_zero]
  · exact mul_nonneg ht.le (stampacchiaG_nonneg t)

private lemma nonpos_of_mul_stampacchiaG_eq_zero {t : ℝ} (h : t * stampacchiaG t = 0) :
    t ≤ 0 := by
  by_contra hgt
  push Not at hgt
  linarith [mul_pos hgt (stampacchiaG_pos_of_pos hgt)]

private lemma neumann_weak_solution_le {u u' f : ℝ → ℝ} {K : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 1))
    (hu : MemLp u 2 μI) (hu' : MemLp u' 2 μI) (hf : MemLp f 2 μI)
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x)
    (hf_le : ∀ᵐ x ∂μI, f x ≤ K) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ K := by
  let GK : ℝ → ℝ := fun s => stampacchiaG (s - K)
  have hGK : ContDiff ℝ 1 GK := contDiff_stampacchiaG_shift K
  obtain ⟨hv, hv', hv_weak⟩ :=
    AnalysisBase.Sobolev.interval_sobolev_chain_rule zero_lt_one one_le_two hu hu' hu_weak hGK
  have hv_cont : ContinuousOn (fun x => GK (u x)) (Icc 0 1) :=
    hGK.continuous.comp_continuousOn hu_cont
  have hsol :=
    hu_sol (fun x => GK (u x)) (fun x => deriv GK (u x) * u' x) hv_cont hv hv' hv_weak
  have h_uKv := integral_sub_mul_of_memLp_two hu (memLp_const K) hv
  have h_fKv := integral_sub_mul_of_memLp_two hf (memLp_const K) hv
  have h_u'v'_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, u' x * (deriv GK (u x) * u' x) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_
    have h_eq : u' x * (deriv GK (u x) * u' x) =
        stampacchiaDeriv (u x - K) * (u' x) ^ 2 := by
      rw [deriv_stampacchiaG_shift K (u x)]
      ring
    rw [h_eq]
    exact mul_nonneg (stampacchiaDeriv_nonneg _) (sq_nonneg _)
  have h_fKv_nonpos : ∫ x in (0 : ℝ)..1, (f x - K) * GK (u x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hf_le] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (stampacchiaG_nonneg _)
  have h_uKv_nonpos : ∫ x in (0 : ℝ)..1, (u x - K) * GK (u x) ≤ 0 := by linarith
  have h_cont_prod : ContinuousOn (fun x => (u x - K) * GK (u x)) (Icc 0 1) :=
    (hu_cont.sub continuousOn_const).mul hv_cont
  have h_zero := eq_zero_on_Icc_of_nonneg_of_integral_nonpos zero_lt_one h_cont_prod
    (fun x _ => mul_stampacchiaG_nonneg (u x - K)) h_uKv_nonpos
  intro x hx
  exact sub_nonpos.mp (nonpos_of_mul_stampacchiaG_eq_zero (h_zero x hx))

/-! ### Main results -/

/-- **Proposition 8.21** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.5, printed p. 230; `Interval-Neumann-Maximum-Principle`).
Let `u ∈ H¹(0, 1)` (continuous on `[0, 1]` with weak derivative `u' ∈ L²(0, 1)`) satisfy the weak
Neumann formulation `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v` for all `v ∈ H¹(0, 1)`, where `f ∈ L²(0, 1)`.
1. If `f ≤ M` a.e. on `(0, 1)`, then `u x ≤ M` for all `x ∈ [0, 1]`.
2. If `m ≤ f` a.e. on `(0, 1)`, then `m ≤ u x` for all `x ∈ [0, 1]`. -/
theorem interval_neumann_maximum_principle {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ M) ∧
    (∀ m : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), m ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, m ≤ u x) := by
  refine ⟨fun M hfM => neumann_weak_solution_le hu_cont hu hu' hf hu_weak hu_sol hfM, ?_⟩
  intro m hfm x hx
  have h_neg_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
      ∫ y in (0 : ℝ)..1, (-u y) * deriv φ y = -∫ y in (0 : ℝ)..1, (-u' y) * φ y :=
    fun φ hφ hs hsub => by simp only [neg_mul, intervalIntegral.integral_neg, hu_weak φ hφ hs hsub]
  have h_neg_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Icc 0 1) → MemLp v 2 μI → MemLp v' 2 μI →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
        ∫ y in (0 : ℝ)..1, v y * deriv φ y = -∫ y in (0 : ℝ)..1, v' y * φ y) →
      (∫ y in (0 : ℝ)..1, (-u' y) * v' y) + (∫ y in (0 : ℝ)..1, (-u y) * v y) =
        ∫ y in (0 : ℝ)..1, (-f y) * v y := fun v v' hvc hv hv' hvw => by
    simp only [neg_mul, intervalIntegral.integral_neg]
    linarith [hu_sol v v' hvc hv hv' hvw]
  have hfm_neg : ∀ᵐ y ∂μI, -f y ≤ -m := by filter_upwards [hfm] with y hy using neg_le_neg hy
  have hbound := neumann_weak_solution_le (K := -m)
    hu_cont.neg hu.neg hu'.neg hf.neg h_neg_weak h_neg_sol hfm_neg x hx
  exact neg_le_neg_iff.mp hbound

/-- **Sign corollary of Proposition 8.21** (Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Section 8.5, Corollary 8.20(i) Neumann counterpart, printed p. 230;
`Interval-Neumann-Sign`).
Let `u ∈ H¹(0, 1)` (continuous on `[0, 1]` with weak derivative `u' ∈ L²(0, 1)`) satisfy the weak
Neumann formulation `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v` for all `v ∈ H¹(0, 1)`, where `f ∈ L²(0, 1)`.
1. If `0 ≤ f` a.e. on `(0, 1)`, then `0 ≤ u x` for all `x ∈ [0, 1]`.
2. If `f ≤ 0` a.e. on `(0, 1)`, then `u x ≤ 0` for all `x ∈ [0, 1]`. -/
theorem interval_neumann_sign {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ 0) := by
  obtain ⟨hmax, hmin⟩ := interval_neumann_maximum_principle hu_cont hu hu' hf hu_weak hu_sol
  exact ⟨hmin 0, hmax 0⟩

/-- **`L^∞` bound corollary of Proposition 8.21** (Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Section 8.5, Corollary 8.20(ii) Neumann counterpart, printed
p. 230; `Interval-Neumann-Linfty-Bound`).
Let `u ∈ H¹(0, 1)` (continuous on `[0, 1]` with weak derivative `u' ∈ L²(0, 1)`) satisfy the weak
Neumann formulation `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v` for all `v ∈ H¹(0, 1)`, where `f ∈ L²(0, 1)`.
1. If `|f| ≤ M` a.e. on `(0, 1)`, then `|u x| ≤ M` for all `x ∈ [0, 1]`.
2. If `f ∈ L^∞(0, 1)`, then `u ∈ L^∞(0, 1)`, `|u x| ≤ ‖f‖_{L^∞(0, 1)}` for all `x ∈ [0, 1]`, and
   `‖u‖_{L^∞(0, 1)} ≤ ‖f‖_{L^∞(0, 1)}`. -/
theorem interval_neumann_linfty_bound {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M) ∧
    (MemLp f ⊤ (volume.restrict (Set.Ioo 0 1)) →
      MemLp u ⊤ (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        |u x| ≤ (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 1))).toReal) ∧
      eLpNorm u ⊤ (volume.restrict (Set.Ioo 0 1)) ≤
        eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 1))) := by
  obtain ⟨hmax, hmin⟩ := interval_neumann_maximum_principle hu_cont hu hu' hf hu_weak hu_sol
  have h_abs : ∀ M : ℝ, (∀ᵐ x ∂μI, |f x| ≤ M) → ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M := by
    intro M hfM x hx
    have hf_upper : ∀ᵐ y ∂μI, f y ≤ M := by
      filter_upwards [hfM] with y hy using (abs_le.mp hy).2
    have hf_lower : ∀ᵐ y ∂μI, -M ≤ f y := by
      filter_upwards [hfM] with y hy using (abs_le.mp hy).1
    exact abs_le.mpr ⟨hmin (-M) hf_lower x hx, hmax M hf_upper x hx⟩
  refine ⟨h_abs, fun hf_top => ?_⟩
  let M : ℝ := (eLpNorm f ⊤ μI).toReal
  have hf_ae : ∀ᵐ x ∂μI, |f x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μI)] with x hx
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← Real.enorm_eq_ofReal_abs]
    refine hx.trans ?_
    rw [← eLpNorm_exponent_top hf_top.aestronglyMeasurable,
      ENNReal.ofReal_toReal hf_top.eLpNorm_lt_top.ne]
  have hu_pt : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M := h_abs M hf_ae
  have hu_ae : ∀ᵐ x ∂μI, ‖u x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa [Real.norm_eq_abs] using hu_pt x (Ioo_subset_Icc_self hx)
  have hu_top : MemLp u ⊤ μI := memLp_top_of_bound hu.aestronglyMeasurable M hu_ae
  have h_norm : eLpNorm u ⊤ μI ≤ eLpNorm f ⊤ μI := by
    have h1 := eLpNorm_le_of_ae_bound (p := ⊤) hu.aestronglyMeasurable hu_ae
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at h1
    rwa [ENNReal.ofReal_toReal hf_top.eLpNorm_lt_top.ne] at h1
  exact ⟨hu_top, hu_pt, h_norm⟩

end PDEBase.Elliptic

end
