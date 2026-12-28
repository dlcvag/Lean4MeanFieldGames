/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Control.TonelliExistence

/-!
# Compactness for the action of a periodic Lagrangian

Appendix D of Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-minimizers.tex`, lines 15 to 203): the Lagrangian `L(y, v)` on the torus with
`θ I ≤ D²_vv L ≤ θ⁻¹ I` (`IsPeriodicTonelli`).

A path on the torus lifts to a path in `ℝⁿ`, and a path ending at `x₁` on the torus lifts to a
path ending at a chosen lift of `x₁`. Since `L` is `ℤⁿ`-periodic in the position, the action of the
lift is the action on the torus. We therefore state everything for paths in `ℝⁿ`: such a path is
`γ s = x + ∫₀ˢ ω` with `ω ∈ L²(0, T)` (the library's `Admissible 2 T 0 ω` and `path`), and its
action is `lagAction L T x ω`. A finite-action absolutely continuous path has `L²` velocity by the
book's own estimate (lines 169 to 171).

## Main declarations

* `PDEBase.Control.IsPeriodicTonelli.quadratic_bounds`, `fderiv_growth`, `tangent_le`: the bounds
  the book derives from the standing assumption (lines 27 to 35), and convexity in `v`.
* `PDEBase.Control.equiAbsolutelyContinuous_of_action_le`: Lemma D.5 (lines 161 to 164).
* `PDEBase.Control.lsc_of_weak`: the lower semicontinuity step of the proof of Lemma D.3.
* `PDEBase.Control.exists_subseq_lsc`: Lemma D.3 (lines 79 to 93).
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

noncomputable section

namespace PDEBase.Control

variable {n : ℕ}

/-! ### One-variable Taylor bounds -/

lemma taylor_lower {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {m : ℝ}
    (hm : ∀ t, m ≤ deriv (deriv φ) t) : φ 0 + deriv φ 0 + m / 2 ≤ φ 1 := by
  have h1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv φ) := by
    have := (contDiff_succ_iff_deriv (n := 1) (𝕜 := ℝ) (f := φ)).1
      (by convert hφ using 1; norm_num)
    exact this.2.2
  have h3 : Differentiable ℝ (deriv φ) := h2.differentiable (by norm_num)
  set k : ℝ → ℝ := fun t => φ t - m / 2 * t ^ 2 with hk
  have hkd : ∀ t, HasDerivAt k (deriv φ t - m * t) t := by
    intro t
    have := ((h1 t).hasDerivAt).sub ((hasDerivAt_pow 2 t).const_mul (m / 2))
    refine this.congr_deriv ?_
    simp; ring
  have hkd' : deriv k = fun t => deriv φ t - m * t := funext fun t => (hkd t).deriv
  have hk1 : Differentiable ℝ k := fun t => (hkd t).differentiableAt
  have hk2 : Differentiable ℝ (deriv k) := by
    rw [hkd']
    exact h3.sub (differentiable_id.const_mul m)
  have hconv : ConvexOn ℝ univ k := by
    refine convexOn_of_deriv2_nonneg' convex_univ hk1.differentiableOn hk2.differentiableOn ?_
    intro t _
    have : deriv (deriv k) t = deriv (deriv φ) t - m := by
      rw [hkd']
      have := ((h3 t).hasDerivAt).sub ((hasDerivAt_id t).const_mul m)
      exact (this.congr_deriv (by simp)).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [this]
    linarith [hm t]
  have := hconv.deriv_le_slope (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one (hk1 0)
  rw [hkd'] at this
  simp only [slope_def_field, hk] at this
  norm_num at this
  linarith

lemma taylor_upper {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ}
    (hM : ∀ t, deriv (deriv φ) t ≤ M) : φ 1 ≤ φ 0 + deriv φ 0 + M / 2 := by
  have h := taylor_lower (φ := fun t => -φ t) hφ.neg (m := -M) (fun t => by
    have e : deriv (fun t => -φ t) = fun t => -deriv φ t := by
      funext s; exact deriv.fun_neg
    rw [e]
    have e2 : deriv (fun t => -deriv φ t) t = -deriv (deriv φ) t := deriv.fun_neg
    rw [e2]
    linarith [hM t])
  have e : deriv (fun t => -φ t) = fun t => -deriv φ t := by
    funext s; exact deriv.fun_neg
  rw [e] at h
  simp only at h
  linarith

/-! ### Taylor bounds along a line in `ℝⁿ` -/

lemma hasDerivAt_line (f : Euc n → ℝ) (hf : ContDiff ℝ 2 f) (v w : Euc n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (v + s • w)) (fderiv ℝ f (v + t • w) w) t := by
  have hl : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have hd : DifferentiableAt ℝ f (v + t • w) := (hf.differentiable (by norm_num)) _
  exact hd.hasFDerivAt.comp_hasDerivAt t hl

lemma hasDerivAt_line_deriv (f : Euc n → ℝ) (hf : ContDiff ℝ 2 f) (v w : Euc n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (v + s • w) w)
      (fderiv ℝ (fderiv ℝ f) (v + t • w) w w) t := by
  have hl : HasDerivAt (fun s : ℝ => v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := by
    have := hf.fderiv_right (m := 1) (by norm_num)
    exact this
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (v + t • w) := (hf1.differentiable (by norm_num)) _
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t hl
  have h2 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h1
  exact h2

lemma contDiff_line (f : Euc n → ℝ) (hf : ContDiff ℝ 2 f) (v w : Euc n) :
    ContDiff ℝ 2 (fun s : ℝ => f (v + s • w)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

lemma taylor_dir_lower {f : Euc n → ℝ} (hf : ContDiff ℝ 2 f) (v w : Euc n) {m : ℝ}
    (hm : ∀ u, m ≤ fderiv ℝ (fderiv ℝ f) u w w) :
    f v + fderiv ℝ f v w + m / 2 ≤ f (v + w) := by
  have h := taylor_lower (contDiff_line f hf v w) (m := m) (fun t => by
    have e1 : deriv (fun s : ℝ => f (v + s • w)) = fun s => fderiv ℝ f (v + s • w) w :=
      funext fun s => (hasDerivAt_line f hf v w s).deriv
    rw [e1, (hasDerivAt_line_deriv f hf v w t).deriv]
    exact hm _)
  have e1 : deriv (fun s : ℝ => f (v + s • w)) = fun s => fderiv ℝ f (v + s • w) w :=
    funext fun s => (hasDerivAt_line f hf v w s).deriv
  rw [e1] at h
  simpa using h

lemma taylor_dir_upper {f : Euc n → ℝ} (hf : ContDiff ℝ 2 f) (v w : Euc n) {M : ℝ}
    (hM : ∀ u, fderiv ℝ (fderiv ℝ f) u w w ≤ M) :
    f (v + w) ≤ f v + fderiv ℝ f v w + M / 2 := by
  have h := taylor_upper (contDiff_line f hf v w) (M := M) (fun t => by
    have e1 : deriv (fun s : ℝ => f (v + s • w)) = fun s => fderiv ℝ f (v + s • w) w :=
      funext fun s => (hasDerivAt_line f hf v w s).deriv
    rw [e1, (hasDerivAt_line_deriv f hf v w t).deriv]
    exact hM _)
  have e1 : deriv (fun s : ℝ => f (v + s • w)) = fun s => fderiv ℝ f (v + s • w) w :=
    funext fun s => (hasDerivAt_line f hf v w s).deriv
  rw [e1] at h
  simpa using h

/-! ### The standing assumption -/

namespace IsPeriodicTonelli

variable {L : Euc n → Euc n → ℝ} {θ : ℝ}

lemma contDiff_right (hL : IsPeriodicTonelli L θ) (y : Euc n) : ContDiff ℝ 2 (L y) :=
  hL.contDiff.comp (contDiff_const.prodMk contDiff_id)

lemma taylor_lower (hL : IsPeriodicTonelli L θ) (y v w : Euc n) :
    L y v + fderiv ℝ (L y) v w + θ * ‖w‖ ^ 2 / 2 ≤ L y (v + w) := by
  have := taylor_dir_lower (hL.contDiff_right y) v w (m := θ * ‖w‖ ^ 2)
    (fun u => hL.hess_lower y u w)
  exact this

lemma taylor_upper (hL : IsPeriodicTonelli L θ) (y v w : Euc n) :
    L y (v + w) ≤ L y v + fderiv ℝ (L y) v w + θ⁻¹ * ‖w‖ ^ 2 / 2 := by
  have := taylor_dir_upper (hL.contDiff_right y) v w (M := θ⁻¹ * ‖w‖ ^ 2)
    (fun u => hL.hess_upper y u w)
  exact this

/-- Convexity of `L` in the velocity, in the form used in the book: the tangent inequality. -/
lemma tangent_le (hL : IsPeriodicTonelli L θ) (y v w : Euc n) :
    L y w + fderiv ℝ (L y) w (v - w) ≤ L y v := by
  have := hL.taylor_lower y w (v - w)
  have h0 : 0 ≤ θ * ‖v - w‖ ^ 2 / 2 := by have := hL.theta_pos; positivity
  simp only [add_sub_cancel] at this
  linarith

end IsPeriodicTonelli

/-! ### Periodic continuous functions are bounded -/

lemma exists_bound_of_periodic {E : Type*} [NormedAddCommGroup E] {f : Euc n → E}
    (hf : Continuous f) (hper : AnalysisBase.Domains.IsPeriodic f) :
    ∃ M, ∀ y, ‖f y‖ ≤ M := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin n → ℝ) → Euc n) ''
      (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun y => ?_⟩
  have hy : y = WithLp.toLp 2 (fun i => Int.fract (y i)) +
      WithLp.toLp 2 (fun i => ((⌊y i⌋ : ℤ) : ℝ)) := by
    ext i
    simp only [PiLp.add_apply]
    exact (Int.fract_add_floor _).symm
  rw [hy, hper (fun i => ⌊y i⌋) _]
  refine hM _ ⟨fun i => Int.fract (y i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    rfl⟩

namespace IsPeriodicTonelli

variable {L : Euc n → Euc n → ℝ} {θ : ℝ}

lemma fderiv_right_eq (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    fderiv ℝ (L y) v =
      (fderiv ℝ (Function.uncurry L) (y, v)).comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) := by
  have h := ((hL.contDiff.differentiable (by norm_num)) (y, v)).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right y v)
  exact h.fderiv

lemma continuous_fderiv_right (hL : IsPeriodicTonelli L θ) :
    Continuous fun p : Euc n × Euc n => fderiv ℝ (L p.1) p.2 := by
  have : (fun p : Euc n × Euc n => fderiv ℝ (L p.1) p.2) = fun p =>
      (fderiv ℝ (Function.uncurry L) p).comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) :=
    funext fun p => hL.fderiv_right_eq p.1 p.2
  rw [this]
  exact (hL.contDiff.continuous_fderiv (by norm_num)).clm_comp continuous_const

lemma continuous_L (hL : IsPeriodicTonelli L θ) : Continuous (Function.uncurry L) :=
  hL.contDiff.continuous

/-- The two-sided quadratic bounds on `L` derived from the standing assumption (book, lines 31
to 35). The constants are `θ / 4` and `θ⁻¹` instead of `θ / 2` and `1 / (2 θ)`: the book makes
`θ` smaller for this. -/
lemma quadratic_bounds (hL : IsPeriodicTonelli L θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y v, θ / 4 * ‖v‖ ^ 2 - K ≤ L y v ∧ L y v ≤ θ⁻¹ * ‖v‖ ^ 2 + K := by
  have hθ := hL.theta_pos
  obtain ⟨M1, hM1⟩ := exists_bound_of_periodic (f := fun y => L y 0)
    (hL.continuous_L.comp (continuous_id.prodMk continuous_const)) (hL.periodic 0)
  have hperD : AnalysisBase.Domains.IsPeriodic (fun y => fderiv ℝ (L y) (0 : Euc n)) := by
    intro k y
    have : L (y + WithLp.toLp 2 (fun i => (k i : ℝ))) = L y :=
      funext fun v => hL.periodic v k y
    simp only [this]
  obtain ⟨M2, hM2⟩ := exists_bound_of_periodic (f := fun y => fderiv ℝ (L y) (0 : Euc n))
    (hL.continuous_fderiv_right.comp (continuous_id.prodMk continuous_const)) hperD
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  refine ⟨M1 + M2 ^ 2 / θ + θ * M2 ^ 2 / 2 + 1, by positivity, fun y v => ?_⟩
  have h0 := hL.taylor_lower y 0 v
  have h1 := hL.taylor_upper y 0 v
  rw [zero_add] at h0 h1
  have hl : |L y 0| ≤ M1 := by simpa using hM1 y
  have hD : |fderiv ℝ (L y) 0 v| ≤ M2 * ‖v‖ := by
    have := (fderiv ℝ (L y) 0).le_opNorm v
    have h2 := hM2 y
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have hl' := abs_le.1 hl
  have hD' := abs_le.1 hD
  set r := ‖v‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg v
  have e1 : M2 * r ≤ θ / 4 * r ^ 2 + M2 ^ 2 / θ := by
    have : 0 ≤ (θ * r / 2 - M2) ^ 2 := sq_nonneg _
    have e : θ / 4 * r ^ 2 + M2 ^ 2 / θ - M2 * r = (θ * r / 2 - M2) ^ 2 / θ := by
      field_simp; ring
    have : 0 ≤ (θ * r / 2 - M2) ^ 2 / θ := by positivity
    linarith
  have e2 : M2 * r ≤ θ⁻¹ * r ^ 2 / 2 + θ * M2 ^ 2 / 2 := by
    have e : θ⁻¹ * r ^ 2 / 2 + θ * M2 ^ 2 / 2 - M2 * r = (r - θ * M2) ^ 2 / (2 * θ) := by
      field_simp; ring
    have : 0 ≤ (r - θ * M2) ^ 2 / (2 * θ) := by positivity
    linarith
  constructor
  · nlinarith [hD'.1, hD'.2, hl'.1, hl'.2]
  · nlinarith [hD'.1, hD'.2, hl'.1, hl'.2]

lemma lower_bound (hL : IsPeriodicTonelli L θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y v, -K ≤ L y v := by
  obtain ⟨K, hK, h⟩ := hL.quadratic_bounds
  refine ⟨K, hK, fun y v => ?_⟩
  have := (h y v).1
  have : 0 ≤ θ / 4 * ‖v‖ ^ 2 := by have := hL.theta_pos; positivity
  linarith

/-- The linear growth `‖D_v L(y, v)‖ ≤ C (1 + ‖v‖)` of the velocity derivative (book, lines 27 to
30). -/
lemma fderiv_growth (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v, ‖fderiv ℝ (L y) v‖ ≤ C * (1 + ‖v‖) := by
  have hθ := hL.theta_pos
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  refine ⟨3 / 2 * θ⁻¹ + 2 * K, by positivity, fun y v => ?_⟩
  set C : ℝ := 3 / 2 * θ⁻¹ + 2 * K with hC
  set r := ‖v‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg v
  have hA : L y v + K ≤ θ⁻¹ * (1 + r) ^ 2 + 2 * K * (1 + r) ^ 2 := by
    have := (hb y v).2
    have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
    nlinarith [mul_nonneg hθi.le hr0, mul_nonneg hK.le hr0, mul_nonneg hK.le (mul_nonneg hr0 hr0)]
  have key : ∀ w : Euc n, fderiv ℝ (L y) v w ≤ L y v + K + θ⁻¹ * ‖w‖ ^ 2 / 2 := by
    intro w
    have h1 := hL.taylor_upper y v (-w)
    have h2 := (hb y (v + -w)).1
    have h3 : 0 ≤ θ / 4 * ‖v + -w‖ ^ 2 := by positivity
    rw [map_neg, norm_neg] at h1
    linarith
  have main : ∀ w : Euc n, fderiv ℝ (L y) v w ≤ C * (1 + r) * ‖w‖ := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s := 1 + r with hs
    have hs0 : 0 < s := by positivity
    set c := s / ‖w‖ with hc
    have hc0 : 0 < c := by positivity
    have hn : ‖c • w‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, hc]; field_simp
    have k := key (c • w)
    rw [map_smul, hn, smul_eq_mul] at k
    have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
    have : c * fderiv ℝ (L y) v w ≤ C * s ^ 2 := by
      have : θ⁻¹ * s ^ 2 / 2 ≤ θ⁻¹ * s ^ 2 := by nlinarith [mul_nonneg hθi.le (sq_nonneg s)]
      have e : C * s ^ 2 = (3 / 2 * θ⁻¹ + 2 * K) * s ^ 2 := by rw [hC]
      nlinarith [hA, sq_nonneg s]
    have e2 : c * (C * s * ‖w‖) = C * s ^ 2 := by rw [hc]; field_simp
    by_contra hlt
    have hlt := not_le.1 hlt
    have := mul_lt_mul_of_pos_left hlt hc0
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, main w⟩
  have := main (-w)
  rw [map_neg, norm_neg] at this
  linarith

end IsPeriodicTonelli

/-! ### The action along a velocity, and its integrability -/

section Integrability

variable {L : Euc n → Euc n → ℝ} {θ : ℝ} {T : ℝ} {ω : ℝ → Euc n}

lemma intervalIntegrable_sq (hT : 0 ≤ T) (hω : Admissible 2 T 0 ω) :
    IntervalIntegrable (fun s => ‖ω s‖ ^ 2) volume 0 T := by
  have := admissible_intervalIntegrable_rpow (r := 2) (by norm_num) hT hω
  simpa [Real.rpow_two] using this

lemma intervalIntegrable_lag (hL : IsPeriodicTonelli L θ) (hT : 0 ≤ T)
    (hω : Admissible 2 T 0 ω) {y : ℝ → Euc n} (hy : ContinuousOn y (Icc 0 T)) :
    IntervalIntegrable (fun s => L (y s) (ω s)) volume 0 T := by
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsq : IntegrableOn (fun s => ‖ω s‖ ^ 2) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (intervalIntegrable_sq hT hω)
  have hmaj : IntegrableOn (fun s => θ⁻¹ * ‖ω s‖ ^ 2 + K) (Ioc 0 T) :=
    (hsq.const_mul θ⁻¹).add (integrableOn_const (by simp))
  refine Integrable.mono' hmaj ?_ ?_
  · exact hL.continuous_L.comp_aestronglyMeasurable
      (((hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
        (hω.aestronglyMeasurable))
  · refine Eventually.of_forall fun s => ?_
    have h1 := hb (y s) (ω s)
    have h2 : 0 ≤ θ / 4 * ‖ω s‖ ^ 2 := by have := hL.theta_pos; positivity
    have h3 : 0 ≤ θ⁻¹ * ‖ω s‖ ^ 2 := by have := hL.theta_pos; positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [h1.1, h1.2]

lemma intervalIntegrable_lag_path (hL : IsPeriodicTonelli L θ) (hT : 0 ≤ T)
    (hω : Admissible 2 T 0 ω) (x : Euc n) :
    IntervalIntegrable (fun s => L (path x 0 ω s) (ω s)) volume 0 T :=
  intervalIntegrable_lag hL hT hω (continuousOn_path_Icc (by norm_num) hT hω x)

/-- Coercivity: `(θ / 4) ∫ ‖ω‖² ≤ action + K T` (book, lines 169 to 171). -/
lemma coercive (hL : IsPeriodicTonelli L θ) {K : ℝ}
    (hb : ∀ y v, θ / 4 * ‖v‖ ^ 2 - K ≤ L y v) (hT : 0 ≤ T) (hω : Admissible 2 T 0 ω)
    (x : Euc n) :
    θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 ≤ lagAction L T x ω + K * T := by
  have h1 := intervalIntegrable_sq hT hω
  have h2 := intervalIntegrable_lag_path hL hT hω x
  have : ∫ s in (0 : ℝ)..T, (θ / 4 * ‖ω s‖ ^ 2 - K) ≤ lagAction L T x ω :=
    intervalIntegral.integral_mono_on hT ((h1.const_mul (θ / 4)).sub intervalIntegrable_const) h2
      (fun s _ => hb _ _)
  rw [intervalIntegral.integral_sub (h1.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul] at this
  simp at this
  linarith

/-- Cauchy–Schwarz on a measurable set `B ⊆ (0, T]`: `∫_B ‖ω‖ ≤ ‖ω‖_{L²} |B|^{1/2}`. -/
lemma integral_norm_le_sqrt (hω : Admissible 2 T 0 ω) {B : Set ℝ} (hBT : B ⊆ Ioc 0 T) :
    ∫ s in B, ‖ω s‖ ≤
      (∫ s in Ioc 0 T, ‖ω s‖ ^ 2) ^ (1 / 2 : ℝ) * (volume B).toReal ^ (1 / 2 : ℝ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hmem : MemLp ω (ENNReal.ofReal 2) (volume.restrict B) :=
    hω.mono_measure (Measure.restrict_mono hBT le_rfl)
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBT).trans_lt (by simp)⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (μ := volume.restrict B)
    (f := fun s => ‖ω s‖) (g := fun _ => (1 : ℝ))
    (Eventually.of_forall fun s => norm_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
    hmem.norm (memLp_const 1)
  simp only [mul_one, Real.one_rpow] at hH
  have h1 : ∫ _ in B, (1 : ℝ) = (volume B).toReal := by
    rw [setIntegral_const]; simp [Measure.real]
  rw [h1] at hH
  refine hH.trans ?_
  gcongr
  have hsq : IntegrableOn (fun s => ‖ω s‖ ^ 2) (Ioc 0 T) := by
    have := admissible_integrableOn_rpow (r := 2) (by norm_num) hω
    simpa [Real.rpow_two] using this
  simp only [Real.rpow_two]
  exact setIntegral_mono_set hsq (Eventually.of_forall fun s => by positivity)
    (Eventually.of_forall hBT)

/-- The displacement of a path is at most the integral of the speed over the `uIoc` between the
two times. -/
lemma norm_path_sub_le_set (hT : 0 ≤ T) (hω : Admissible 2 T 0 ω) (x : Euc n) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ‖path x 0 ω b - path x 0 ω a‖ ≤ ∫ s in Ι a b, ‖ω s‖ := by
  have hi : IntervalIntegrable ω volume 0 T := admissible_intervalIntegrable (by norm_num) hT hω
  have hia : IntervalIntegrable ω volume 0 a := hi.mono_set (by
    rw [uIcc_of_le hT, uIcc_of_le ha.1]; exact Icc_subset_Icc le_rfl ha.2)
  have hib : IntervalIntegrable ω volume 0 b := hi.mono_set (by
    rw [uIcc_of_le hT, uIcc_of_le hb.1]; exact Icc_subset_Icc le_rfl hb.2)
  have hab : IntervalIntegrable ω volume a b := hia.symm.trans hib
  have e : path x 0 ω b - path x 0 ω a = ∫ s in a..b, ω s := by
    unfold path
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hib hia]
  rw [e]
  rcases le_total a b with h | h
  · rw [uIoc_of_le h]
    rw [intervalIntegral.integral_of_le h]
    exact MeasureTheory.norm_integral_le_integral_norm ω
  · rw [uIoc_of_ge h, intervalIntegral.integral_symm, norm_neg]
    rw [intervalIntegral.integral_of_le h]
    exact MeasureTheory.norm_integral_le_integral_norm ω

lemma sum_dist_path_le (hT : 0 ≤ T) (hω : Admissible 2 T 0 ω) (x : Euc n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioc 0 T →
      ∫ s in B, ‖ω s‖ ≤ M * (volume B).toReal ^ (1 / 2 : ℝ))
    {E : ℕ × (ℕ → ℝ × ℝ)} (hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T) :
    ∑ i ∈ Finset.range E.1, dist (path x 0 ω (E.2 i).1) (path x 0 ω (E.2 i).2) ≤
      M * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / 2 : ℝ) := by
  obtain ⟨hmem, hdisj⟩ := hE
  set S : ℕ → Set ℝ := fun i => Ι (E.2 i).1 (E.2 i).2 with hS
  have hmeas : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ioc
  have hsub : ∀ i ∈ Finset.range E.1, S i ⊆ Ioc 0 T := by
    intro i hi
    have := hmem i hi
    rw [uIcc_of_le hT] at this
    intro s hs
    rcases le_total (E.2 i).1 (E.2 i).2 with h | h
    · have hs' : s ∈ Ioc (E.2 i).1 (E.2 i).2 := by rw [← uIoc_of_le h]; exact hs
      exact ⟨lt_of_le_of_lt this.1.1 hs'.1, hs'.2.trans this.2.2⟩
    · have hs' : s ∈ Ioc (E.2 i).2 (E.2 i).1 := by rw [← uIoc_of_ge h]; exact hs
      exact ⟨lt_of_le_of_lt this.2.1 hs'.1, hs'.2.trans this.1.2⟩
  have hint : ∀ i ∈ Finset.range E.1, IntegrableOn (fun s => ‖ω s‖) (S i) := by
    intro i hi
    have h0 : IntegrableOn (fun s => ‖ω s‖) (Ioc 0 T) :=
      (admissible_integrableOn (by norm_num) hω).norm
    exact h0.mono_set (hsub i hi)
  have h1 : ∑ i ∈ Finset.range E.1, dist (path x 0 ω (E.2 i).1) (path x 0 ω (E.2 i).2) ≤
      ∑ i ∈ Finset.range E.1, ∫ s in S i, ‖ω s‖ := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [dist_comm, dist_eq_norm]
    have := hmem i hi
    rw [uIcc_of_le hT] at this
    exact norm_path_sub_le_set hT hω x this.1 this.2
  have h2 : ∑ i ∈ Finset.range E.1, ∫ s in S i, ‖ω s‖ = ∫ s in ⋃ i ∈ Finset.range E.1, S i, ‖ω s‖ :=
    (integral_biUnion_finset (Finset.range E.1) (fun i _ => hmeas i) hdisj hint).symm
  have hU : (⋃ i ∈ Finset.range E.1, S i) ⊆ Ioc 0 T :=
    iUnion₂_subset fun i hi => hsub i hi
  have h3 := hM _ (Finset.measurableSet_biUnion _ fun i _ => hmeas i) hU
  have hvol : (volume (⋃ i ∈ Finset.range E.1, S i)).toReal ≤
      ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
    have hle := measure_biUnion_finset_le (μ := volume) (Finset.range E.1) S
    have hfin : ∀ i ∈ Finset.range E.1, volume (S i) ≠ ⊤ := fun i _ => by
      simp [hS]
    calc (volume (⋃ i ∈ Finset.range E.1, S i)).toReal
        ≤ (∑ i ∈ Finset.range E.1, volume (S i)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hle
      _ = ∑ i ∈ Finset.range E.1, (volume (S i)).toReal := ENNReal.toReal_sum hfin
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hS]
          simp [Real.dist_eq, Real.volume_real_Ioc_of_le, Real.volume_uIoc, abs_sub_comm]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := by
      gcongr

lemma volume_uIoc_toReal (a b : ℝ) : (volume (Ι a b)).toReal = |b - a| := by
  rcases le_total a b with h | h
  · rw [uIoc_of_le h, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      abs_of_nonneg (by linarith)]
  · rw [uIoc_of_ge h, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      abs_of_nonpos (by linarith)]
    ring

lemma uIoc_subset_Ioc {a b T : ℝ} (hT : 0 ≤ T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    Ι a b ⊆ Ioc 0 T := by
  intro s hs
  rcases le_total a b with h | h
  · have hs' : s ∈ Ioc a b := by rw [← uIoc_of_le h]; exact hs
    exact ⟨lt_of_le_of_lt ha.1 hs'.1, hs'.2.trans hb.2⟩
  · have hs' : s ∈ Ioc b a := by rw [← uIoc_of_ge h]; exact hs
    exact ⟨lt_of_le_of_lt hb.1 hs'.1, hs'.2.trans ha.2⟩

end Integrability

/-! ### Lemma D.5: bounded action gives equi-absolute continuity -/

section D5

variable {L : Euc n → Euc n → ℝ} {θ : ℝ}

/-- **Lemma D.5** (Tran, `appendix-minimizers.tex`, lines 161 to 164, proof lines 167 to 178):
paths with bounded action are equi-absolutely continuous. The book proves the bound on `∫_B ‖γ'‖`
by Cauchy–Schwarz; the `ε`-`δ` form on disjoint intervals is Mathlib's `disjWithin` form. -/
theorem equiAbsolutelyContinuous_of_action_le (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {C : ℝ} {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n} (hω : ∀ k, Admissible 2 T 0 (ω k))
    (hC : ∀ k, lagAction L T (x k) (ω k) ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ k, ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ M ^ 2) ∧
      (∀ k (B : Set ℝ), MeasurableSet B → B ⊆ Ioc 0 T →
        ∫ s in B, ‖ω k s‖ ≤ M * (volume B).toReal ^ (1 / 2 : ℝ)) ∧
      (∀ k, ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
        ‖path (x k) 0 (ω k) b - path (x k) 0 (ω k) a‖ ≤ M * |b - a| ^ (1 / 2 : ℝ)) ∧
      EquiAbsolutelyContinuousOnInterval (fun k => path (x k) 0 (ω k)) 0 T := by
  have hθ := hL.theta_pos
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  have hb' : ∀ y v, θ / 4 * ‖v‖ ^ 2 - K ≤ L y v := fun y v => (hb y v).1
  set M : ℝ := Real.sqrt (max (4 / θ * (C + K * T)) 0) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = max (4 / θ * (C + K * T)) 0 := Real.sq_sqrt (le_max_right _ _)
  have hsq : ∀ k, ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ M ^ 2 := by
    intro k
    have h1 := coercive hL hb' hT.le (hω k) (x k)
    have h2 := hC k
    have : θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ C + K * T := by linarith
    have h3 : ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ 4 / θ * (C + K * T) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      nlinarith
    rw [hM2]
    exact h3.trans (le_max_left _ _)
  have hset : ∀ k (B : Set ℝ), MeasurableSet B → B ⊆ Ioc 0 T →
      ∫ s in B, ‖ω k s‖ ≤ M * (volume B).toReal ^ (1 / 2 : ℝ) := by
    intro k B _ hBT
    refine (integral_norm_le_sqrt (hω k) hBT).trans ?_
    gcongr
    have h1 : ∫ s in Ioc 0 T, ‖ω k s‖ ^ 2 ≤ M ^ 2 := by
      rw [← intervalIntegral.integral_of_le hT.le]; exact hsq k
    calc (∫ s in Ioc 0 T, ‖ω k s‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (M ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun s _ => by positivity) h1
            (by norm_num)
      _ = M := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hM0]
  have hpath : ∀ k, ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
      ‖path (x k) 0 (ω k) b - path (x k) 0 (ω k) a‖ ≤ M * |b - a| ^ (1 / 2 : ℝ) := by
    intro k a ha b hb
    refine (norm_path_sub_le_set hT.le (hω k) (x k) ha hb).trans ?_
    have := hset k (Ι a b) measurableSet_uIoc (uIoc_subset_Ioc hT.le ha hb)
    rwa [volume_uIoc_toReal] at this
  refine ⟨M, hM0, hsq, hset, hpath, ?_⟩
  intro ε hε
  refine ⟨(ε / (M + 1)) ^ 2, by positivity, fun k E hE hlt => ?_⟩
  have h1 := sum_dist_path_le hT.le (hω k) (x k) hM0 (hset k) hE
  have hS0 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 :=
    Finset.sum_nonneg fun i _ => dist_nonneg
  have h2 : (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / 2 : ℝ) < ε / (M + 1) := by
    have := Real.rpow_lt_rpow hS0 hlt (by norm_num : (0 : ℝ) < 1 / 2)
    have e : ((ε / (M + 1)) ^ 2) ^ (1 / 2 : ℝ) = ε / (M + 1) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rwa [e] at this
  have hM1 : 0 < M + 1 := by linarith
  calc _ ≤ _ := h1
    _ ≤ M * (ε / (M + 1)) := by gcongr
    _ < (M + 1) * (ε / (M + 1)) := by
        have : 0 < ε / (M + 1) := by positivity
        nlinarith
    _ = ε := by field_simp

end D5

/-! ### Weak convergence in `L²` and inner products -/

section WeakPairing

variable {T : ℝ}

/-- Weak convergence in `L²(0, T; ℝⁿ)` tests against every `H ∈ L²`: the pairings
`∫ ⟪u j, H⟫` converge. -/
lemma tendsto_integral_inner_of_weak
    [Fact (1 ≤ ENNReal.ofReal 2)]
    {u : ℕ → Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))}
    {u₀ : Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))}
    (hweak : ∀ g : StrongDual ℝ (Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))),
      Tendsto (fun j => g (u j)) atTop (𝓝 (g u₀)))
    {H : ℝ → Euc n} (hH : MemLp H (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))) :
    Tendsto (fun j => ∫ s in Ioc 0 T, inner ℝ (u j s) (H s)) atTop
      (𝓝 (∫ s in Ioc 0 T, inner ℝ (u₀ s) (H s))) := by
  have hq : ENNReal.ofReal (Real.conjExponent 2) = ENNReal.ofReal 2 := by
    congr 1
    norm_num [Real.conjExponent]
  haveI hconj : ENNReal.HolderConjugate (ENNReal.ofReal 2)
      (ENNReal.ofReal (Real.conjExponent 2)) :=
    (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)).ennrealOfReal
  have hq1 : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent 2)) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.ofReal (Real.conjExponent 2)) (ENNReal.ofReal 2)⟩
  have hH' : MemLp H (ENNReal.ofReal (Real.conjExponent 2)) (volume.restrict (Ioc 0 T)) := by
    rw [hq]; exact hH
  let Hq : Lp (Euc n) (ENNReal.ofReal (Real.conjExponent 2)) (volume.restrict (Ioc 0 T)) :=
    hH'.toLp H
  let Φ : Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) →L[ℝ] ℝ :=
    ((innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).lpPairing (volume.restrict (Ioc 0 T))
      (ENNReal.ofReal 2) (ENNReal.ofReal (Real.conjExponent 2))).flip Hq
  have hΦ : ∀ v : Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)),
      Φ v = ∫ s in Ioc 0 T, inner ℝ (v s) (H s) := by
    intro v
    show (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).lpPairing _ _ _ v Hq = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hH'.coeFn_toLp] with s hs
    simp only [Hq, hs]
    exact innerSL_apply_apply ℝ _ _
  have := hweak Φ
  simpa only [hΦ] using this

end WeakPairing

/-! ### The gradient in the velocity -/

/-- The velocity gradient `D_v L(y, v)` as a vector of `ℝⁿ` (Riesz representative of
`fderiv ℝ (L y) v`). (New definition.) -/
def gradL (L : Euc n → Euc n → ℝ) (y v : Euc n) : Euc n :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ (L y) v)

lemma inner_gradL (L : Euc n → Euc n → ℝ) (y v w : Euc n) :
    inner ℝ (gradL L y v) w = fderiv ℝ (L y) v w :=
  InnerProductSpace.toDual_symm_apply

lemma norm_gradL (L : Euc n → Euc n → ℝ) (y v : Euc n) :
    ‖gradL L y v‖ = ‖fderiv ℝ (L y) v‖ :=
  LinearIsometryEquiv.norm_map _ _

namespace IsPeriodicTonelli

variable {L : Euc n → Euc n → ℝ} {θ : ℝ}

lemma continuous_gradL (hL : IsPeriodicTonelli L θ) :
    Continuous fun p : Euc n × Euc n => gradL L p.1 p.2 :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp hL.continuous_fderiv_right

lemma norm_gradL_le (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y v, ‖gradL L y v‖ ≤ C * (1 + ‖v‖) := by
  obtain ⟨C, hC, h⟩ := hL.fderiv_growth
  exact ⟨C, hC, fun y v => by rw [norm_gradL]; exact h y v⟩

end IsPeriodicTonelli

/-! ### Inner products of `L²` functions -/

section InnerL2

variable {μ : Measure ℝ} {f g : ℝ → Euc n}

lemma integrable_inner_of_memLp (hf : MemLp f (ENNReal.ofReal 2) μ)
    (hg : MemLp g (ENNReal.ofReal 2) μ) : Integrable (fun s => inner ℝ (f s) (g s)) μ := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2] at hf hg
  have := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine this.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s h1 h2
  rw [h1, h2]

/-- Cauchy–Schwarz for `L²` functions with values in `ℝⁿ`. -/
lemma abs_integral_inner_le [IsFiniteMeasure μ] (hf : MemLp f (ENNReal.ofReal 2) μ)
    (hg : MemLp g (ENNReal.ofReal 2) μ) :
    |∫ s, inner ℝ (f s) (g s) ∂μ| ≤
      (∫ s, ‖f s‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ s, ‖g s‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (μ := μ)
    (f := fun s => ‖f s‖) (g := fun s => ‖g s‖)
    (Eventually.of_forall fun s => norm_nonneg _) (Eventually.of_forall fun s => norm_nonneg _)
    hf.norm hg.norm
  simp only [Real.rpow_two] at hH
  have hint : Integrable (fun s => ‖f s‖ * ‖g s‖) μ := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hf2 : MemLp (fun s => ‖f s‖) 2 μ := by
      have := hf.norm; rwa [h2] at this
    have hg2 : MemLp (fun s => ‖g s‖) 2 μ := by
      have := hg.norm; rwa [h2] at this
    exact hf2.integrable_mul hg2
  have h1 : |∫ s, inner ℝ (f s) (g s) ∂μ| ≤ ∫ s, ‖f s‖ * ‖g s‖ ∂μ := by
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => abs_nonneg _) hint
      (Eventually.of_forall fun s => ?_)
    exact abs_real_inner_le_norm _ _
  refine h1.trans ?_
  simpa [Real.rpow_two] using hH

end InnerL2

/-! ### Lower semicontinuity of the action along weakly convergent velocities -/

section Lsc

variable {L : Euc n → Euc n → ℝ} {θ : ℝ} {T : ℝ}

local notation "μT" => (volume.restrict (Ioc 0 T))

lemma integrable_norm_sq {ω : ℝ → Euc n} (hω : MemLp ω (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))) :
    Integrable (fun s => ‖ω s‖ ^ 2) (volume.restrict (Ioc 0 T)) := by
  have := admissible_integrableOn_rpow (r := 2) (T := T) (t := 0) (by norm_num) hω
  have e : (fun s => ‖ω s‖ ^ (2 : ℝ)) = fun s => ‖ω s‖ ^ 2 := funext fun s => Real.rpow_two _
  rw [e] at this
  exact this

lemma memLp_gradL (hL : IsPeriodicTonelli L θ) {y ω : ℝ → Euc n}
    (hy : ContinuousOn y (Icc 0 T))
    (hω : MemLp ω (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))) :
    MemLp (fun s => gradL L (y s) (ω s)) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, hC0, hC⟩ := hL.norm_gradL_le
  have hg : MemLp (fun s => C * (1 + ‖ω s‖)) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) := by
    have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) :=
      memLp_const 1
    exact (h1.add hω.norm).const_mul C
  refine hg.mono ?_ (Eventually.of_forall fun s => ?_)
  · exact hL.continuous_gradL.comp_aestronglyMeasurable
      (((hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
        hω.aestronglyMeasurable)
  · have := hC (y s) (ω s)
    rw [Real.norm_of_nonneg (by positivity)]
    exact this

/-- The classical argument of the book (lines 189 to 200): along curves `γ j → γ₀` and
velocities `u j ⇀ u₀` weakly in `L²`, the action is lower semicontinuous. The proof compares
`L(γ j, u j)` with its tangent at `u₀` (convexity in `v`), and shows that the zeroth-order term
converges by dominated convergence and the first-order term tends to `0` (strong convergence
of the gradient times weak convergence of the velocity). -/
theorem lsc_of_weak [Fact (1 ≤ ENNReal.ofReal 2)] (hL : IsPeriodicTonelli L θ) (hT : 0 ≤ T)
    {γ : ℕ → ℝ → Euc n} {γ₀ : ℝ → Euc n}
    (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 T)) (hγ₀ : ContinuousOn γ₀ (Icc 0 T))
    (hlim : ∀ s ∈ Icc 0 T, Tendsto (fun j => γ j s) atTop (𝓝 (γ₀ s)))
    {u : ℕ → Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))}
    {u₀ : Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))}
    (hweak : ∀ g : StrongDual ℝ (Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T))),
      Tendsto (fun j => g (u j)) atTop (𝓝 (g u₀)))
    {M : ℝ} (hM : ∀ j, ∫ s in Ioc 0 T, ‖u j s‖ ^ 2 ≤ M)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      fun j => ∫ s in Ioc 0 T, L (γ j s) (u j s)) :
    ∫ s in Ioc 0 T, L (γ₀ s) (u₀ s) ≤
      liminf (fun j => ∫ s in Ioc 0 T, L (γ j s) (u j s)) atTop := by
  have hθ := hL.theta_pos
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  obtain ⟨C, hC0, hC⟩ := hL.norm_gradL_le
  have hω : ∀ j, MemLp (u j) (ENNReal.ofReal 2) μT := fun j => Lp.memLp _
  have hω₀ : MemLp u₀ (ENNReal.ofReal 2) μT := Lp.memLp _
  have hsq₀ : Integrable (fun s => ‖u₀ s‖ ^ 2) μT := integrable_norm_sq hω₀
  have hsq : ∀ j, Integrable (fun s => ‖u j s‖ ^ 2) μT := fun j => integrable_norm_sq (hω j)
  -- the gradient fields
  let H : ℕ → ℝ → Euc n := fun j s => gradL L (γ j s) (u₀ s)
  let H₀ : ℝ → Euc n := fun s => gradL L (γ₀ s) (u₀ s)
  have hHm : ∀ j, MemLp (H j) (ENNReal.ofReal 2) μT := fun j => memLp_gradL hL (hγ j) hω₀
  have hH₀m : MemLp H₀ (ENNReal.ofReal 2) μT := memLp_gradL hL hγ₀ hω₀
  -- integrability of the pieces
  have hI : ∀ j, Integrable (fun s => L (γ j s) (u j s)) μT := fun j =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (intervalIntegrable_lag hL hT (hω j) (hγ j))
  have hA : ∀ j, Integrable (fun s => L (γ j s) (u₀ s)) μT := fun j =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (intervalIntegrable_lag hL hT hω₀ (hγ j))
  have hF : ∀ j, Integrable (fun s => inner ℝ (u j s - u₀ s) (H j s)) μT := fun j =>
    integrable_inner_of_memLp ((hω j).sub hω₀) (hHm j)
  -- the first-order term
  set a : ℕ → ℝ := fun j => ∫ s in Ioc 0 T, L (γ j s) (u₀ s) with ha
  set d : ℕ → ℝ := fun j => ∫ s in Ioc 0 T, inner ℝ (u j s - u₀ s) (H j s) with hd
  set I : ℕ → ℝ := fun j => ∫ s in Ioc 0 T, L (γ j s) (u j s) with hIdef
  have hae : ∀ᵐ s ∂μT, s ∈ Icc (0 : ℝ) T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using Ioc_subset_Icc_self hs
  have had : ∀ j, a j + d j ≤ I j := by
    intro j
    simp only [ha, hd, hIdef]
    rw [← integral_add (hA j) (hF j)]
    refine integral_mono ((hA j).add (hF j)) (hI j) fun s => ?_
    have := hL.tangent_le (γ j s) (u j s) (u₀ s)
    rw [← inner_gradL, real_inner_comm] at this
    exact this
  -- convergence of `a`
  have hat : Tendsto a atTop (𝓝 (∫ s in Ioc 0 T, L (γ₀ s) (u₀ s))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => θ⁻¹ * ‖u₀ s‖ ^ 2 + K)
      (fun j => ?_) ((hsq₀.const_mul θ⁻¹).add (integrable_const K)) (fun j => ?_) ?_
    · exact (hA j).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      have h1 := hb (γ j s) (u₀ s)
      have h2 : 0 ≤ θ / 4 * ‖u₀ s‖ ^ 2 := by positivity
      have h3 : 0 ≤ θ⁻¹ * ‖u₀ s‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [h1.1, h1.2]
    · filter_upwards [hae] with s hs
      exact (hL.continuous_L.tendsto (γ₀ s, u₀ s)).comp
        ((hlim s hs).prodMk_nhds tendsto_const_nhds)
  -- convergence of the gradient
  have hHlim : ∀ᵐ s ∂μT, Tendsto (fun j => H j s) atTop (𝓝 (H₀ s)) := by
    filter_upwards [hae] with s hs
    exact (hL.continuous_gradL.tendsto (γ₀ s, u₀ s)).comp
      ((hlim s hs).prodMk_nhds tendsto_const_nhds)
  have hh : Tendsto (fun j => ∫ s, ‖H j s - H₀ s‖ ^ 2 ∂μT) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μT)
      (F := fun j s => ‖H j s - H₀ s‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun s => 8 * C ^ 2 * (1 + ‖u₀ s‖ ^ 2))
      (fun j => (integrable_norm_sq ((hHm j).sub hH₀m)).aestronglyMeasurable)
      (((integrable_const 1).add hsq₀).const_mul (8 * C ^ 2))
      (fun j => Eventually.of_forall fun s => ?_) ?_
    · simpa using this
    · have h1 : ‖H j s‖ ≤ C * (1 + ‖u₀ s‖) := hC _ _
      have h2 : ‖H₀ s‖ ≤ C * (1 + ‖u₀ s‖) := hC _ _
      have h3 : ‖H j s - H₀ s‖ ≤ 2 * (C * (1 + ‖u₀ s‖)) := by
        linarith [norm_sub_le (H j s) (H₀ s)]
      have h4 : 0 ≤ ‖H j s - H₀ s‖ := norm_nonneg _
      rw [Real.norm_of_nonneg (by positivity)]
      have h5 : ‖H j s - H₀ s‖ ^ 2 ≤ (2 * (C * (1 + ‖u₀ s‖))) ^ 2 := by gcongr
      nlinarith [sq_nonneg (C * (1 - ‖u₀ s‖)), sq_nonneg C, norm_nonneg (u₀ s)]
    · filter_upwards [hHlim] with s hs
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hs).pow 2
      simpa using this
  -- the first-order term tends to zero
  set e : ℕ → ℝ := fun j => ∫ s in Ioc 0 T, inner ℝ (u j s - u₀ s) (H j s - H₀ s) with he
  set w : ℕ → ℝ := fun j => ∫ s in Ioc 0 T, inner ℝ (u j s) (H₀ s) with hw
  have hwlim : Tendsto w atTop (𝓝 (∫ s in Ioc 0 T, inner ℝ (u₀ s) (H₀ s))) :=
    tendsto_integral_inner_of_weak hweak hH₀m
  have hde : ∀ j, d j = e j + (w j - ∫ s in Ioc 0 T, inner ℝ (u₀ s) (H₀ s)) := by
    intro j
    have i1 : Integrable (fun s => inner ℝ (u j s - u₀ s) (H j s - H₀ s)) μT :=
      integrable_inner_of_memLp ((hω j).sub hω₀) ((hHm j).sub hH₀m)
    have i2 : Integrable (fun s => inner ℝ (u j s) (H₀ s)) μT :=
      integrable_inner_of_memLp (hω j) hH₀m
    have i3 : Integrable (fun s => inner ℝ (u₀ s) (H₀ s)) μT :=
      integrable_inner_of_memLp hω₀ hH₀m
    have i23 : Integrable (fun s => inner ℝ (u j s) (H₀ s) - inner ℝ (u₀ s) (H₀ s)) μT :=
      i2.sub i3
    simp only [hd, he, hw]
    calc ∫ s in Ioc 0 T, inner ℝ (u j s - u₀ s) (H j s)
        = ∫ s in Ioc 0 T, (inner ℝ (u j s - u₀ s) (H j s - H₀ s) +
            (inner ℝ (u j s) (H₀ s) - inner ℝ (u₀ s) (H₀ s))) := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          simp only [inner_sub_left, inner_sub_right]
          ring
      _ = _ := by rw [integral_add i1 i23, integral_sub i2 i3]
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = ∫ s in Ioc 0 T, ‖u₀ s‖ ^ 2 := ⟨_, rfl⟩
  have hq : ∀ j, ∫ s in Ioc 0 T, ‖u j s - u₀ s‖ ^ 2 ≤ 2 * M + 2 * N0 := by
    intro j
    have h1 : ∫ s in Ioc 0 T, ‖u j s - u₀ s‖ ^ 2 ≤
        ∫ s in Ioc 0 T, (2 * ‖u j s‖ ^ 2 + 2 * ‖u₀ s‖ ^ 2) := by
      refine integral_mono (integrable_norm_sq ((hω j).sub hω₀))
        (((hsq j).const_mul 2).add (hsq₀.const_mul 2)) fun s => ?_
      have h0 := norm_sub_le (u j s) (u₀ s)
      have h1 := pow_le_pow_left₀ (norm_nonneg (u j s - u₀ s)) h0 2
      nlinarith [sq_nonneg (‖u j s‖ - ‖u₀ s‖)]
    rw [integral_add ((hsq j).const_mul 2) (hsq₀.const_mul 2), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← hN0] at h1
    linarith [hM j]
  have hQ0 : 0 ≤ 2 * M + 2 * N0 := by
    have h0 : 0 ≤ ∫ s in Ioc 0 T, ‖u 0 s - u₀ s‖ ^ 2 :=
      integral_nonneg fun s => by positivity
    linarith [hq 0]
  have het : Tendsto e atTop (𝓝 0) := by
    have hbd : ∀ j, ‖e j‖ ≤ (2 * M + 2 * N0) ^ (1 / 2 : ℝ) *
        (∫ s, ‖H j s - H₀ s‖ ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
      intro j
      have key := abs_integral_inner_le (μ := μT) (f := fun s => u j s - u₀ s)
        (g := fun s => H j s - H₀ s) ((hω j).sub hω₀) ((hHm j).sub hH₀m)
      rw [Real.norm_eq_abs]
      refine key.trans ?_
      have hQ := Real.rpow_le_rpow (integral_nonneg fun s => by positivity) (hq j)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact mul_le_mul_of_nonneg_right hQ
        (Real.rpow_nonneg (integral_nonneg fun s => by positivity) _)
    have hbt : Tendsto (fun j => (2 * M + 2 * N0) ^ (1 / 2 : ℝ) *
        (∫ s, ‖H j s - H₀ s‖ ^ 2 ∂μT) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h1 := (hh.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))).const_mul
        ((2 * M + 2 * N0) ^ (1 / 2 : ℝ))
      simpa [Real.zero_rpow] using h1
    exact squeeze_zero_norm hbd hbt
  have hdt : Tendsto d atTop (𝓝 0) := by
    have := het.add (hwlim.sub_const (∫ s in Ioc 0 T, inner ℝ (u₀ s) (H₀ s)))
    simp only [sub_self, add_zero] at this
    exact this.congr fun j => (hde j).symm
  have hs : Tendsto (fun j => a j + d j) atTop (𝓝 (∫ s in Ioc 0 T, L (γ₀ s) (u₀ s))) := by
    simpa using hat.add hdt
  calc ∫ s in Ioc 0 T, L (γ₀ s) (u₀ s) = liminf (fun j => a j + d j) atTop := hs.liminf_eq.symm
    _ ≤ liminf I atTop :=
        liminf_le_liminf (Eventually.of_forall had) hs.isBoundedUnder_ge
          hbdd.isCoboundedUnder_flip

end Lsc

/-! ### Uniform convergence from equicontinuity -/

/-- Pointwise convergence of paths with a common Hölder-`1/2` modulus on a compact interval is
uniform. -/
lemma tendstoUniformlyOn_of_hoelder {f : ℕ → ℝ → Euc n} {f₀ : ℝ → Euc n} {M a b : ℝ}
    (hM : 0 ≤ M)
    (hH : ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (f j s) (f j t) ≤ M * |s - t| ^ (1 / 2 : ℝ))
    (hH₀ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (f₀ s) (f₀ t) ≤ M * |s - t| ^ (1 / 2 : ℝ))
    (hlim : ∀ s ∈ Icc a b, Tendsto (fun j => f j s) atTop (𝓝 (f₀ s))) :
    TendstoUniformlyOn f f₀ atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hM1 : 0 < M + 1 := by linarith
  set δ : ℝ := (ε / (3 * (M + 1))) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hmod : ∀ s t : ℝ, |s - t| < δ → M * |s - t| ^ (1 / 2 : ℝ) < ε / 3 := by
    intro s t hst
    have h1 : |s - t| ^ (1 / 2 : ℝ) < δ ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (abs_nonneg _) hst (by norm_num)
    have e : δ ^ (1 / 2 : ℝ) = ε / (3 * (M + 1)) := by
      rw [hδ, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [e] at h1
    have h2 : 0 < ε / (3 * (M + 1)) := by positivity
    calc M * |s - t| ^ (1 / 2 : ℝ) ≤ M * (ε / (3 * (M + 1))) := by gcongr
      _ < (M + 1) * (ε / (3 * (M + 1))) := by nlinarith
      _ = ε / 3 := by field_simp
  obtain ⟨c, hcs, hcfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := a) (b := b))
    hδ0
  have hev : ∀ᶠ j in atTop, ∀ x ∈ c, dist (f j x) (f₀ x) < ε / 3 := by
    rw [Filter.eventually_all_finite hcfin]
    intro x hx
    have := (hlim x (hcs hx))
    exact (Metric.tendsto_nhds.1 this) (ε / 3) (by positivity)
  filter_upwards [hev] with j hj s hs
  obtain ⟨x, hxc, hsx⟩ := Set.mem_iUnion₂.1 (hcov hs)
  have hsx' : |s - x| < δ := by simpa [Real.dist_eq] using hsx
  have h1 := hmod s x hsx'
  have h2 := (hH j s hs x (hcs hxc)).trans_lt h1
  have h3 := (hH₀ s hs x (hcs hxc)).trans_lt h1
  have h4 := hj x hxc
  calc dist (f₀ s) (f j s) ≤ dist (f₀ s) (f₀ x) + dist (f₀ x) (f j x) + dist (f j x) (f j s) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have a1 : dist (f₀ x) (f j x) < ε / 3 := by rw [dist_comm]; exact h4
        have a2 : dist (f j x) (f j s) < ε / 3 := by rw [dist_comm]; exact h2
        linarith
    _ = ε := by ring

/-! ### Lemma D.3: compactness and lower semicontinuity -/

section Core

variable {L : Euc n → Euc n → ℝ} {θ : ℝ}

lemma lagAction_congr {T : ℝ} (hT : 0 ≤ T) {x : Euc n} {ω ω' : ℝ → Euc n}
    (h : ω =ᵐ[volume.restrict (Ioc 0 T)] ω') : lagAction L T x ω = lagAction L T x ω' := by
  unfold lagAction
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  refine integral_congr_ae ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with s hs hsm
  rw [path_congr h ⟨hsm.1.le, hsm.2⟩, hs]

lemma exists_subseq_lsc_core (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {C : ℝ}
    {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n} {x₁ : Euc n}
    (hω : ∀ k, Admissible 2 T 0 (ω k)) (hend : ∀ k, path (x k) 0 (ω k) T = x₁)
    (hC : ∀ k, lagAction L T (x k) (ω k) ≤ C) :
    ∃ (φ : ℕ → ℕ) (x₀ : Euc n) (ω₀ : ℝ → Euc n), StrictMono φ ∧ Admissible 2 T 0 ω₀ ∧
      path x₀ 0 ω₀ T = x₁ ∧
      TendstoUniformlyOn (fun j => path (x (φ j)) 0 (ω (φ j))) (path x₀ 0 ω₀) atTop
        (Icc 0 T) ∧
      lagAction L T x₀ ω₀ ≤ liminf (fun j => lagAction L T (x (φ j)) (ω (φ j))) atTop := by
  obtain ⟨M, hM0, hsq, -, hpath, -⟩ := equiAbsolutelyContinuous_of_action_le hL hT hω hC
  have hfact : Fact (1 ≤ ENNReal.ofReal 2) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
  have hsep : IsSeparable (volume.restrict (Ioc (0 : ℝ) T)) := isSeparable_of_sigmaFinite _
  have hωm : ∀ k, MemLp (ω k) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) := hω
  let u : ℕ → Lp (Euc n) (ENNReal.ofReal 2) (volume.restrict (Ioc 0 T)) :=
    fun k => MemLp.toLp (ω k) (hωm k)
  have hnorm : ∀ k, ‖u k‖ = (∫ s, ‖ω k s‖ ^ (2 : ℝ) ∂(volume.restrict (Ioc 0 T))) ^ (1 / (2 : ℝ)) := by
    intro k
    show ‖MemLp.toLp (ω k) (hωm k)‖ = _
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by simp
    rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofReal_ne_top (hωm k),
      h2, one_div]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun s => by positivity) _)
  have hube : ∀ k, ‖u k‖ ≤ M := by
    intro k
    rw [hnorm]
    have h1 : ∫ s, ‖ω k s‖ ^ (2 : ℝ) ∂(volume.restrict (Ioc 0 T)) ≤ M ^ 2 := by
      have := hsq k
      rw [intervalIntegral.integral_of_le hT.le] at this
      simpa [Real.rpow_two] using this
    calc _ ≤ (M ^ 2) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg fun s => by positivity) h1 (by norm_num)
      _ = M := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hM0]
  have hbdd : Bornology.IsBounded (Set.range u) :=
    (isBounded_iff_forall_norm_le).2 ⟨M, by rintro _ ⟨k, rfl⟩; exact hube k⟩
  obtain ⟨u₀, φ, hφ, hweak⟩ := exists_subseq_weakly_tendsto_euclidean
    (μ := volume.restrict (Ioc 0 T)) (ENNReal.one_lt_ofReal.2 (by norm_num))
    ENNReal.ofReal_ne_top hbdd
  -- notation
  let ω' : ℕ → ℝ → Euc n := fun j => ⇑(u (φ j))
  have hadm' : ∀ j, Admissible 2 T 0 (ω' j) := fun j => Lp.memLp _
  have hadm₀ : Admissible 2 T 0 ⇑u₀ := Lp.memLp _
  have hae : ∀ j, ω' j =ᵐ[volume.restrict (Ioc 0 T)] ω (φ j) := fun j =>
    MemLp.coeFn_toLp (hω (φ j))
  set x₀ : Euc n := x₁ - ∫ s in (0 : ℝ)..T, u₀ s with hx₀
  have hend₀ : path x₀ 0 ⇑u₀ T = x₁ := by simp [path, hx₀]
  -- the starting points
  have hxφ : ∀ j, x (φ j) = x₁ - ∫ s in (0 : ℝ)..T, ω' j s := by
    intro j
    have h1 := hend (φ j)
    rw [path_congr (hae j).symm ⟨hT.le, le_rfl⟩] at h1
    simp only [path] at h1
    rw [← h1]; abel
  have hpathω' : ∀ j, ∀ s ∈ Icc (0 : ℝ) T, path (x (φ j)) 0 (ω (φ j)) s =
      x₁ - (∫ σ in (0 : ℝ)..T, ω' j σ) + ∫ σ in (0 : ℝ)..s, ω' j σ := by
    intro j s hs
    rw [← path_congr (hae j) hs]
    simp only [path]
    rw [hxφ j]
  have hlim : ∀ s ∈ Icc (0 : ℝ) T, Tendsto (fun j => path (x (φ j)) 0 (ω (φ j)) s) atTop
      (𝓝 (path x₀ 0 ⇑u₀ s)) := by
    intro s hs
    have h1 := tendsto_integral_of_weak (r := 2) (t := 0) (T := T) (by norm_num)
      (u := fun j => u (φ j)) hweak hs.1 hs.2
    have h2 := tendsto_integral_of_weak (r := 2) (t := 0) (T := T) (by norm_num)
      (u := fun j => u (φ j)) hweak hT.le le_rfl
    have h3 := (h2.neg.const_add x₁).add h1
    have e : path x₀ 0 ⇑u₀ s =
        x₁ + -(∫ σ in (0 : ℝ)..T, u₀ σ) + ∫ σ in (0 : ℝ)..s, u₀ σ := by
      simp only [path, hx₀]; abel
    rw [e]
    refine h3.congr fun j => ?_
    rw [hpathω' j s hs]
    simp only [ω']
    abel
  have hγ : ∀ j, ContinuousOn (path (x (φ j)) 0 (ω' j)) (Icc 0 T) := fun j =>
    continuousOn_path_Icc (by norm_num) hT.le (hadm' j) _
  have hγ₀ : ContinuousOn (path x₀ 0 ⇑u₀) (Icc 0 T) :=
    continuousOn_path_Icc (by norm_num) hT.le hadm₀ _
  have hlim' : ∀ s ∈ Icc (0 : ℝ) T, Tendsto (fun j => path (x (φ j)) 0 (ω' j) s) atTop
      (𝓝 (path x₀ 0 ⇑u₀ s)) := fun s hs =>
    (hlim s hs).congr fun j => path_congr (hae j).symm hs
  have hH : ∀ j, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      dist (path (x (φ j)) 0 (ω (φ j)) s) (path (x (φ j)) 0 (ω (φ j)) t) ≤
        M * |s - t| ^ (1 / 2 : ℝ) := by
    intro j s hs t ht
    rw [dist_eq_norm]
    exact hpath (φ j) t ht s hs
  have hH₀ : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      dist (path x₀ 0 ⇑u₀ s) (path x₀ 0 ⇑u₀ t) ≤ M * |s - t| ^ (1 / 2 : ℝ) := by
    intro s hs t ht
    refine le_of_tendsto' ((hlim' s hs).dist (hlim' t ht)) fun j => ?_
    rw [← path_congr (hae j).symm hs, ← path_congr (hae j).symm ht]
    exact hH j s hs t ht
  have hunif := tendstoUniformlyOn_of_hoelder hM0 hH hH₀ hlim
  have hM' : ∀ j, ∫ s in Ioc 0 T, ‖u (φ j) s‖ ^ 2 ≤ M ^ 2 := by
    intro j
    have : ∫ s in Ioc 0 T, ‖u (φ j) s‖ ^ 2 = ∫ s in Ioc 0 T, ‖ω (φ j) s‖ ^ 2 :=
      integral_congr_ae ((hae j).mono fun s hs => by
        simp only [ω'] at hs
        show ‖(u (φ j)) s‖ ^ 2 = ‖ω (φ j) s‖ ^ 2
        rw [hs])
    rw [this, ← intervalIntegral.integral_of_le hT.le]
    exact hsq _
  have hIeq : ∀ j, ∫ s in Ioc 0 T, L (path (x (φ j)) 0 (ω' j) s) (u (φ j) s) =
      lagAction L T (x (φ j)) (ω (φ j)) := by
    intro j
    rw [lagAction_congr hT.le (hae j).symm, lagAction, intervalIntegral.integral_of_le hT.le]
  have hbdd' : IsBoundedUnder (· ≤ ·) atTop
      fun j => ∫ s in Ioc 0 T, L (path (x (φ j)) 0 (ω' j) s) (u (φ j) s) :=
    isBoundedUnder_of ⟨C, fun j => by rw [hIeq]; exact hC _⟩
  have hl := lsc_of_weak hL hT.le hγ hγ₀ hlim' (u := fun j => u (φ j)) (u₀ := u₀) hweak hM' hbdd'
  have e : (fun j => ∫ s in Ioc 0 T, L (path (x (φ j)) 0 (ω' j) s) (u (φ j) s)) =
      fun j => lagAction L T (x (φ j)) (ω (φ j)) := funext hIeq
  rw [e] at hl
  refine ⟨φ, x₀, ⇑u₀, hφ, hadm₀, hend₀, hunif, ?_⟩
  have e2 : lagAction L T x₀ ⇑u₀ = ∫ s in Ioc 0 T, L (path x₀ 0 ⇑u₀ s) (u₀ s) := by
    unfold lagAction; rw [intervalIntegral.integral_of_le hT.le]
  rw [e2]
  exact hl

/-- **Lemma D.3** (Tran, `appendix-minimizers.tex`, lines 79 to 93, proof lines 181 to 203):
paths ending at `x₁` with action at most `C` have a subsequence converging uniformly to a path with
`L²` velocity ending at `x₁`, whose action is at most the liminf of the actions along the whole
sequence (the book's statement; its proof gives the liminf along the subsequence, and we first pass
to a subsequence realizing the liminf of the whole sequence). The paths are in `ℝⁿ` (lifts), and
`path x₀ 0 ω₀` is absolutely continuous with derivative `ω₀`. -/
theorem exists_subseq_lsc (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {C : ℝ}
    {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n} {x₁ : Euc n}
    (hω : ∀ k, Admissible 2 T 0 (ω k)) (hend : ∀ k, path (x k) 0 (ω k) T = x₁)
    (hC : ∀ k, lagAction L T (x k) (ω k) ≤ C) :
    ∃ (φ : ℕ → ℕ) (x₀ : Euc n) (ω₀ : ℝ → Euc n), StrictMono φ ∧ Admissible 2 T 0 ω₀ ∧
      path x₀ 0 ω₀ T = x₁ ∧
      TendstoUniformlyOn (fun j => path (x (φ j)) 0 (ω (φ j))) (path x₀ 0 ω₀) atTop
        (Icc 0 T) ∧
      lagAction L T x₀ ω₀ ≤ liminf (fun k => lagAction L T (x k) (ω k)) atTop := by
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  have hb' : ∀ y v, θ / 4 * ‖v‖ ^ 2 - K ≤ L y v := fun y v => (hb y v).1
  set A : ℕ → ℝ := fun k => lagAction L T (x k) (ω k) with hA
  have hAup : IsBoundedUnder (· ≤ ·) atTop A := isBoundedUnder_of ⟨C, hC⟩
  have hAlow : IsBoundedUnder (· ≥ ·) atTop A := by
    refine isBoundedUnder_of ⟨-(K * T), fun k => ?_⟩
    have h1 := coercive hL hb' hT.le (hω k) (x k)
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun s _ => by positivity
    have h3 : 0 ≤ θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 := by
      have := hL.theta_pos; positivity
    show -(K * T) ≤ A k
    simp only [hA]
    linarith
  obtain ⟨ψ, hψ, hψtop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := A)
    hAup.isCoboundedUnder_flip hAlow
  obtain ⟨χ, hχ, hχ'⟩ := strictMono_subseq_of_tendsto_atTop hψtop
  obtain ⟨φ', x₀, ω₀, hφ', h1, h2, h3, h4⟩ := exists_subseq_lsc_core hL hT (C := C)
    (x := fun j => x (ψ (χ j))) (ω := fun j => ω (ψ (χ j))) (x₁ := x₁)
    (fun j => hω _) (fun j => hend _) (fun j => hC _)
  refine ⟨fun j => ψ (χ (φ' j)), x₀, ω₀, hχ'.comp hφ', h1, h2, h3, ?_⟩
  have hlim : Tendsto (fun j => A (ψ (χ (φ' j)))) atTop (𝓝 (liminf A atTop)) :=
    (hψ.comp (hχ.tendsto_atTop.comp hφ'.tendsto_atTop))
  exact h4.trans (le_of_eq hlim.liminf_eq)

end Core

end PDEBase.Control

end
