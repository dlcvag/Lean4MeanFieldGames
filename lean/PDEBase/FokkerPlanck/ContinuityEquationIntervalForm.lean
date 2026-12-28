/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The One-Dimensional Continuity Equation: Interval Form and Initial Trace

Let `v` be a bounded Borel velocity on `ℝ × ℝ` and `m (x, t) ≥ 0` a jointly measurable density,
`∫ m (·, t) = 1` for `t ∈ [0, T]`, supported in `[-R, R]`, narrowly continuous in `t ∈ [0, T]`.
Suppose the weak form with initial datum `m₀` (supported in `[-R, R]`)
`∫₀ᵀ ∫ (ψ_t + v ψ_x) m dx dt + ∫ ψ (x, 0) m₀ dx = 0` for all `ψ ∈ C_c¹ (ℝ × [0, T))`.
Then for **every** `C¹` function `ψ` on `ℝ²` and `0 ≤ s ≤ t ≤ T`
`∫ ψ (x, t) m (x, t) dx - ∫ ψ (x, s) m (x, s) dx = ∫_s^t ∫ (ψ_r + v ψ_x) m dx dr`
(`PDEBase.FokkerPlanck.interval_form`), and `m (·, 0) = m₀` almost everywhere
(`PDEBase.FokkerPlanck.initial_trace`).

Proof: test with `ζ (x) τ_k (r) ψ (x, r)`, where `ζ` is a smooth cutoff equal to `1` on the support
and `τ_k` a smooth cutoff in time equal to `1` on `[-1, t - 1/k]` and `0` on `[t, ∞)`; let
`k → ∞`, using continuity of `r ↦ ∫ ψ (x, r) m (x, r) dx` (narrow continuity and uniform continuity
of `ψ` on compact sets). This gives the forward form from `m₀`, valid on `(0, T)` and then, by
continuity, on `[0, T]`. The functions `ψ` are `C¹`, so `deriv` is the genuine partial derivative.

Source: Ambrosio, Gigli and Savaré, *Gradient Flows in Metric Spaces and in the Space of
Probability Measures*, Chapter 8, Lemma 8.1.2 (number to be confirmed).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PDEBase.FokkerPlanck

/-- Test functions `C_c¹ (ℝ × [0, T))`. -/
structure IsTestFunction (T : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (Function.uncurry ψ)
  compact : HasCompactSupport (Function.uncurry ψ)
  vanishes : ∃ T' < T, ∀ x t : ℝ, T' ≤ t → ψ x t = 0

/-- The weak form of `∂ₜ m + ∂ₓ (v m) = 0`, `m (·, 0) = m₀`. -/
def WeakContinuity (T : ℝ) (v m : ℝ → ℝ → ℝ) (m₀ : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ → ℝ, IsTestFunction T ψ →
    (∫ t in Ioo 0 T, ∫ x, (deriv (fun s => ψ x s) t + v x t * deriv (fun y => ψ y t) x) *
      m x t) + ∫ x, ψ x 0 * m₀ x = 0

namespace IntervalForm

/-- `∂ₓ ψ` at fixed time. -/
abbrev dx (ψ : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ := deriv (fun y => ψ y r) x

/-- `∂ₜ ψ` at fixed position. -/
abbrev dt (ψ : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ := deriv (fun s => ψ x s) r

/-- The standing hypotheses: a bounded Borel velocity `v` and a jointly measurable nonnegative
density `m` of probability measures supported in `[-R,R]`, narrowly continuous on `[0,T]`. -/
structure IsDensityCurve (T R V : ℝ) (v m : ℝ → ℝ → ℝ) : Prop where
  T_pos : 0 < T
  R_nonneg : 0 ≤ R
  v_meas : Measurable (Function.uncurry v)
  v_bound : ∀ x t, |v x t| ≤ V
  m_meas : Measurable (Function.uncurry m)
  m_nonneg : ∀ x t, 0 ≤ m x t
  m_supp : ∀ x t, R < |x| → m x t = 0
  m_mass : ∀ t ∈ Icc 0 T, ∫ x, m x t = 1
  narrow : ∀ a : ℝ → ℝ, Continuous a → (∃ c : ℝ, ∀ x, |a x| ≤ c) →
    ContinuousOn (fun t => ∫ x, a x * m x t) (Icc 0 T)

section Basic

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

lemma IsDensityCurve.m_integrable (h : IsDensityCurve T R V v m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => m x t) := by
  by_contra hn
  have := h.m_mass t ht
  rw [integral_undef hn] at this
  exact zero_ne_one this

lemma IsDensityCurve.m_meas_x (h : IsDensityCurve T R V v m) (t : ℝ) : Measurable fun x => m x t :=
  h.m_meas.comp measurable_prodMk_right

lemma IsDensityCurve.V_nonneg (h : IsDensityCurve T R V v m) : 0 ≤ V :=
  (abs_nonneg _).trans (h.v_bound 0 0)

/-- A function bounded on the support, times the density, is integrable. -/
lemma IsDensityCurve.integrable_mul (h : IsDensityCurve T R V v m) {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |x| ≤ R → |f x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => f x * m x t) := by
  refine ((h.m_integrable ht).const_mul C).mono' (hf.mul (h.m_meas_x t)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  by_cases hx : |x| ≤ R
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.m_nonneg x t)]
    exact mul_le_mul_of_nonneg_right (hC x hx) (h.m_nonneg x t)
  · rw [h.m_supp x t (not_le.1 hx)]; simp

lemma IsDensityCurve.abs_integral_le (h : IsDensityCurve T R V v m) {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |x| ≤ R → |f x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T)
    : |∫ x, f x * m x t| ≤ |C| := by
  have h1 : |∫ x, f x * m x t| ≤ ∫ x, |C| * m x t := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.m_integrable ht).const_mul |C|) ?_
    refine Eventually.of_forall fun x => ?_
    by_cases hx : |x| ≤ R
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.m_nonneg x t)]
      exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_abs_self C)) (h.m_nonneg x t)
    · rw [h.m_supp x t (not_le.1 hx)]; simp
  rw [integral_const_mul, h.m_mass t ht, mul_one] at h1
  exact h1

end Basic

/-! ### Derivatives of `C¹` functions of two variables -/

section Deriv

variable {ψ : ℝ → ℝ → ℝ}

lemma diffAt_x (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    DifferentiableAt ℝ (fun y => ψ y r) x := by
  have h := hψ.differentiable one_ne_zero (x, r)
  have h2 : DifferentiableAt ℝ (fun y : ℝ => (y, r)) x :=
    differentiableAt_id.prodMk (differentiableAt_const r)
  exact DifferentiableAt.comp (g := Function.uncurry ψ) x h h2

lemma diffAt_t (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    DifferentiableAt ℝ (fun s => ψ x s) r := by
  have h := hψ.differentiable one_ne_zero (x, r)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (x, s)) r :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact DifferentiableAt.comp (g := Function.uncurry ψ) r h h2

lemma hasDerivAt_x (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    HasDerivAt (fun y => ψ y r) (dx ψ x r) x := (diffAt_x hψ x r).hasDerivAt

lemma hasDerivAt_t (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    HasDerivAt (fun s => ψ x s) (dt ψ x r) r := (diffAt_t hψ x r).hasDerivAt

lemma dx_eq_fderiv (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    dx ψ x r = fderiv ℝ (Function.uncurry ψ) (x, r) (1, 0) := by
  have h := (hψ.differentiable one_ne_zero (x, r)).hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (y, r)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x r)
  exact (h.comp_hasDerivAt x h2).deriv

lemma dt_eq_fderiv (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x r : ℝ) :
    dt ψ x r = fderiv ℝ (Function.uncurry ψ) (x, r) (0, 1) := by
  have h := (hψ.differentiable one_ne_zero (x, r)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) r :=
    (hasDerivAt_const r x).prodMk (hasDerivAt_id r)
  exact (h.comp_hasDerivAt r h2).deriv

lemma continuous_dx (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (dx ψ)) := by
  have : Function.uncurry (dx ψ) = fun p => fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
    funext p; exact dx_eq_fderiv hψ p.1 p.2
  rw [this]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_dt (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (dt ψ)) := by
  have : Function.uncurry (dt ψ) = fun p => fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
    funext p; exact dt_eq_fderiv hψ p.1 p.2
  rw [this]; exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

end Deriv

/-! ### Smooth cutoffs -/

section Cutoffs

/-- The smooth step: `0` on `(-∞,0]`, `1` on `[1,∞)`, nondecreasing. -/
abbrev st : ℝ → ℝ := Real.smoothTransition

/-- The derivative of the smooth step. -/
abbrev sd : ℝ → ℝ := deriv st

lemma one_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma st_contDiff : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff

lemma st_one {w : ℝ} (h : 1 ≤ w) : st w = 1 := Real.smoothTransition.one_of_one_le h

lemma st_zero {w : ℝ} (h : w ≤ 0) : st w = 0 := Real.smoothTransition.zero_of_nonpos h

lemma st_nonneg (w : ℝ) : 0 ≤ st w := Real.smoothTransition.nonneg w

lemma st_le_one (w : ℝ) : st w ≤ 1 := Real.smoothTransition.le_one w

lemma st_contDiff1 : ContDiff ℝ 1 st := st_contDiff.of_le one_le_inf

lemma st_hasDerivAt (w : ℝ) : HasDerivAt st (sd w) w :=
  ((st_contDiff1.differentiable one_ne_zero) w).hasDerivAt

lemma sd_nonneg (w : ℝ) : 0 ≤ sd w := Real.smoothTransition.monotone.deriv_nonneg

lemma sd_eq_zero_of_nonpos {w : ℝ} (hw : w ≤ 0) : sd w = 0 := by
  have h0 : st w = 0 := st_zero hw
  refine IsLocalMin.hasDerivAt_eq_zero (f := st) ?_ (st_hasDerivAt w)
  exact Filter.Eventually.of_forall fun y => by rw [h0]; exact st_nonneg y

lemma sd_eq_zero_of_one_le {w : ℝ} (hw : 1 ≤ w) : sd w = 0 := by
  have h0 : st w = 1 := st_one hw
  refine IsLocalMax.hasDerivAt_eq_zero (f := st) ?_ (st_hasDerivAt w)
  exact Filter.Eventually.of_forall fun y => by rw [h0]; exact st_le_one y

lemma continuous_sd : Continuous sd := by
  exact st_contDiff.continuous_deriv one_le_inf

/-- Spatial cutoff: `1` on `[-(R+1), R+1]`, `0` outside `[-(R+2), R+2]`. -/
def zeta (R x : ℝ) : ℝ := st (R + 2 - x) * st (x + R + 2)

/-- Time cutoff: `1` on `[-1, t - 1/k]`, `0` on `(-∞,-2] ∪ [t,∞)`. -/
def tau (t : ℝ) (k : ℕ) (r : ℝ) : ℝ := st (r + 2) * st (k * (t - r))

lemma zeta_contDiff (R : ℝ) : ContDiff ℝ 1 (zeta R) := by
  have h1 : ContDiff ℝ 1 fun x : ℝ => st (R + 2 - x) :=
    st_contDiff1.comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiff ℝ 1 fun x : ℝ => st (x + R + 2) :=
    st_contDiff1.comp ((contDiff_id.add contDiff_const).add contDiff_const)
  exact h1.mul h2

lemma zeta_eq_one {R x : ℝ} (hx : |x| ≤ R + 1) : zeta R x = 1 := by
  have h := abs_le.1 hx
  unfold zeta
  rw [st_one (by linarith),
    st_one (by linarith)]
  simp

lemma zeta_eq_zero {R x : ℝ} (hx : R + 2 < |x|) : zeta R x = 0 := by
  unfold zeta
  rcases lt_abs.1 hx with h | h
  · rw [st_zero (by linarith)]; simp
  · rw [st_zero (show x + R + 2 ≤ 0 by linarith)]; simp

lemma deriv_zeta {R x : ℝ} (hx : |x| < R + 1) : deriv (zeta R) x = 0 := by
  have hx' := abs_lt.1 hx
  have : zeta R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hmem : Ioo (-(R + 1)) (R + 1) ∈ 𝓝 x := Ioo_mem_nhds hx'.1 hx'.2
    filter_upwards [hmem] with y hy
    exact zeta_eq_one (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [this.deriv_eq]; simp

lemma tau_contDiff (t : ℝ) (k : ℕ) : ContDiff ℝ 1 (tau t k) := by
  have h1 : ContDiff ℝ 1 fun r : ℝ => st (r + 2) :=
    st_contDiff1.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ 1 fun r : ℝ => st (k * (t - r)) :=
    st_contDiff1.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact h1.mul h2

lemma tau_eq {t : ℝ} {k : ℕ} {r : ℝ} (hr : -1 ≤ r) : tau t k r = st (k * (t - r)) := by
  unfold tau
  rw [st_one (by linarith), one_mul]

lemma tau_nonneg (t : ℝ) (k : ℕ) (r : ℝ) : 0 ≤ tau t k r :=
  mul_nonneg (st_nonneg _) (st_nonneg _)

lemma tau_le_one (t : ℝ) (k : ℕ) (r : ℝ) : tau t k r ≤ 1 :=
  by unfold tau; nlinarith [st_le_one (r + 2), st_nonneg (r + 2), st_le_one (k * (t - r)),
    st_nonneg (k * (t - r))]

lemma tau_eq_zero_of_ge {t : ℝ} {k : ℕ} {r : ℝ} (h : t ≤ r) : tau t k r = 0 := by
  unfold tau
  rw [st_zero (show (k : ℝ) * (t - r) ≤ 0 from
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith))]
  simp

lemma tau_eq_zero_of_le {t : ℝ} {k : ℕ} {r : ℝ} (h : r ≤ -2) : tau t k r = 0 := by
  unfold tau
  rw [st_zero (by linarith)]; simp

lemma tau_zero {t : ℝ} {k : ℕ} (h : 1 ≤ k * t) : tau t k 0 = 1 := by
  unfold tau
  rw [st_one (by norm_num), st_one (by simpa using h)]
  simp

lemma hasDerivAt_tau {t : ℝ} {k : ℕ} {r : ℝ} (hr : -1 < r) :
    HasDerivAt (tau t k) (-(k : ℝ) * sd (k * (t - r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => st (k * (t - r))) (sd (k * (t - r)) * (k * (-1))) r := by
    have h2 : HasDerivAt (fun r : ℝ => (k : ℝ) * (t - r)) (k * (-1)) r :=
      ((hasDerivAt_id r).const_sub t).const_mul (k : ℝ)
    exact (st_hasDerivAt _).comp r h2
  have h3 : tau t k =ᶠ[𝓝 r] fun r : ℝ => st (k * (t - r)) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using tau_eq (le_of_lt hy)
  have := h1.congr_of_eventuallyEq h3
  convert this using 1
  ring

end Cutoffs

/-! ### The test function and the two functions of time -/

section Forward

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

/-- `r ↦ ∫ ψ(x,r) m(x,r) dx`. -/
def gfun (ψ : ℝ → ℝ → ℝ) (m : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := ∫ x, ψ x r * m x r

/-- `r ↦ ∫ (ψ_r + v ψ_x) m dx`. -/
def hfun (ψ : ℝ → ℝ → ℝ) (v m : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x, (dt ψ x r + v x r * dx ψ x r) * m x r

/-- The cut-off test function `ζ(x) τ_k(r) ψ(x,r)`. -/
def Psi (R t : ℝ) (k : ℕ) (ψ : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ := zeta R x * tau t k r * ψ x r

variable {ψ : ℝ → ℝ → ℝ}

lemma isTestFn_Psi (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (R : ℝ) {t T : ℝ} (ht : t < T)
    (k : ℕ) : IsTestFunction T (Psi R t k ψ) := by
  refine ⟨?_, ?_, ⟨t, ht, fun x r hr => ?_⟩⟩
  · have : Function.uncurry (Psi R t k ψ) =
        fun p => zeta R p.1 * tau t k p.2 * Function.uncurry ψ p := rfl
    rw [this]
    exact (((zeta_contDiff R).comp contDiff_fst).mul ((tau_contDiff t k).comp contDiff_snd)).mul hψ
  · refine HasCompactSupport.intro (K := Icc (-(R + 2)) (R + 2) ×ˢ Icc (-2) t)
      (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    change zeta R p.1 * tau t k p.2 * ψ p.1 p.2 = 0
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · have : R + 2 < |p.1| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hp
        rcases hp with hp | hp
        · rw [lt_abs]; right; linarith
        · rw [lt_abs]; left; linarith
      rw [zeta_eq_zero this]; simp
    · have : t < p.2 ∨ p.2 < -2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hp
        rcases hp with hp | hp
        · exact Or.inr hp
        · exact Or.inl hp
      rcases this with h | h
      · rw [tau_eq_zero_of_ge h.le]; simp
      · rw [tau_eq_zero_of_le h.le]; simp
  · change zeta R x * tau t k r * ψ x r = 0
    rw [tau_eq_zero_of_ge hr]; simp

lemma dx_Psi (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {R t : ℝ} {k : ℕ} {x : ℝ}
    (hx : |x| < R + 1) (r : ℝ) : dx (Psi R t k ψ) x r = tau t k r * dx ψ x r := by
  have hz : HasDerivAt (zeta R) 0 x := by
    have := ((zeta_contDiff R).differentiable one_ne_zero x).hasDerivAt
    rwa [deriv_zeta hx] at this
  have h2 : HasDerivAt (fun y => zeta R y * tau t k r * ψ y r)
      (0 * tau t k r * ψ x r + zeta R x * tau t k r * dx ψ x r) x :=
    (hz.mul_const (tau t k r)).mul (hasDerivAt_x hψ x r)
  have h3 : dx (Psi R t k ψ) x r = 0 * tau t k r * ψ x r + zeta R x * tau t k r * dx ψ x r :=
    h2.deriv
  rw [h3, zeta_eq_one (by linarith [abs_nonneg x])]
  ring

lemma dt_Psi (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {R t : ℝ} {k : ℕ} {x : ℝ}
    (hx : |x| ≤ R + 1) {r : ℝ} (hr : -1 < r) :
    dt (Psi R t k ψ) x r = -(k : ℝ) * sd (k * (t - r)) * ψ x r + tau t k r * dt ψ x r := by
  have h2 : HasDerivAt (fun s => zeta R x * tau t k s * ψ x s)
      ((0 * tau t k r + zeta R x * (-(k : ℝ) * sd (k * (t - r)))) * ψ x r +
        zeta R x * tau t k r * dt ψ x r) r :=
    ((hasDerivAt_const r (zeta R x)).mul (hasDerivAt_tau (t := t) (k := k) hr)).mul
      (hasDerivAt_t hψ x r)
  have h3 : dt (Psi R t k ψ) x r = (0 * tau t k r + zeta R x * (-(k : ℝ) * sd (k * (t - r)))) *
      ψ x r + zeta R x * tau t k r * dt ψ x r := h2.deriv
  rw [h3, zeta_eq_one hx]
  ring

lemma exists_bound_cont {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ∃ C, ∀ x, |x| ≤ R → |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x hx => by simpa using hC x (mem_Icc.2 (abs_le.1 hx))⟩

lemma exists_bound_cont2 {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (R T : ℝ) :
    ∃ C, ∀ x r, |x| ≤ R → r ∈ Icc 0 T → |f x r| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x r hx hr => by
    simpa using hC (x, r) (mk_mem_prod (mem_Icc.2 (abs_le.1 hx)) hr)⟩

variable (h : IsDensityCurve T R V v m)
include h

lemma bound_g (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    ∃ C, ∀ r ∈ Icc 0 T, |gfun ψ m r| ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_cont2 hψ.continuous R T
  exact ⟨|C|, fun r hr => h.abs_integral_le (fun x hx => hC x r hx hr) hr⟩

lemma integrand_h_bound (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    ∃ C, ∀ x r, |x| ≤ R → r ∈ Icc 0 T → |dt ψ x r + v x r * dx ψ x r| ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_bound_cont2 (continuous_dt hψ) R T
  obtain ⟨C2, hC2⟩ := exists_bound_cont2 (continuous_dx hψ) R T
  refine ⟨C1 + V * |C2|, fun x r hx hr => ?_⟩
  calc |dt ψ x r + v x r * dx ψ x r| ≤ |dt ψ x r| + |v x r| * |dx ψ x r| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C1 + V * |C2| :=
        add_le_add (hC1 x r hx hr) (mul_le_mul (h.v_bound x r)
          ((hC2 x r hx hr).trans (le_abs_self _)) (abs_nonneg _) h.V_nonneg)

lemma bound_h (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    ∃ C, ∀ r ∈ Icc 0 T, |hfun ψ v m r| ≤ C := by
  obtain ⟨C, hC⟩ := integrand_h_bound h hψ
  exact ⟨|C|, fun r hr => h.abs_integral_le (fun x hx => hC x r hx hr) hr⟩

lemma measurable_integrand_h (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Measurable (fun p : ℝ × ℝ => (dt ψ p.1 p.2 + v p.1 p.2 * dx ψ p.1 p.2) * m p.1 p.2) :=
  (((continuous_dt hψ).measurable.add (h.v_meas.mul (continuous_dx hψ).measurable))).mul h.m_meas

lemma measurable_hfun (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) : Measurable (hfun ψ v m) :=
  (StronglyMeasurable.integral_prod_left
    (f := fun x r => (dt ψ x r + v x r * dx ψ x r) * m x r)
    (measurable_integrand_h h hψ).stronglyMeasurable).measurable

lemma measurable_gfun (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) : Measurable (gfun ψ m) :=
  (StronglyMeasurable.integral_prod_left (f := fun x r => ψ x r * m x r)
    (hψ.continuous.measurable.mul h.m_meas).stronglyMeasurable).measurable

lemma integrable_h_slice (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Integrable (fun x => (dt ψ x r + v x r * dx ψ x r) * m x r) := by
  obtain ⟨C, hC⟩ := integrand_h_bound h hψ
  refine h.integrable_mul (f := fun x => dt ψ x r + v x r * dx ψ x r) ?_
    (fun x hx => hC x r hx hr) hr
  exact ((continuous_dt hψ).measurable.comp measurable_prodMk_right).add
    ((h.v_meas.comp measurable_prodMk_right).mul
      ((continuous_dx hψ).measurable.comp measurable_prodMk_right))

lemma integrable_g_slice (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Integrable (fun x => ψ x r * m x r) := by
  obtain ⟨C, hC⟩ := exists_bound_cont2 hψ.continuous R T
  exact h.integrable_mul (f := fun x => ψ x r)
    (hψ.continuous.measurable.comp measurable_prodMk_right) (fun x hx => hC x r hx hr) hr

/-- The inner integral of the weak equation for the cut-off test function. -/
lemma inner_Psi (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {t : ℝ} {k : ℕ} {r : ℝ}
    (hr : r ∈ Icc 0 T) (hr0 : -1 < r) :
    ∫ x, (dt (Psi R t k ψ) x r + v x r * dx (Psi R t k ψ) x r) * m x r =
      (-(k : ℝ) * sd (k * (t - r))) * gfun ψ m r + tau t k r * hfun ψ v m r := by
  have hpt : ∀ x, (dt (Psi R t k ψ) x r + v x r * dx (Psi R t k ψ) x r) * m x r =
      (-(k : ℝ) * sd (k * (t - r))) * (ψ x r * m x r) +
        tau t k r * ((dt ψ x r + v x r * dx ψ x r) * m x r) := by
    intro x
    by_cases hx : |x| ≤ R
    · rw [dt_Psi hψ (by linarith) hr0, dx_Psi hψ (by linarith : |x| < R + 1)]
      ring
    · rw [h.m_supp x r (not_le.1 hx)]; simp
  simp_rw [hpt]
  rw [integral_add ((integrable_g_slice h hψ hr).const_mul _)
    ((integrable_h_slice h hψ hr).const_mul _), integral_const_mul, integral_const_mul]
  rfl


omit h in
lemma integrableOn_Icc_of_bdd {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ r ∈ Icc 0 T, |f r| ≤ C) : IntegrableOn f (Icc 0 T) :=
  Measure.integrableOn_of_bounded (M := C) (by simp) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => by
      simpa [Real.norm_eq_abs] using hb r hr))

/-- `r ↦ ∫ ψ(x,r) m(x,r) dx` is continuous on `[0,T]`. -/
lemma continuousOn_gfun (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    ContinuousOn (gfun ψ m) (Icc 0 T) := by
  intro r0 hr0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have huc := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).uniformContinuousOn_of_continuous
      hψ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ1, hδ1, hu⟩ := huc (ε / 3) (by positivity)
  have hacont : Continuous (fun x => zeta R x * ψ x r0) :=
    (zeta_contDiff R).continuous.mul (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ca, hca⟩ : ∃ c, ∀ x, |zeta R x * ψ x r0| ≤ c := by
    obtain ⟨C, hC⟩ := exists_bound_cont hacont (R + 2)
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : |x| ≤ R + 2
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [zeta_eq_zero (not_le.1 hx)]; simp
  have hn := Metric.continuousWithinAt_iff.1 (h.narrow _ hacont ⟨ca, hca⟩ r0 hr0) (ε / 3)
    (by positivity)
  obtain ⟨δ2, hδ2, hn2⟩ := hn
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr hd => ?_⟩
  have hdd1 : dist r r0 < δ1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hdd2 : dist r r0 < δ2 := lt_of_lt_of_le hd (min_le_right _ _)
  have e1 : ∀ r' ∈ Icc (0 : ℝ) T, ∫ x, zeta R x * ψ x r0 * m x r' = ∫ x, ψ x r0 * m x r' := by
    intro r' _
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show zeta R x * ψ x r0 * m x r' = ψ x r0 * m x r'
    by_cases hx : |x| ≤ R
    · rw [zeta_eq_one (by linarith : |x| ≤ R + 1), one_mul]
    · rw [h.m_supp x r' (not_le.1 hx)]; simp
  have hA := hn2 hr hdd2
  rw [Real.dist_eq] at hA ⊢
  have hr0' := hr0
  obtain ⟨Cb, hCb⟩ := exists_bound_cont2 hψ.continuous R T
  have hint0 : Integrable (fun x => ψ x r0 * m x r) :=
    h.integrable_mul (f := fun x => ψ x r0)
      (hψ.continuous.measurable.comp measurable_prodMk_right)
      (fun x hx => hCb x r0 hx hr0) hr
  have e2 : gfun ψ m r - ∫ x, ψ x r0 * m x r = ∫ x, (ψ x r - ψ x r0) * m x r := by
    unfold gfun
    rw [← integral_sub (integrable_g_slice h hψ hr) hint0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ψ x r * m x r - ψ x r0 * m x r = (ψ x r - ψ x r0) * m x r
    ring
  have e3 : |∫ x, (ψ x r - ψ x r0) * m x r| ≤ ε / 3 := by
    have hb : ∀ x, |x| ≤ R → |ψ x r - ψ x r0| ≤ ε / 3 := by
      intro x hx
      have := hu (x, r) (mk_mem_prod (mem_Icc.2 (abs_le.1 hx)) hr) (x, r0)
        (mk_mem_prod (mem_Icc.2 (abs_le.1 hx)) hr0) (by
          rw [Prod.dist_eq]; simpa using hdd1)
      simpa [Real.dist_eq] using this.le
    have := h.abs_integral_le (f := fun x => ψ x r - ψ x r0) hb hr
    exact this.trans (le_of_eq (abs_of_nonneg (by positivity)))
  have e4 : ∫ x, ψ x r0 * m x r = ∫ x, zeta R x * ψ x r0 * m x r := (e1 r hr).symm
  have e5 : gfun ψ m r0 = ∫ x, zeta R x * ψ x r0 * m x r0 := by
    rw [e1 r0 hr0]; rfl
  rw [e5]
  have : gfun ψ m r - ∫ x, zeta R x * ψ x r0 * m x r0 =
      (∫ x, (ψ x r - ψ x r0) * m x r) +
        ((∫ x, zeta R x * ψ x r0 * m x r) - ∫ x, zeta R x * ψ x r0 * m x r0) := by
    rw [← e4]; linarith [e2]
  rw [this]
  calc |(∫ x, (ψ x r - ψ x r0) * m x r) +
        ((∫ x, zeta R x * ψ x r0 * m x r) - ∫ x, zeta R x * ψ x r0 * m x r0)|
      ≤ |∫ x, (ψ x r - ψ x r0) * m x r| +
        |(∫ x, zeta R x * ψ x r0 * m x r) - ∫ x, zeta R x * ψ x r0 * m x r0| := abs_add_le _ _
    _ < ε := by linarith

omit h in
lemma tendsto_tau_h {t : ℝ} (ht0 : 0 < t) (htT : t < T) {H : ℝ → ℝ} (hHm : Measurable H) {B : ℝ}
    (hB : ∀ r ∈ Icc 0 T, |H r| ≤ B) :
    Tendsto (fun k : ℕ => ∫ r in Ioo 0 T, tau t k r * H r) atTop
      (𝓝 (∫ r in Ioo 0 t, H r)) := by
  have hlim : ∫ r in Ioo 0 t, H r = ∫ r in Ioo 0 T, (Iio t).indicator H r := by
    have hset : Iio t ∩ Ioo 0 T = Ioo 0 t := by
      ext r; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
      constructor
      · rintro ⟨b, a, _⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => |B|) (fun k => ?_) (by simp) ?_ ?_
  · exact (((tau_contDiff t k).continuous.measurable).mul hHm).aestronglyMeasurable
  · intro k
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tau_nonneg t k r)]
    calc tau t k r * |H r| ≤ 1 * |B| :=
          mul_le_mul (tau_le_one _ _ _) ((hB r ⟨hr.1.le, hr.2.le⟩).trans (le_abs_self B))
            (abs_nonneg _) zero_le_one
      _ = |B| := one_mul _
  · have hnull : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), r ≠ t := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      have : ∀ᵐ r : ℝ, r ≠ t := by
        simpa [ae_iff] using (measure_singleton t : volume {t} = 0)
      filter_upwards [this] with r hr _ using hr
    filter_upwards [hnull, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [Set.indicator_of_mem (show r ∈ Iio t from hlt)]
      have hpos : 0 < t - r := by linarith
      have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * (t - r) :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      change H r = tau t k r * H r
      rw [tau_eq (by linarith [hmem.1]), st_one hk, one_mul]
    · rw [Set.indicator_of_notMem (show r ∉ Iio t from not_lt.2 hgt.le)]
      simp [tau_eq_zero_of_ge hgt.le]


omit h in
lemma continuous_rho (t : ℝ) (k : ℕ) : Continuous fun r : ℝ => (k : ℝ) * sd (k * (t - r)) :=
  continuous_const.mul
    (continuous_sd.comp (continuous_const.mul (continuous_const.sub continuous_id)))

lemma integral_rho {t : ℝ} (ht0 : 0 < t) (htT : t < T) {k : ℕ} (hk : 1 ≤ (k : ℝ) * t) :
    ∫ r in Ioo 0 T, (k : ℝ) * sd (k * (t - r)) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.T_pos.le]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ => -st (k * (t - r))) ((k : ℝ) * sd (k * (t - r))) r := by
    intro r _
    have h2 : HasDerivAt (fun r : ℝ => (k : ℝ) * (t - r)) ((k : ℝ) * (-1)) r :=
      ((hasDerivAt_id r).const_sub t).const_mul _
    have h3 : HasDerivAt (fun r : ℝ => -st (k * (t - r)))
        (-(sd (k * (t - r)) * ((k : ℝ) * -1))) r := ((st_hasDerivAt _).comp r h2).neg
    convert h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_rho t k).intervalIntegrable _ _)]
  have h1 : st (k * (t - T)) = 0 :=
    st_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith))
  have h2 : st (k * (t - 0)) = 1 := st_one (by simpa using hk)
  simp only [h1, h2]; ring

lemma tendsto_dtau_g {t : ℝ} (ht0 : 0 < t) (htT : t < T) {g : ℝ → ℝ} (hgm : Measurable g)
    (hgc : ContinuousOn g (Icc 0 T)) {C : ℝ} (hC : ∀ r ∈ Icc 0 T, |g r| ≤ C) :
    Tendsto (fun k : ℕ => ∫ r in Ioo 0 T, (-(k : ℝ) * sd (k * (t - r))) * g r) atTop
      (𝓝 (-g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousWithinAt_iff.1 (hgc t ⟨ht0.le, htT.le⟩) (ε / 2)
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ t)
  refine ⟨N, fun k hk => ?_⟩
  have hmin : 0 < min δ t := lt_min hδ ht0
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 1 / min δ t < k := lt_of_lt_of_le hN hkN
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity) hk1
  have hk2 : 1 < (k : ℝ) * min δ t := by
    rwa [div_lt_iff₀ hmin] at hk1
  have hkt : 1 ≤ (k : ℝ) * t := by
    have := mul_le_mul_of_nonneg_left (min_le_right δ t) hkpos.le
    linarith
  have hkδ : (k : ℝ) * min δ t ≤ k * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) hkpos.le
  set ρ : ℝ → ℝ := fun r => (k : ℝ) * sd (k * (t - r)) with hρ
  have hρnn : ∀ r, 0 ≤ ρ r := fun r => mul_nonneg hkpos.le (sd_nonneg _)
  have hρint : IntegrableOn ρ (Ioo 0 T) :=
    ((continuous_rho t k).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hI : ∫ r in Ioo 0 T, ρ r = 1 := integral_rho h ht0 htT hkt
  have hρgint : IntegrableOn (fun r => ρ r * g r) (Ioo 0 T) := by
    refine (hρint.const_mul |C|).mono'
      ((continuous_rho t k).measurable.mul hgm).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρnn r), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC r ⟨hr.1.le, hr.2.le⟩).trans (le_abs_self C)) (hρnn r)
  have hkey : (∫ r in Ioo 0 T, (-(k : ℝ) * sd (k * (t - r))) * g r) + g t =
      ∫ r in Ioo 0 T, (-ρ r) * (g r - g t) := by
    have e1 : ∀ r, (-ρ r) * (g r - g t) = -(ρ r * g r) + g t * ρ r := fun r => by ring
    have e2 : ∀ r, (-(k : ℝ) * sd (k * (t - r))) * g r = -(ρ r * g r) := fun r => by
      simp only [hρ]; ring
    have hneg : IntegrableOn (fun r => -(ρ r * g r)) (Ioo 0 T) := hρgint.neg
    simp_rw [e1, e2]
    rw [integral_add hneg (hρint.const_mul _), integral_neg, integral_const_mul, hI]
    ring
  rw [Real.dist_eq]
  have : (∫ r in Ioo 0 T, (-(k : ℝ) * sd (k * (t - r))) * g r) - -g t =
      ∫ r in Ioo 0 T, (-ρ r) * (g r - g t) := by rw [← hkey]; ring
  rw [this]
  have hb : |∫ r in Ioo 0 T, (-ρ r) * (g r - g t)| ≤ ε / 2 * ∫ r in Ioo 0 T, ρ r := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hρint.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hρnn r), mul_comm]
    by_cases hz : sd (k * (t - r)) = 0
    · have : ρ r = 0 := by simp [hρ, hz]
      rw [this]; simp
    · have h0 : 0 < (k : ℝ) * (t - r) := lt_of_not_ge fun h' => hz (sd_eq_zero_of_nonpos h')
      have h1 : (k : ℝ) * (t - r) < 1 := lt_of_not_ge fun h' => hz (sd_eq_zero_of_one_le h')
      have hrt : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h3 : 0 < t - r := pos_of_mul_pos_right h0 hkpos.le
        constructor <;> nlinarith
      have := hgδ ⟨hr.1.le, hr.2.le⟩ hrt
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_right this.le (hρnn r)
  rw [hI, mul_one] at hb
  linarith

/-- The forward form on the open interval `(0,T)`. -/
lemma forward_form_open {m0 : ℝ → ℝ} (hw : WeakContinuity T v m m0)
    (hm0s : ∀ᵐ x, R < |x| → m0 x = 0) (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {t : ℝ}
    (ht0 : 0 < t) (htT : t < T) :
    gfun ψ m t = (∫ x, ψ x 0 * m0 x) + ∫ r in Ioo 0 t, hfun ψ v m r := by
  obtain ⟨Cg, hCg⟩ := bound_g h hψ
  obtain ⟨Ch, hCh⟩ := bound_h h hψ
  have hgm := measurable_gfun h hψ
  have hhm := measurable_hfun h hψ
  have hgc := continuousOn_gfun h hψ
  have hI1 := tendsto_dtau_g h ht0 htT hgm hgc hCg
  have hI2 := tendsto_tau_h ht0 htT hhm hCh
  have hgint : IntegrableOn (gfun ψ m) (Ioo 0 T) :=
    (integrableOn_Icc_of_bdd hgm hCg).mono_set Ioo_subset_Icc_self
  have hhint : IntegrableOn (hfun ψ v m) (Ioo 0 T) :=
    (integrableOn_Icc_of_bdd hhm hCh).mono_set Ioo_subset_Icc_self
  have hlim := (hI1.add hI2).add_const (∫ x, ψ x 0 * m0 x)
  have hev : ∀ᶠ k : ℕ in atTop,
      (∫ r in Ioo 0 T, (-(k : ℝ) * sd (k * (t - r))) * gfun ψ m r) +
        (∫ r in Ioo 0 T, tau t k r * hfun ψ v m r) + ∫ x, ψ x 0 * m0 x = 0 := by
    have hk : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * t :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const ht0).eventually_ge_atTop 1
    filter_upwards [hk] with k hk
    have hweak := hw (Psi R t k ψ) (isTestFn_Psi hψ R htT k)
    have e1 : ∫ r in Ioo 0 T, ∫ x, (dt (Psi R t k ψ) x r + v x r * dx (Psi R t k ψ) x r) *
        m x r = ∫ r in Ioo 0 T, ((-(k : ℝ) * sd (k * (t - r))) * gfun ψ m r +
          tau t k r * hfun ψ v m r) :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        inner_Psi h hψ ⟨hr.1.le, hr.2.le⟩ (by linarith [hr.1])
    have hA : IntegrableOn (fun r => (-(k : ℝ) * sd (k * (t - r))) * gfun ψ m r) (Ioo 0 T) := by
      have hc : Continuous fun r : ℝ => -(k : ℝ) * sd (k * (t - r)) :=
        continuous_const.mul (continuous_sd.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
      obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        hc.continuousOn
      refine Measure.integrableOn_of_bounded (M := D * |Cg|) (by simp)
        (hc.measurable.mul hgm).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa using hD r ⟨hr.1.le, hr.2.le⟩)
        ((hCg r ⟨hr.1.le, hr.2.le⟩).trans (le_abs_self _)) (abs_nonneg _)
        ((norm_nonneg _).trans (hD r ⟨hr.1.le, hr.2.le⟩))
    have hB : IntegrableOn (fun r => tau t k r * hfun ψ v m r) (Ioo 0 T) := by
      refine Measure.integrableOn_of_bounded (M := |Ch|) (by simp)
        (((tau_contDiff t k).continuous.measurable.mul hhm)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tau_nonneg t k r)]
      calc tau t k r * |hfun ψ v m r| ≤ 1 * |Ch| :=
            mul_le_mul (tau_le_one _ _ _) ((hCh r ⟨hr.1.le, hr.2.le⟩).trans (le_abs_self _))
              (abs_nonneg _) zero_le_one
        _ = |Ch| := one_mul _
    have e2 : ∫ x, Psi R t k ψ x 0 * m0 x = ∫ x, ψ x 0 * m0 x := by
      refine integral_congr_ae ?_
      filter_upwards [hm0s] with x hx
      by_cases hxR : |x| ≤ R
      · simp only [Psi, zeta_eq_one (by linarith : |x| ≤ R + 1), tau_zero hk, one_mul]
      · rw [hx (not_le.1 hxR)]; simp
    rw [e1, integral_add hA hB, e2] at hweak
    exact hweak
  have hlim' : Tendsto (fun k : ℕ =>
      (∫ r in Ioo 0 T, (-(k : ℝ) * sd (k * (t - r))) * gfun ψ m r) +
        (∫ r in Ioo 0 T, tau t k r * hfun ψ v m r) + ∫ x, ψ x 0 * m0 x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  have := tendsto_nhds_unique hlim hlim'
  linarith


variable {m0 : ℝ → ℝ}

lemma intervalIntegrable_hfun (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    IntervalIntegrable (hfun ψ v m) volume 0 T := by
  obtain ⟨Ch, hCh⟩ := bound_h h hψ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.T_pos.le]
  exact integrableOn_Icc_of_bdd (measurable_hfun h hψ) hCh

/-- The forward form on the closed interval `[0,T]`. -/
theorem forward_form (hw : WeakContinuity T v m m0) (hm0s : ∀ᵐ x, R < |x| → m0 x = 0)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    gfun ψ m t = (∫ x, ψ x 0 * m0 x) + ∫ r in (0 : ℝ)..t, hfun ψ v m r := by
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume)
    (f := hfun ψ v m) (by
      rw [uIcc_of_le h.T_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le h.T_pos.le).1
        (intervalIntegrable_hfun h hψ))
  rw [uIcc_of_le h.T_pos.le] at hprim
  have hF : EqOn (gfun ψ m)
      (fun t => (∫ x, ψ x 0 * m0 x) + ∫ r in (0 : ℝ)..t, hfun ψ v m r) (Icc 0 T) := by
    refine Set.EqOn.of_subset_closure (s := Ioo 0 T) ?_ (continuousOn_gfun h hψ)
      (continuousOn_const.add hprim) Ioo_subset_Icc_self
      (closure_Ioo h.T_pos.ne).symm.subset
    intro t ht
    simp only
    rw [forward_form_open h hw hm0s hψ ht.1 ht.2, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  exact hF ht

/-- **Interval form** of the continuity equation: for every `C¹` function `ψ` on `ℝ²` and
`0 ≤ s ≤ t ≤ T`. -/
theorem interval_form (hw : WeakContinuity T v m m0) (hm0s : ∀ᵐ x, R < |x| → m0 x = 0)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ x, ψ x t * m x t) - ∫ x, ψ x s * m x s =
      ∫ r in s..t, ∫ x, (dt ψ x r + v x r * dx ψ x r) * m x r := by
  have hint := intervalIntegrable_hfun h hψ
  have h1 : IntervalIntegrable (hfun ψ v m) volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le h.T_pos.le, uIcc_of_le (hs.trans hst)]
                      exact Icc_subset_Icc le_rfl ht)
  have h2 : IntervalIntegrable (hfun ψ v m) volume 0 s :=
    hint.mono_set (by rw [uIcc_of_le h.T_pos.le, uIcc_of_le hs]
                      exact Icc_subset_Icc le_rfl (hst.trans ht))
  have e1 := forward_form h hw hm0s hψ ⟨hs.trans hst, ht⟩
  have e2 := forward_form h hw hm0s hψ ⟨hs, hst.trans ht⟩
  have e3 := intervalIntegral.integral_interval_sub_left h1 h2
  unfold gfun hfun at e1 e2 e3
  linarith

/-- The initial trace: `m(·,0) = m₀` almost everywhere. -/
theorem initial_trace (hw : WeakContinuity T v m m0) (hm0s : ∀ᵐ x, R < |x| → m0 x = 0)
    (hm0 : Integrable m0) : (fun x => m x 0) =ᵐ[volume] m0 := by
  refine ae_eq_of_integral_contDiff_smul_eq (h.m_integrable ⟨le_rfl, h.T_pos.le⟩).locallyIntegrable
    hm0.locallyIntegrable ?_
  intro g hg _
  have hψ : ContDiff ℝ 1 (Function.uncurry fun (x : ℝ) (_ : ℝ) => g x) :=
    (hg.of_le one_le_inf).comp contDiff_fst
  have := forward_form h hw hm0s hψ (t := 0) ⟨le_rfl, h.T_pos.le⟩
  simpa [gfun, smul_eq_mul] using this

end Forward

end IntervalForm

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ} {m₀ : ℝ → ℝ}

/-- **Interval form** of the continuity equation: for every `C¹` function `ψ` on `ℝ²` and
`0 ≤ s ≤ t ≤ T`. All integrands are integrable (a bounded measurable factor times a density
supported in `[-R, R]`). -/
theorem interval_form (hT : 0 < T) (hR : 0 ≤ R)
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ x t, |v x t| ≤ V)
    (hm : Measurable (Function.uncurry m)) (hm0 : ∀ x t, 0 ≤ m x t)
    (hsupp : ∀ x t, R < |x| → m x t = 0) (hmass : ∀ t ∈ Icc 0 T, ∫ x, m x t = 1)
    (hnarrow : ∀ a : ℝ → ℝ, Continuous a → (∃ c, ∀ x, |a x| ≤ c) →
      ContinuousOn (fun t => ∫ x, a x * m x t) (Icc 0 T))
    (hweak : WeakContinuity T v m m₀) (hm0s : ∀ᵐ x, R < |x| → m₀ x = 0)
    {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ x, ψ x t * m x t) - ∫ x, ψ x s * m x s =
      ∫ r in s..t, ∫ x, (deriv (fun u => ψ x u) r + v x r * deriv (fun y => ψ y r) x) *
        m x r :=
  IntervalForm.interval_form ⟨hT, hR, hv, hvb, hm, hm0, hsupp, hmass, hnarrow⟩ hweak hm0s hψ hs
    hst ht

/-- **Initial trace**: `m (·, 0) = m₀` almost everywhere. -/
theorem initial_trace (hT : 0 < T) (hR : 0 ≤ R)
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ x t, |v x t| ≤ V)
    (hm : Measurable (Function.uncurry m)) (hm0 : ∀ x t, 0 ≤ m x t)
    (hsupp : ∀ x t, R < |x| → m x t = 0) (hmass : ∀ t ∈ Icc 0 T, ∫ x, m x t = 1)
    (hnarrow : ∀ a : ℝ → ℝ, Continuous a → (∃ c, ∀ x, |a x| ≤ c) →
      ContinuousOn (fun t => ∫ x, a x * m x t) (Icc 0 T))
    (hweak : WeakContinuity T v m m₀) (hm0s : ∀ᵐ x, R < |x| → m₀ x = 0)
    (hm₀ : Integrable m₀) : (fun x => m x 0) =ᵐ[volume] m₀ :=
  IntervalForm.initial_trace ⟨hT, hR, hv, hvb, hm, hm0, hsupp, hmass, hnarrow⟩ hweak hm0s hm₀

end PDEBase.FokkerPlanck
