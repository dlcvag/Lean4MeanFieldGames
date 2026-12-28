/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Soliton solutions of the Korteweg–de Vries equation

In Section 4.2.1.b ("Solitons", printed pp. 178–180), L. C. Evans,
*Partial Differential Equations*, 2nd ed. (2010), derives the traveling-wave soliton family
`u(x, t) = (σ / 2) sech²((√σ / 2) (x - σ t - c))` for the Korteweg–de Vries (KdV) equation
`u_t + 6 u u_x + u_{xxx} = 0`, where `σ > 0` is the wave speed and `c ∈ ℝ` is the phase shift.

Because Mathlib does not define `Real.sech`, we write `sech²(θ)` as `(Real.cosh θ)⁻¹ ^ 2`; since
`Real.cosh θ > 0` for all `θ : ℝ`, the reciprocal never divides by zero. While Evans states the
PDE on `ℝ × (0, ∞)` and the soliton formula for `x ∈ ℝ, t ≥ 0`, the profile is smooth on all of
`ℝ × ℝ` and satisfies `u_t + 6 u u_x + u_{xxx} = 0` everywhere on `ℝ × ℝ`. All numerical
coefficients in Evans (2nd ed., p. 180) satisfy the equation without correction.

## Main declarations

* `PDEBase.Hyperbolic.kdvSoliton`: the KdV soliton `u(x, t)` of speed `σ` and phase `c`.
* `PDEBase.Hyperbolic.kdvSoliton_contDiff`: `kdvSoliton σ c` is `C^∞` on `ℝ × ℝ`.
* `PDEBase.Hyperbolic.kdvSoliton_kdv_eq`: for `σ > 0`, `kdvSoliton σ c` solves
  `u_t + 6 u u_x + u_{xxx} = 0` on all of `ℝ × ℝ`.
-/

noncomputable section

namespace PDEBase.Hyperbolic

/-- The Korteweg–de Vries soliton of wave speed `σ` and phase shift `c`:
`u(x, t) = (σ / 2) * (cosh ((√σ / 2) * (x - σ * t - c)))⁻¹ ^ 2`
(Evans, *Partial Differential Equations*, 2nd ed., §4.2.1.b, printed p. 180).

Mathlib has no `Real.sech`, so `sech²(θ)` is written as `(Real.cosh θ)⁻¹ ^ 2`, which is identical
because `Real.cosh θ > 0` for every `θ : ℝ`. -/
def kdvSoliton (σ c x t : ℝ) : ℝ :=
  σ / 2 * (Real.cosh (Real.sqrt σ / 2 * (x - σ * t - c)))⁻¹ ^ 2

/-- **KdV soliton smoothness** (Evans §4.2.1.b, printed p. 180). For any parameters `σ, c : ℝ`,
the function `(x, t) ↦ kdvSoliton σ c x t` belongs to `C^∞(ℝ × ℝ)`, ensuring that all spatial and
temporal partial derivatives exist everywhere on `ℝ × ℝ`. -/
theorem kdvSoliton_contDiff (σ c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kdvSoliton σ c p.1 p.2) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.sqrt σ / 2 * (p.1 - σ * p.2 - c)) :=
    contDiff_const.mul ((contDiff_fst.sub (contDiff_const.mul contDiff_snd)).sub contDiff_const)
  have hcosh : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.cosh (Real.sqrt σ / 2 * (p.1 - σ * p.2 - c))) :=
    Real.contDiff_cosh.comp harg
  exact contDiff_const.mul ((hcosh.inv fun p => (Real.cosh_pos _).ne').pow 2)

/-- The one-variable traveling-wave profile `v(s) = (σ / 2) sech²((√σ / 2) (s - c))`
(Evans §4.2.1.b, printed p. 179). -/
private def solitonProfile (σ c s : ℝ) : ℝ :=
  σ / 2 * (Real.cosh (Real.sqrt σ / 2 * (s - c)))⁻¹ ^ 2

private lemma kdvSoliton_eq_profile (σ c x t : ℝ) :
    kdvSoliton σ c x t = solitonProfile σ c (x - σ * t) := by
  simp only [kdvSoliton, solitonProfile, sub_right_comm]

private lemma hasDerivAt_inv_cosh_pow (k c : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun r => (Real.cosh (k * (r - c)))⁻¹ ^ m)
      (-(m : ℝ) * k * Real.sinh (k * (s - c)) * (Real.cosh (k * (s - c)))⁻¹ ^ (m + 1)) s := by
  set θ : ℝ → ℝ := fun r => k * (r - c)
  have hθ : HasDerivAt θ k s := by
    simpa using ((hasDerivAt_id s).sub_const c).const_mul k
  have hcosh : HasDerivAt (fun r => Real.cosh (θ r)) (Real.sinh (θ s) * k) s :=
    (Real.hasDerivAt_cosh (θ s)).comp s hθ
  have hne : Real.cosh (θ s) ≠ 0 := (Real.cosh_pos (θ s)).ne'
  have hinv : HasDerivAt (fun r => (Real.cosh (θ r))⁻¹)
      (-(Real.sinh (θ s) * k) / Real.cosh (θ s) ^ 2) s :=
    hcosh.inv hne
  rcases m with _ | n
  · simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
    exact hasDerivAt_const s 1
  · convert hinv.pow (n + 1) using 1
    dsimp only [θ] at hne ⊢
    rw [pow_succ, pow_succ]
    push_cast
    field_simp [hne]

private lemma hasDerivAt_solitonProfile (σ c s : ℝ) :
    HasDerivAt (solitonProfile σ c)
      (-(σ * (Real.sqrt σ / 2)) * Real.sinh (Real.sqrt σ / 2 * (s - c)) *
        (Real.cosh (Real.sqrt σ / 2 * (s - c)))⁻¹ ^ 3) s := by
  unfold solitonProfile
  have h := (hasDerivAt_inv_cosh_pow (Real.sqrt σ / 2) c 2 s).const_mul (σ / 2)
  convert h using 1
  push_cast
  ring

/-- Evans §4.2.1.b, eq. (7) with `a = 0` (printed p. 179): `v'' = σ v - 3 v²`. -/
private lemma hasDerivAt_deriv_solitonProfile {σ : ℝ} (hσ : 0 < σ) (c s : ℝ) :
    HasDerivAt (deriv (solitonProfile σ c))
      (σ * solitonProfile σ c s - 3 * solitonProfile σ c s ^ 2) s := by
  set k := Real.sqrt σ / 2
  have hk_sq : k ^ 2 = σ / 4 := by
    simp only [k, div_pow, Real.sq_sqrt hσ.le]
    norm_num
  have hderiv_eq : deriv (solitonProfile σ c) = fun r =>
      -(σ * k) * Real.sinh (k * (r - c)) * (Real.cosh (k * (r - c)))⁻¹ ^ 3 :=
    funext fun r => (hasDerivAt_solitonProfile σ c r).deriv
  rw [hderiv_eq]
  have hθ : HasDerivAt (fun r => k * (r - c)) k s := by
    simpa using ((hasDerivAt_id s).sub_const c).const_mul k
  have hsinh : HasDerivAt (fun r => Real.sinh (k * (r - c)))
      (Real.cosh (k * (s - c)) * k) s :=
    hθ.sinh
  have hpow3 := hasDerivAt_inv_cosh_pow k c 3 s
  have hprod := ((hsinh.const_mul (-(σ * k))).mul hpow3)
  convert hprod using 1
  set C := Real.cosh (k * (s - c))
  set S := Real.sinh (k * (s - c))
  have hC : C ≠ 0 := (Real.cosh_pos _).ne'
  have hS_sq : S ^ 2 = C ^ 2 - 1 := by
    have hid := Real.cosh_sq_sub_sinh_sq (k * (s - c))
    linarith
  have hv : solitonProfile σ c s = σ / 2 * C⁻¹ ^ 2 := rfl
  rw [hv]
  push_cast
  have hgoal :
      σ * (σ / 2 * C⁻¹ ^ 2) - 3 * (σ / 2 * C⁻¹ ^ 2) ^ 2 =
        -(σ * k) * (C * k) * C⁻¹ ^ 3 + -(σ * k) * S * (-3 * k * S * C⁻¹ ^ 4) := by
    calc
      σ * (σ / 2 * C⁻¹ ^ 2) - 3 * (σ / 2 * C⁻¹ ^ 2) ^ 2
          = σ ^ 2 / 2 * C⁻¹ ^ 2 - 3 * (σ ^ 2 / 4) * C⁻¹ ^ 4 := by ring
      _ = -(σ * k ^ 2) * (C ^ 2 - 3 * (C ^ 2 - 1)) * C⁻¹ ^ 4 := by
          rw [hk_sq]
          field_simp [hC]
          ring
      _ = -(σ * k ^ 2) * (C ^ 2 - 3 * S ^ 2) * C⁻¹ ^ 4 := by rw [hS_sq]
      _ = -(σ * k) * (C * k) * C⁻¹ ^ 3 + -(σ * k) * S * (-3 * k * S * C⁻¹ ^ 4) := by
          field_simp [hC]
          ring
  exact hgoal

/-- Evans §4.2.1.b, eq. (6) (printed p. 178): `v''' = σ v' - 6 v v'`. -/
private lemma deriv_three_solitonProfile {σ : ℝ} (hσ : 0 < σ) (c s : ℝ) :
    deriv (deriv (deriv (solitonProfile σ c))) s =
      σ * deriv (solitonProfile σ c) s -
        6 * solitonProfile σ c s * deriv (solitonProfile σ c) s := by
  have h2 : deriv (deriv (solitonProfile σ c)) =
      fun r => σ * solitonProfile σ c r - 3 * solitonProfile σ c r ^ 2 :=
    funext fun r => (hasDerivAt_deriv_solitonProfile hσ c r).deriv
  rw [h2]
  have hv : HasDerivAt (solitonProfile σ c) (deriv (solitonProfile σ c) s) s :=
    (hasDerivAt_solitonProfile σ c s).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun r => σ * solitonProfile σ c r - 3 * solitonProfile σ c r ^ 2)
      (σ * deriv (solitonProfile σ c) s -
        6 * solitonProfile σ c s * deriv (solitonProfile σ c) s) s := by
    convert (hv.const_mul σ).sub ((hv.pow 2).const_mul 3) using 1
    push_cast
    ring
  exact h3.deriv

/-- **KdV soliton solves the Korteweg–de Vries equation** (Evans §4.2.1.b, printed p. 180).
For every wave speed `σ > 0` and phase shift `c ∈ ℝ`, `u = kdvSoliton σ c` satisfies
`u_t + 6 u u_x + u_{xxx} = 0` at every `(x, t) ∈ ℝ × ℝ`.

While Evans states the KdV equation (4) on `ℝ × (0, ∞)` and writes the soliton formula on p. 180
for `x ∈ ℝ, t ≥ 0`, the formula defines a `C^∞` function on all of `ℝ × ℝ` (`kdvSoliton_contDiff`)
and satisfies the PDE identically on `ℝ × ℝ`. -/
theorem kdvSoliton_kdv_eq {σ : ℝ} (hσ : 0 < σ) (c x t : ℝ) :
    deriv (fun s => kdvSoliton σ c x s) t +
      6 * kdvSoliton σ c x t * deriv (fun y => kdvSoliton σ c y t) x +
      iteratedDeriv 3 (fun y => kdvSoliton σ c y t) x = 0 := by
  have hd_v : Differentiable ℝ (solitonProfile σ c) :=
    fun r => (hasDerivAt_solitonProfile σ c r).differentiableAt
  have hd_dv : Differentiable ℝ (deriv (solitonProfile σ c)) :=
    fun r => (hasDerivAt_deriv_solitonProfile hσ c r).differentiableAt
  have hd_ddv : Differentiable ℝ (deriv (deriv (solitonProfile σ c))) := by
    have h2 : deriv (deriv (solitonProfile σ c)) =
        fun r => σ * solitonProfile σ c r - 3 * solitonProfile σ c r ^ 2 :=
      funext fun r => (hasDerivAt_deriv_solitonProfile hσ c r).deriv
    rw [h2]
    exact (hd_v.const_mul σ).sub ((hd_v.pow 2).const_mul 3)
  have ht_eq : (fun s => kdvSoliton σ c x s) = fun s => solitonProfile σ c (x - σ * s) :=
    funext fun s => kdvSoliton_eq_profile σ c x s
  have hx_eq : (fun y => kdvSoliton σ c y t) = fun y => solitonProfile σ c (y - σ * t) :=
    funext fun y => kdvSoliton_eq_profile σ c y t
  have ht_deriv : deriv (fun s => kdvSoliton σ c x s) t =
      -σ * deriv (solitonProfile σ c) (x - σ * t) := by
    rw [ht_eq]
    have hlin : HasDerivAt (fun s => x - σ * s) (-σ) t := by
      simpa using ((hasDerivAt_id t).const_mul σ).const_sub x
    have hc_t : HasDerivAt (fun s => solitonProfile σ c (x - σ * s))
        (deriv (solitonProfile σ c) (x - σ * t) * -σ) t :=
      ((hd_v (x - σ * t)).hasDerivAt.comp t hlin).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq rfl)
    rw [hc_t.deriv]
    ring
  have hx1_fun : deriv (fun y => solitonProfile σ c (y - σ * t)) =
      fun y => deriv (solitonProfile σ c) (y - σ * t) := by
    ext y
    exact ((hd_v (y - σ * t)).hasDerivAt.comp_sub_const y (σ * t)).deriv
  have hx2_fun : deriv (deriv (fun y => solitonProfile σ c (y - σ * t))) =
      fun y => deriv (deriv (solitonProfile σ c)) (y - σ * t) := by
    rw [hx1_fun]
    ext y
    exact ((hd_dv (y - σ * t)).hasDerivAt.comp_sub_const y (σ * t)).deriv
  have hx3_val : iteratedDeriv 3 (fun y => kdvSoliton σ c y t) x =
      deriv (deriv (deriv (solitonProfile σ c))) (x - σ * t) := by
    rw [hx_eq, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hx2_fun]
    exact ((hd_ddv (x - σ * t)).hasDerivAt.comp_sub_const x (σ * t)).deriv
  have hx1_val : deriv (fun y => kdvSoliton σ c y t) x =
      deriv (solitonProfile σ c) (x - σ * t) := by
    rw [hx_eq, hx1_fun]
  rw [ht_deriv, hx1_val, hx3_val, kdvSoliton_eq_profile,
    deriv_three_solitonProfile hσ c (x - σ * t)]
  ring

end PDEBase.Hyperbolic
