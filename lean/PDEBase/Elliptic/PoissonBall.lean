/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Interface.Potential
import PDEBase.Elliptic.HarmonicMaximum

/-!
# The Poisson Integral on Balls of Arbitrary Radius and Center

This module formalizes Chapter 2, Section 2.5 (p. 20) of D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer,
2001):

1. **Poisson kernel and integral on `B_R(y₀)` (`(2.26)`–`(2.29)`, p. 20):**
   `poissonKernelBall` and `poissonIntegralBall`, together with the rescaling identity
   `poissonIntegralBall_eq_ballPoissonIntegral` reducing them to the unit-ball interface
   `PDEBase.Elliptic.ballPoissonIntegral`.
2. **Theorem 2.6 (p. 20):** for continuous boundary data `φ` on `∂B_R(y₀)`, the piecewise Poisson
   integral belongs to `C²(B_R(y₀)) ∩ C⁰(B̄_R(y₀))`, is harmonic on `B_R(y₀)`, and agrees with `φ`
   on `∂B_R(y₀)`.
3. **Formula `(2.26)` (p. 20):** every harmonic function `u ∈ C²(B_R(y₀)) ∩ C⁰(B̄_R(y₀))` equals
   its Poisson integral on `B_R(y₀)` (proved from Theorem 2.6 and Dirichlet uniqueness
   `PDEBase.Elliptic.harmonic_dirichlet_uniqueness`).
4. **Classical Dirichlet problem corollary (p. 20):** existence and uniqueness of a solution in
   `C²(B_R(y₀)) ∩ C⁰(B̄_R(y₀))` for every continuous boundary datum on `∂B_R(y₀)`.

## Main declarations

* `PDEBase.Elliptic.poissonKernelBall`: Poisson kernel `(2.29)` for `B_R(y₀)`.
* `PDEBase.Elliptic.poissonIntegralBall`: Poisson integral `(2.26)`–`(2.27)` for `B_R(y₀)`.
* `PDEBase.Elliptic.poissonIntegralBall_eq_ballPoissonIntegral`: reduction to the unit ball.
* `PDEBase.Elliptic.gt_poissonIntegralBall_dirichlet`: Theorem 2.6 (p. 20).
* `PDEBase.Elliptic.gt_harmonic_eq_poissonIntegralBall`: Formula `(2.26)` (p. 20).
* `PDEBase.Elliptic.gt_dirichlet_ball_exists_unique`: Dirichlet problem existence and uniqueness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BigOperators

namespace PDEBase.Elliptic

noncomputable section

/-- **Poisson kernel for a ball of arbitrary center and radius** (Gilbarg and Trudinger 2001,
Chapter 2, Section 2.5, eq. `(2.29)`, p. 20): for center `y₀ ∈ ℝⁿ` and radius `R > 0`,
`K(x, y) = (R² - ‖x - y₀‖²) / (n ω_n R ‖x - y‖ⁿ)`, where `ω_n = volume.real (ball 0 1)`. -/
def poissonKernelBall (n : ℕ) (y₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (R ^ 2 - ‖x - y₀‖ ^ 2) /
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * R * ‖x - y‖ ^ n)

/-- **Poisson integral for a ball of arbitrary center and radius** (Gilbarg and Trudinger 2001,
Chapter 2, Section 2.5, eqs. `(2.26)`–`(2.27)`, p. 20): integrates boundary data `φ` on `∂B_R(y₀)`
against `poissonKernelBall n y₀ R x` with respect to the surface measure of `∂B_R(y₀)`,
parametrized via `θ ↦ y₀ + R • θ` with surface area element `R ^ (n - 1) d(volume.toSphere)(θ)`. -/
def poissonIntegralBall {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  R ^ (n - 1) *
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      poissonKernelBall n y₀ R x (y₀ + R • (θ : EuclideanSpace ℝ (Fin n))) *
        φ (y₀ + R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere

/-! ### Private helper lemmas -/

/-- Harmonicity is preserved under translation and dilation `x ↦ c • (x - y₀)`. -/
private theorem harmonicAt_comp_scale_sub {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ x₀ : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hf : HarmonicAt f (c • (x₀ - y₀))) :
    HarmonicAt (fun x => f (c • (x - y₀))) x₀ := by
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c • (x - y₀)
  have hT_smooth : ContDiff ℝ 2 T := by fun_prop
  have hT_deriv : ∀ z, HasFDerivAt T (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
    fun z => by
      have h1 : HasFDerivAt (fun x => x - y₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
        (hasFDerivAt_id z).sub_const y₀
      exact h1.const_smul c
  have hcont : ContDiffAt ℝ 2 (fun x => f (T x)) x₀ :=
    hf.1.comp x₀ hT_smooth.contDiffAt
  have hT_cont : ContinuousAt T x₀ := hT_smooth.continuous.continuousAt
  have h_ev_c2 : ∀ᶠ z in 𝓝 x₀, ContDiffAt ℝ 2 f (T z) :=
    hT_cont.eventually (hf.1.eventually (by norm_num))
  have h_ev_lap : ∀ᶠ z in 𝓝 x₀, Δ f (T z) = 0 := hT_cont.eventually hf.2
  have h_ev_zero : (fun z => Δ (fun x => f (T x)) z) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [h_ev_c2.eventually_nhds, h_ev_lap] with z hz_c2 hz_lap
    have hfd1 : (fun w => fderiv ℝ (fun x => f (T x)) w) =ᶠ[𝓝 z]
        fun w => c • fderiv ℝ f (T w) := by
      filter_upwards [hz_c2] with w hw
      have hfw : DifferentiableAt ℝ f (T w) := hw.differentiableAt (by norm_num)
      have hcomp := hfw.hasFDerivAt.comp w (hT_deriv w)
      change fderiv ℝ (f ∘ T) w = c • fderiv ℝ f (T w)
      rw [hcomp.fderiv]
      ext v
      simp
    have hf_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) (T z) :=
      (hz_c2.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd2_has : HasFDerivAt (fun w => c • fderiv ℝ f (T w))
        (c • ((fderiv ℝ (fderiv ℝ f) (T z)).comp
          (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) z :=
      (hf_fderiv_diff.hasFDerivAt.comp z (hT_deriv z)).const_smul c
    have hfd2 : fderiv ℝ (fderiv ℝ (fun x => f (T x))) z =
        c • ((fderiv ℝ (fderiv ℝ f) (T z)).comp
          (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
      rw [hfd1.fderiv_eq, hfd2_has.fderiv]
    change Δ (fun x => f (T x)) z = 0
    rw [laplacian_eq_sum_fderiv_euclidean, hfd2]
    have hsum :
        ∑ i : Fin n,
          (c • ((fderiv ℝ (fderiv ℝ f) (T z)).comp
            (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          c ^ 2 * Δ f (T z) := by
      rw [laplacian_eq_sum_fderiv_euclidean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq, mul_assoc]
    rw [hsum, hz_lap, mul_zero]
  exact ⟨hcont, h_ev_zero⟩

/-! ### Main results -/

/-- **Rescaling identity for the Poisson integral on a ball**
(`GT-Poisson-Integral-Ball-Rescaling`, Gilbarg and Trudinger 2001, Chapter 2, Section 2.5, p. 20):
for `0 < n` and `0 < R`, the Poisson integral `poissonIntegralBall y₀ R φ x` equals the unit-ball
Poisson integral `ballPoissonIntegral` of the rescaled datum `θ ↦ φ (y₀ + R • θ)` evaluated at
`R⁻¹ • (x - y₀)`. -/
theorem poissonIntegralBall_eq_ballPoissonIntegral {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonIntegralBall y₀ R φ x =
      ballPoissonIntegral (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        φ (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))) (R⁻¹ • (x - y₀)) := by
  unfold poissonIntegralBall ballPoissonIntegral
  rw [← integral_const_mul]
  congr 1 with θ
  rw [← mul_assoc]
  congr 1
  change R ^ (n - 1) *
      ((R ^ 2 - ‖x - y₀‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * R *
          ‖x - (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ n)) =
    (1 - ‖R⁻¹ • (x - y₀)‖ ^ 2) /
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ‖R⁻¹ • (x - y₀) - (θ : EuclideanSpace ℝ (Fin n))‖ ^ n)
  have hR_ne : R ≠ 0 := hR.ne'
  have hnorm1 : ‖R⁻¹ • (x - y₀)‖ = R⁻¹ * ‖x - y₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hdiff : R⁻¹ • (x - y₀) - (θ : EuclideanSpace ℝ (Fin n)) =
      R⁻¹ • (x - (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hR_ne, one_smul]
    abel
  have hnorm2 : ‖R⁻¹ • (x - y₀) - (θ : EuclideanSpace ℝ (Fin n))‖ =
      R⁻¹ * ‖x - (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hpow_split : R ^ (n - 1) * R ^ 2 = R * R ^ n := by
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hnorm1, hnorm2, mul_pow, mul_pow]
  set ω : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set d : ℝ := ‖x - (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))‖
  have hR_pow_ne : R ^ n ≠ 0 := pow_ne_zero n hR_ne
  have hnum : R ^ (n - 1) * (R ^ 2 - ‖x - y₀‖ ^ 2) =
      R * R ^ n * (1 - (R⁻¹) ^ 2 * ‖x - y₀‖ ^ 2) := by
    have h1 : (R ^ 2) * ((R⁻¹) ^ 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hR_ne, one_pow]
    calc R ^ (n - 1) * (R ^ 2 - ‖x - y₀‖ ^ 2)
        = (R ^ (n - 1) * R ^ 2) * (1 - (R⁻¹) ^ 2 * ‖x - y₀‖ ^ 2) := by
          have : R ^ 2 * (1 - (R⁻¹) ^ 2 * ‖x - y₀‖ ^ 2) = R ^ 2 - ‖x - y₀‖ ^ 2 := by
            calc R ^ 2 * (1 - (R⁻¹) ^ 2 * ‖x - y₀‖ ^ 2)
                = R ^ 2 - (R ^ 2 * (R⁻¹) ^ 2) * ‖x - y₀‖ ^ 2 := by ring
              _ = R ^ 2 - ‖x - y₀‖ ^ 2 := by rw [h1, one_mul]
          rw [mul_assoc, this]
      _ = R * R ^ n * (1 - (R⁻¹) ^ 2 * ‖x - y₀‖ ^ 2) := by rw [hpow_split]
  rw [mul_div_assoc', hnum]
  by_cases hden : ω * d ^ n = 0
  · have h1 : ω * R * d ^ n = 0 := by
      calc ω * R * d ^ n = R * (ω * d ^ n) := by ring
        _ = 0 := by rw [hden, mul_zero]
    have h2 : ω * ((R⁻¹) ^ n * d ^ n) = 0 := by
      calc ω * ((R⁻¹) ^ n * d ^ n) = (R⁻¹) ^ n * (ω * d ^ n) := by ring
        _ = 0 := by rw [hden, mul_zero]
    rw [h1, h2, div_zero, div_zero]
  · have hω : ω ≠ 0 := left_ne_zero_of_mul hden
    have hd : d ^ n ≠ 0 := right_ne_zero_of_mul hden
    have hRinv : (R⁻¹) ^ n = (R ^ n)⁻¹ := inv_pow R n
    rw [hRinv]
    field_simp [hR_ne, hR_pow_ne, hω, hd]

/-- **Theorem 2.6: Poisson integral solves the Dirichlet problem on any ball**
(`GT-Poisson-Integral-Dirichlet-Ball`, Gilbarg and Trudinger 2001, Chapter 2, Section 2.5, p. 20):
for `0 < n`, `0 < R`, `y₀ ∈ ℝⁿ`, and `φ` continuous on `sphere y₀ R`, the piecewise function
`u(x) = poissonIntegralBall y₀ R φ x` for `x ∈ ball y₀ R` and `u(x) = φ x` otherwise is harmonic
and `C²` on `ball y₀ R`, continuous on `closedBall y₀ R`, and equal to `φ` on `sphere y₀ R`. -/
theorem gt_poissonIntegralBall_dirichlet {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (sphere y₀ R))
    [DecidablePred (· ∈ ball y₀ R)] :
    let u : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => if x ∈ ball y₀ R then poissonIntegralBall y₀ R φ x else φ x
    HarmonicOnNhd u (ball y₀ R) ∧
      ContDiffOn ℝ 2 u (ball y₀ R) ∧
      ContinuousOn u (closedBall y₀ R) ∧
      ∀ x ∈ sphere y₀ R, u x = φ x := by
  intro u
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun θ => φ (y₀ + R • (θ : EuclideanSpace ℝ (Fin n)))
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        y₀ + R • (θ : EuclideanSpace ℝ (Fin n))) := by fun_prop
    refine hφ.comp_continuous hmap fun θ => ?_
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  have hg_int : Integrable g volume.toSphere := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g)
  have hP_harm : HarmonicOnNhd (poissonIntegralBall y₀ R φ) (ball y₀ R) := by
    intro x hx
    have hfun : poissonIntegralBall y₀ R φ = fun z => ballPoissonIntegral g (R⁻¹ • (z - y₀)) := by
      funext z
      exact poissonIntegralBall_eq_ballPoissonIntegral hn y₀ hR φ z
    rw [hfun]
    refine harmonicAt_comp_scale_sub ?_
    have hmem : R⁻¹ • (x - y₀) ∈ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]
      have hx_lt : ‖x - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      have hlt1 : R⁻¹ * ‖x - y₀‖ < 1 := by
        rw [inv_mul_lt_iff₀ hR, mul_one]
        exact hx_lt
      exact hlt1.ne
    exact harmonicOnNhd_ballPoissonIntegral hg_int _ hmem
  have hu_harm : HarmonicOnNhd u (ball y₀ R) := by
    intro x hx
    have heq : u =ᶠ[𝓝 x] poissonIntegralBall y₀ R φ := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      simp only [u, hz, ↓reduceIte]
    have hlap_eq : Δ u =ᶠ[𝓝 x] Δ (poissonIntegralBall y₀ R φ) := by
      filter_upwards [heq.eventuallyEq_nhds] with w hw
      rw [laplacian_eq_sum_fderiv_euclidean, laplacian_eq_sum_fderiv_euclidean]
      have hfd1 : fderiv ℝ u =ᶠ[𝓝 w] fderiv ℝ (poissonIntegralBall y₀ R φ) := hw.fderiv
      rw [hfd1.fderiv_eq]
    exact ⟨(hP_harm x hx).1.congr_of_eventuallyEq heq, hlap_eq.trans (hP_harm x hx).2⟩
  have hu_c2 : ContDiffOn ℝ 2 u (ball y₀ R) := hu_harm.contDiffOn
  have hu_bdry : ∀ x ∈ sphere y₀ R, u x = φ x := by
    intro x hx
    have hnot : x ∉ ball y₀ R := by
      rw [mem_ball, mem_sphere.mp hx]
      exact lt_irrefl R
    simp only [u, hnot, ↓reduceIte]
  have hu_cont : ContinuousOn u (closedBall y₀ R) := by
    intro x hx
    by_cases hball : x ∈ ball y₀ R
    · have hcont_at : ContinuousAt u x :=
        ((hu_harm.continuousOn).continuousAt (isOpen_ball.mem_nhds hball))
      exact hcont_at.continuousWithinAt
    · have hsphere : x ∈ sphere y₀ R := by
        rw [mem_closedBall] at hx
        rw [mem_ball, not_lt] at hball
        exact le_antisymm hx hball
      have hux : u x = φ x := hu_bdry x hsphere
      have hcl_eq : closedBall y₀ R = ball y₀ R ∪ sphere y₀ R := (ball_union_sphere).symm
      rw [ContinuousWithinAt, hcl_eq, nhdsWithin_union, tendsto_sup]
      constructor
      · let θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨R⁻¹ • (x - y₀), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm, mem_sphere.mp hsphere,
              inv_mul_cancel₀ hR.ne']⟩
        have hT_tend : Tendsto (fun z => R⁻¹ • (z - y₀)) (𝓝[ball y₀ R] x)
            (𝓝[ball (0 : EuclideanSpace ℝ (Fin n)) 1] (θ : EuclideanSpace ℝ (Fin n))) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcontT : ContinuousAt (fun z => R⁻¹ • (z - y₀)) x := by fun_prop
            exact hcontT.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
            have hz_lt : ‖z - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
            rw [inv_mul_lt_iff₀ hR, mul_one]
            exact hz_lt
        have hgθ : g θ = φ x := by
          dsimp [g, θ]
          rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
        have hlim : Tendsto (fun z => ballPoissonIntegral g (R⁻¹ • (z - y₀)))
            (𝓝[ball y₀ R] x) (𝓝 (φ x)) := by
          rw [← hgθ]
          exact (tendsto_ballPoissonIntegral hg_cont θ).comp hT_tend
        rw [hux]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [← poissonIntegralBall_eq_ballPoissonIntegral hn y₀ hR φ z]
        simp only [u, hz, ↓reduceIte]
      · rw [hux]
        refine (hφ x hsphere).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hu_bdry z hz).symm
  exact ⟨hu_harm, hu_c2, hu_cont, hu_bdry⟩

/-- **Formula `(2.26)`: Poisson integral representation of harmonic functions on a ball**
(`GT-Poisson-Integral-Formula-Ball`, Gilbarg and Trudinger 2001, Chapter 2, Section 2.5, p. 20):
for `0 < n`, `0 < R`, and `y₀ ∈ ℝⁿ`, every function `u` that is harmonic on `ball y₀ R` and
continuous on `closedBall y₀ R` equals its Poisson integral `poissonIntegralBall y₀ R u x` for all
`x ∈ ball y₀ R`. (Proved here from Theorem 2.6 and Dirichlet uniqueness
`PDEBase.Elliptic.harmonic_dirichlet_uniqueness`.) -/
theorem gt_harmonic_eq_poissonIntegralBall {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HarmonicOnNhd u (ball y₀ R)) (huc : ContinuousOn u (closedBall y₀ R)) :
    ∀ x ∈ ball y₀ R, u x = poissonIntegralBall y₀ R u x := by
  classical
  have hφ : ContinuousOn u (sphere y₀ R) := huc.mono sphere_subset_closedBall
  obtain ⟨hv_harm, -, hv_cont, hv_bdry⟩ := gt_poissonIntegralBall_dirichlet hn y₀ hR hφ
  let v : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => if x ∈ ball y₀ R then poissonIntegralBall y₀ R u x else u x
  have hcl : closure (ball y₀ R) = closedBall y₀ R := closure_ball y₀ hR.ne'
  have hfr : frontier (ball y₀ R) = sphere y₀ R := frontier_ball y₀ hR.ne'
  have heq : ∀ x ∈ closure (ball y₀ R), u x = v x :=
    harmonic_dirichlet_uniqueness hn isOpen_ball isBounded_ball ⟨y₀, mem_ball_self hR⟩
      hu hv_harm (hcl.symm ▸ huc) (hcl.symm ▸ hv_cont) (fun x hx => (hv_bdry x (hfr ▸ hx)).symm)
  intro x hx
  have hx_eq := heq x (subset_closure hx)
  simpa only [v, hx, ↓reduceIte] using hx_eq

/-- **Classical Dirichlet problem on any ball: existence and uniqueness**
(`GT-Dirichlet-Ball-Existence-Uniqueness`, Gilbarg and Trudinger 2001, Chapter 2, Section 2.5,
p. 20): for `0 < n`, `0 < R`, `y₀ ∈ ℝⁿ`, and any continuous boundary datum `φ` on `sphere y₀ R`,
there exists a harmonic function `u` on `ball y₀ R` continuous on `closedBall y₀ R` agreeing with
`φ` on `sphere y₀ R`, and any two such solutions agree throughout `closedBall y₀ R`. -/
theorem gt_dirichlet_ball_exists_unique {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (sphere y₀ R)) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd u (ball y₀ R) ∧ ContinuousOn u (closedBall y₀ R) ∧
        ∀ x ∈ sphere y₀ R, u x = φ x) ∧
    (∀ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd u₁ (ball y₀ R) → ContinuousOn u₁ (closedBall y₀ R) →
      (∀ x ∈ sphere y₀ R, u₁ x = φ x) →
      HarmonicOnNhd u₂ (ball y₀ R) → ContinuousOn u₂ (closedBall y₀ R) →
      (∀ x ∈ sphere y₀ R, u₂ x = φ x) →
      ∀ x ∈ closedBall y₀ R, u₁ x = u₂ x) := by
  classical
  constructor
  · obtain ⟨hu_harm, -, hu_cont, hu_bdry⟩ := gt_poissonIntegralBall_dirichlet hn y₀ hR hφ
    exact ⟨fun x => if x ∈ ball y₀ R then poissonIntegralBall y₀ R φ x else φ x,
      hu_harm, hu_cont, hu_bdry⟩
  · intro u₁ u₂ hu₁ hu₁c hbd₁ hu₂ hu₂c hbd₂ x hx
    have hcl : closure (ball y₀ R) = closedBall y₀ R := closure_ball y₀ hR.ne'
    have hfr : frontier (ball y₀ R) = sphere y₀ R := frontier_ball y₀ hR.ne'
    exact harmonic_dirichlet_uniqueness hn isOpen_ball isBounded_ball ⟨y₀, mem_ball_self hR⟩
      hu₁ hu₂ (hcl.symm ▸ hu₁c) (hcl.symm ▸ hu₂c)
      (fun z hz => (hbd₁ z (hfr ▸ hz)).trans (hbd₂ z (hfr ▸ hz)).symm) x (hcl ▸ hx)

end

end PDEBase.Elliptic
