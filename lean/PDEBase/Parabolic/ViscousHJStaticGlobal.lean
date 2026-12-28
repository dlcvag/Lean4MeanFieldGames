/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJCauchyExistence
import PDEBase.Parabolic.ViscousHJBernsteinDiscounted

/-!
# The static viscous Hamilton–Jacobi equation: plan, and the global discounted evolution

Packet `S5-EXIST` (`TRAN-STATIC-VISCOUS-EXISTENCE`).  Source: H. V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Chapter 1, the static viscous equation and Corollary 1.28
(`chapter1-HJ.tex` lines 1414 to 1445), where "the unique bounded smooth solution" is quoted from
the literature.  Here it is constructed.

## Setting

`n ≥ 1`, `0 < ε`, `ε n < 1`, `H` with `IsBoundedHamiltonian 3` (`C³`, derivatives bounded on
`ℝⁿ × B(0, R)` for every `R`), `|H(x, 0)| ≤ h₀`, and a radius `R ≥ 0` with
`Φ(x, p) = ½ H² + D_xH · p ≥ 4 h₀²` for `|p| ≥ R` (this is what
`viscous_hj_bernstein_discounted` asks; it follows from `IsCoercivePhi H`).

## The statements, in order

1. **Global discounted evolution** (this file).  There is `U` on `ℝⁿ × [0, ∞)`, a global classical
   solution (`IsGlobalHJSolution ε 1 H 0 U`) of `U_t + U + H(x, DU) = ε ΔU`, `U(·, 0) = 0`, with
   `|U| ≤ h₀`, `|U_t| ≤ h₀` for `t > 0` and `‖DU‖ ≤ R` for `t ≥ 0`; for any `λ > 0` the same holds
   with `|U| ≤ h₀ / λ` (`viscous_hj_discounted_existence`, stated for general `λ > 0`).  The proof
   is the one of the `λ = 0` packet (`ViscousHJCauchy*`): the discounted Bernstein bound applies
   to every closed solution (`discounted_closed_bernstein`), hence the continuation
   (`viscous_hj_continuation_regular`) reaches every `T`, and the solutions on `[0, T]` are glued
   by uniqueness (`exists_global_of_family`).
2. **Decay** (`ViscousHJStaticDecay.lean`).  `U + c e^{-λ t}` is again a solution, so the
   comparison principle `viscous_hj_comparison_lam` against it gives
   `|U(x, t + h) - U(x, t)| ≤ c_h e^{-λ t}` with `c_h = min (h₀ h, h₀ / λ)` (the barrier bounds
   `|U| ≤ h₀ s` and `|U| ≤ h₀ / λ` at the time `h`); hence `|U_t| ≤ h₀ e^{-λ t}`, `U(·, t)` is
   Cauchy in the sup norm, and its limit `u` satisfies `‖U(·, t) - u‖ ≤ (h₀ / λ) e^{-λ t}`.
3. **The limit is a classical static solution** (`ViscousHJStaticInterp/Bounds/Limit.lean`).
   *Route chosen:* interpolation, not Arzelà–Ascoli.  Uniform bounds on `ℝⁿ × [t*, ∞)`:
   `‖D²U‖ ≤ K₂` (`hj_second_derivative_smoothing`, independent of `T`) and `‖D³U‖ ≤ K₃` (restart
   at `t - 1` and apply `hj_regularity_positive_time` on a window of length `1`, with the datum
   bound `K₂`, so the constant does not depend on `t`).  The Landau-type interpolation inequality
   `‖Dg‖ ≤ 2 a / τ + M τ` for `‖g‖ ≤ a`, `‖D²g‖ ≤ M`, applied to `g = U(·, s) - U(·, t)` and then
   to the components of `DU(·, s) - DU(·, t)`, shows that `U(·, t)` is Cauchy in `C²` (rates
   `e^{-λ t / 2}`, `e^{-λ t / 4}`).  Uniform limits of derivatives
   (`hasFDerivAt_of_tendstoUniformly`) give `u ∈ C²`, `D U → D u`, `D² U → D² u` uniformly.  The
   equation passes to the limit because `U_t → 0` uniformly (step 2).  Delicate points: (i) the
   third-derivative bound needs a restart with the *smoothed* `D²` bound as the datum bound,
   i.e. a lemma that re-labels the qualitative constant of `IsClosedHJSolution` after a time
   shift; (ii) the identification of `D³` with `fderiv (fderiv (dx1 · e))`; (iii) completeness of
   the operator spaces for the limits of `DU(·, t)`, `D²U(·, t)`.
4. **Final statement** (`ViscousHJStaticExistence.lean`).  Static solution `u ∈ C²(ℝⁿ)`, bounded,
   `‖u‖ ≤ h₀`, `‖Du‖ ≤ R`, `‖D²u‖ ≤ K₂`, `u + H(x, Du) = ε Δu`, unique among the bounded
   `C²` functions with bounded gradient (`static_viscous_unique`).  `h₀ = sup |H(x, 0)|` and `R`
   do not depend on `ε`.

## Differences from the book

`H ∈ C³` with bounded derivatives (the book: smooth), `ε n < 1` (see
`paper_registry/misprints/Tran2021.md`), the solution is constructed (the book quotes it), `C²`
instead of smooth (`C³` is not proved here).

## Main declarations of this file

* `initialDatum_zero`, `discounted_closed_bernstein`, `discounted_hM`
* `viscous_hj_discounted_existence`
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The zero function is an initial datum with all bounds `0`. -/
theorem initialDatum_zero : InitialDatum (fun _ : Eucl n => (0 : ℝ)) 0 0 0 where
  contDiff := contDiff_const
  bound0 := fun y => by simp
  bound1 := fun y => by simp
  bound2 := fun y => by simp

/-- **Discounted Bernstein bound for closed solutions** (bridge to
`viscous_hj_bernstein_discounted`; the class of closed solutions is a regular class with `Du`
continuous up to `t = 0`).  For `λ > 0`, `ε n ≤ 1`, `H ∈ C³` bounded, `|H(x, 0)| ≤ h₀` and
`Φ ≥ 4 h₀²` outside `B(0, R)`, every closed solution of `u_t + λ u + H(x, Du) = ε Δu` on
`ℝⁿ × [0, T]` with `u(·, 0) = 0` satisfies `|u| ≤ h₀ / λ`, `|u_t| ≤ h₀` on `(0, T)` and
`‖Du‖ ≤ R` on `[0, T]`.  Not in the book (`λ = 0` there). -/
theorem discounted_closed_bernstein (hn : 0 < n) (hε : 0 < ε) (hlam : 0 < lam)
    (hεn : ε * n ≤ 1) (hH : IsBoundedHamiltonian 3 H) {h0 : ℝ}
    (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) {R : ℝ} (hR : 0 ≤ R)
    (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → (2 * h0) ^ 2 ≤ hjPhi H x p)
    {T B0 B1 B2 : ℝ} (hT : 0 < T) {v : Eucl n × ℝ → ℝ}
    (hv : IsClosedHJSolution ε lam H T v B0 B1 B2) (hinit : ∀ x : Eucl n, v (x, 0) = 0) :
    (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |v (x, t)| ≤ h0 / lam) ∧
      (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => v (x, s)) t| ≤ h0) ∧
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖gradient (fun y => v (y, t)) x‖ ≤ R :=
  viscous_hj_bernstein_discounted hn hε hlam hεn hH hT hv.toRegular hv.dx1_cont hinit hh0 hR hcoer

/-- The a priori hypothesis of the continuation holds with `M = R` for the zero datum. -/
theorem discounted_hM (hn : 0 < n) (hε : 0 < ε) (hlam : 0 < lam)
    (hεn : ε * n ≤ 1) (hH : IsBoundedHamiltonian 3 H) {h0 : ℝ}
    (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) {R : ℝ} (hR : 0 ≤ R)
    (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → (2 * h0) ^ 2 ≤ hjPhi H x p) (T : ℝ) :
    ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε lam H T' v B0 B1 B2 → (∀ x, v (x, 0) = (fun _ : Eucl n => (0 : ℝ)) x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ R :=
  fun T' hT' v _ _ _ hv hinit x t ht => by
    rw [norm_dx1_eq_gradient]
    exact (discounted_closed_bernstein hn hε hlam hεn hH hh0 hR hcoer hT'.1 hv hinit).2.2 x t ht

/-- **Global existence for the discounted evolution.**  Let `0 < n`, `0 < ε`, `ε n ≤ 1`,
`λ > 0`, `H` with `IsBoundedHamiltonian 3`, `|H(x, 0)| ≤ h₀`, and `R ≥ 0` with
`½ H² + D_xH · p ≥ 4 h₀²` for `|p| ≥ R`.  There is a global classical solution `U` of
`U_t + λ U + H(x, DU) = ε ΔU` on `ℝⁿ × [0, ∞)` with `U(·, 0) = 0` (`IsGlobalHJSolution`), of class
`C³` in `x` for `t > 0`, in `IsViscousHJSolutionL` on every `[0, T]`, with `|U| ≤ h₀ / λ`,
`|U_t| ≤ h₀` for `t > 0` and `‖DU‖ ≤ R` for `t ≥ 0`.  The constants do not depend on `ε` or `T`.
Not in the book; it is the first step of the construction of the static solution. -/
theorem viscous_hj_discounted_existence (hn : 0 < n) (hε : 0 < ε) (hlam : 0 < lam)
    (hεn : ε * n ≤ 1) (hH : IsBoundedHamiltonian 3 H) {h0 : ℝ}
    (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) {R : ℝ} (hR : 0 ≤ R)
    (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → (2 * h0) ^ 2 ≤ hjPhi H x p) :
    ∃ U : Eucl n × ℝ → ℝ, IsGlobalHJSolution ε lam H (fun _ => 0) U ∧
      (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε lam H T U) ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ 3 (fun y => U (y, t))) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t)| ≤ h0 / lam) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 < t → |deriv (fun s => U (x, s)) t| ≤ h0) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → ‖gradient (fun y => U (y, t)) x‖ ≤ R) := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  have hfam : ∀ T : ℝ, 0 < T → ∃ w : Eucl n × ℝ → ℝ,
      (∃ A0' A1' A2' : ℝ, IsClosedHJSolution ε lam H T w A0' A1' A2') ∧
      (∀ x, w (x, 0) = (fun _ : Eucl n => (0 : ℝ)) x) ∧
      IsViscousHJSolutionL ε lam H T w ∧
      (∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε lam H T v →
        (∀ x, v (x, 0) = (fun _ : Eucl n => (0 : ℝ)) x) →
        ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = w p) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun y => w (y, t)) := by
    intro T hT
    have hM := discounted_hM hn hε hlam hεn hH hh0 hR hcoer T
    obtain ⟨C0, C1, C2, -, -, -, -, w, hcl, hinit, hL, huniq⟩ :=
      viscous_hj_continuation hn hε hlam.le hH.two_of_three (initialDatum_zero (n := n)) hT hM
    obtain ⟨C0', C1', C2', -, -, -, -, w', -, hinit', hL', -, hC3⟩ :=
      viscous_hj_continuation_regular hn hε hlam.le hH (initialDatum_zero (n := n)) hT hM
    have hequ : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, w' p = w p :=
      huniq w' hL' hinit'
    refine ⟨w, ⟨_, _, _, hcl⟩, hinit, hL, huniq, fun t ht => ?_⟩
    have hs : (fun y => w (y, t)) = fun y => w' (y, t) :=
      funext fun y => (hequ (y, t) ⟨trivial, ht.1.le, ht.2⟩).symm
    rw [hs]
    exact hC3 t ht
  obtain ⟨U, hglob, hL, hC3⟩ := exists_global_of_family hHc hfam
  refine ⟨U, hglob, hL, hC3, ?_, ?_, ?_⟩
  · intro x t ht
    rcases eq_or_lt_of_le ht with h | h
    · subst h
      rw [hglob.init x]
      simp only [abs_zero]
      exact div_nonneg h0nn hlam.le
    · have hT : 0 < t + 1 := by linarith
      obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
      exact (discounted_closed_bernstein hn hε hlam hεn hH hh0 hR hcoer hT hA hglob.init).1 x t
        ⟨h, by linarith⟩
  · intro x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
    exact (discounted_closed_bernstein hn hε hlam hεn hH hh0 hR hcoer hT hA hglob.init).2.1 x t
      ⟨ht, by linarith⟩
  · intro x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
    exact (discounted_closed_bernstein hn hε hlam hεn hH hh0 hR hcoer hT hA hglob.init).2.2 x t
      ⟨ht, by linarith⟩

end PDEBase.Parabolic

end
