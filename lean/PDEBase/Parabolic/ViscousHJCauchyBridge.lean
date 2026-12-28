/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJGlobalContinue
import PDEBase.Parabolic.ViscousHJBernstein

/-!
# Global existence for the viscous Hamilton–Jacobi equation: the bridge (packet B4b, part 1)

Plan of the packet `TRAN-VISCOUS-HJ-CAUCHY-EXISTENCE` (files `ViscousHJCauchy*.lean`, and
`HamiltonJacobi/VanishingViscosityCauchy.lean`).  Setting: `u_t + H(x, Du) = ε Δu` on
`ℝⁿ × [0, T]`, `n ≥ 1`, `0 < ε`, `ε n < 1`, `H` with `IsBoundedHamiltonian 3`, `IsCoercivePhi H`,
`u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀` bounded (`InitialDatum u₀ A0 A1 A2`).

## What is proved, and the route

1. (this file, `ViscousHJCauchyBridge.lean`) **The bridge.**  A closed solution
   (`IsClosedHJSolution ε 0 H T u …`) is a regular solution (`IsClosedHJSolution.toRegular`, already
   in `ViscousHJGlobalContinue.lean`), `Du` is continuous up to `t = 0` by definition of the
   closed class, and so `viscous_hj_bernstein_apriori` applies to every closed solution with
   datum `u₀`: `closed_gradient_bound`.  Hence the a priori hypothesis `hM` of
   `viscous_hj_continuation`
   holds with `M = max A1 R` (`cauchy_hM`), and `cauchy_local_existence` is the continuation on
   `[0, T]` for every `T > 0`.  Nothing is missing: no uniqueness argument is needed here.
2. (`ViscousHJCauchyGlobal.lean`) Congruence of the closed class on `ℝⁿ × [0, T]`, gluing of the
   solutions for `T = 1, 2, …` into a solution on `ℝⁿ × [0, ∞)` by the uniqueness of
   `viscous_hj_continuation_regular`, the bound `|u_t| + |Du| ≤ C₀ + max A1 R`, uniqueness, and
   Theorem 1.25 of Tran's book in the book's form (existence for all `ε < 1/n`, constant
   independent of `ε` and `T`).
3. (`HamiltonJacobi/VanishingViscosityCauchy.lean`) Theorem 1.13 with nothing assumed, for
   `H = H(p)`: the conversions `(x, t) ↔ (t, x)` and `H(p)` ↔ `H(covector)` through `rieszSymm`,
   and `exists_vanishing_viscosity_limit`.

## Main declarations

* `IsBoundedHamiltonian.two_of_three`, `norm_dx1_eq_gradient`
* `closed_gradient_bound`, `closed_time_derivative_bound`, `cauchy_hM`
* `cauchy_local_existence`
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The hypothesis `IsBoundedHamiltonian 3` implies `IsBoundedHamiltonian 2`. -/
theorem IsBoundedHamiltonian.two_of_three (h : IsBoundedHamiltonian 3 H) :
    IsBoundedHamiltonian 2 H :=
  ⟨h.contDiff.of_le (by norm_num), fun R => by
    obtain ⟨C, hC⟩ := h.bounded R
    exact ⟨C, fun x p hp j hj => hC x p hp j (by omega)⟩⟩

/-- The norm of the covector `dx1 u x t` is the norm of the gradient of `u(·, t)` at `x`. -/
theorem norm_dx1_eq_gradient (u : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    ‖dx1 u x t‖ = ‖gradient (fun y => u (y, t)) x‖ := by
  rw [← rieszSymm_gradient, norm_rieszSymm]
  rfl

/-- **The bridge, gradient bound (Tran, Theorem 1.25, a priori form, for closed solutions).**
Let `0 < ε`, `ε n < 1`, `H ∈ C³` with bounded derivatives, `u₀` an initial datum, `C₀` a bound of
`|H(x, Du₀)| + |Δu₀|` and `R ≥ 0` with `Φ(x, p) ≥ C₀²` for `|p| ≥ R`.  Every closed solution of
`u_t + H(x, Du) = ε Δu` on `ℝⁿ × [0, T]` with `u(·, 0) = u₀` has `|Du| ≤ max A1 R` on
`ℝⁿ × [0, T]` (`A1` a bound of `|Du₀|`) and `|u_t| ≤ C₀` on `ℝⁿ × (0, T)`.  Source:
`chapter1-HJ.tex` lines 1297 to 1401; the book states `ε ∈ (0, 1)` and `H ∈ C²`, the Lean
statement `ε n < 1` and `H ∈ C³`. -/
theorem closed_bernstein (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p)
    {T B0 B1 B2 : ℝ} (hT : 0 < T) {v : Eucl n × ℝ → ℝ}
    (hv : IsClosedHJSolution ε 0 H T v B0 B1 B2) (hinit : ∀ x : Eucl n, v (x, 0) = u₀ x) :
    (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => v (x, s)) t| ≤ C₀) ∧
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖gradient (fun y => v (y, t)) x‖ ≤ max A1 R := by
  refine viscous_hj_bernstein_apriori hn hε hεn hH hT hv.toRegular hv.dx1_cont hu₀.contDiff
    ⟨A0, fun x => by simpa using hu₀.bound0 x⟩ (G := A1) (fun x => ?_) hinit hC₀ hR hcoer
  rw [← rieszSymm_gradient, norm_rieszSymm]
  exact hu₀.bound1 x

/-- Gradient bound of `closed_bernstein`, in the form `‖dx1 v x t‖ ≤ max A1 R`. -/
theorem closed_gradient_bound (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p)
    {T B0 B1 B2 : ℝ} (hT : 0 < T) {v : Eucl n × ℝ → ℝ}
    (hv : IsClosedHJSolution ε 0 H T v B0 B1 B2) (hinit : ∀ x : Eucl n, v (x, 0) = u₀ x) :
    ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx1 v x t‖ ≤ max A1 R := fun x t ht => by
  rw [norm_dx1_eq_gradient]
  exact (closed_bernstein hn hε hεn hH hu₀ hC₀ hR hcoer hT hv hinit).2 x t ht

/-- The time-derivative bound of `closed_bernstein`. -/
theorem closed_time_derivative_bound (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p)
    {T B0 B1 B2 : ℝ} (hT : 0 < T) {v : Eucl n × ℝ → ℝ}
    (hv : IsClosedHJSolution ε 0 H T v B0 B1 B2) (hinit : ∀ x : Eucl n, v (x, 0) = u₀ x) :
    ∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => v (x, s)) t| ≤ C₀ :=
  (closed_bernstein hn hε hεn hH hu₀ hC₀ hR hcoer hT hv hinit).1

/-- **The a priori hypothesis of the continuation holds** with `M = max A1 R`: every closed
solution on `ℝⁿ × [0, T']`, `T' ≤ T`, with datum `u₀` has `‖Dv‖ ≤ max A1 R`. -/
theorem cauchy_hM (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p) (T : ℝ) :
    ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε 0 H T' v B0 B1 B2 → (∀ x, v (x, 0) = u₀ x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ max A1 R :=
  fun T' hT' v _ _ _ hv hinit =>
    closed_gradient_bound hn hε hεn hH hu₀ hC₀ hR hcoer hT'.1 hv hinit

/-- **Local-in-the-large existence on `ℝⁿ × [0, T]` for every `T > 0`.**  Under the hypotheses of
`closed_gradient_bound`, there is a regular, closed solution on `ℝⁿ × [0, T]` with datum `u₀` and
`|Du| ≤ max A1 R`, unique among the solutions of stage 2 (`IsViscousHJSolutionL`), and `C³` in `x`
for `t > 0`.  This is `viscous_hj_continuation_regular` with `M = max A1 R` and `cauchy_hM`. -/
theorem cauchy_local_existence (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p)
    {T : ℝ} (hT : 0 < T) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (max A1 R + 1) C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ,
        IsRegularHJSolution ε 0 H T u (A0 + C0 * T) (max A1 R)
          (secondConst n ε 0 (max A1 R) C1 A2 T) ∧
        IsClosedHJSolution ε 0 H T u (A0 + C0 * T) (max A1 R)
          (secondConst n ε 0 (max A1 R) C1 A2 T) ∧
        (∀ x, u (x, 0) = u₀ x) ∧ IsViscousHJSolutionL ε 0 H T u ∧
        (∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε 0 H T v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = u p) ∧
        ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun y => u (y, t)) := by
  have hM := cauchy_hM hn hε hεn hH hu₀ hC₀ hR hcoer T
  obtain ⟨C0, C1, C2, h0, h1, h2, hb, u, hcl, hinit, hL, huniq⟩ :=
    viscous_hj_continuation hn hε le_rfl hH.two_of_three hu₀ hT hM
  obtain ⟨C0', C1', C2', -, -, -, -, u', -, hinit', hL', -, hC3⟩ :=
    viscous_hj_continuation_regular hn hε le_rfl hH hu₀ hT hM
  have hequ : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u' p = u p :=
    huniq u' hL' hinit'
  refine ⟨C0, C1, C2, h0, h1, h2, hb, u, hcl.toRegular, hcl, hinit, hL, huniq, fun t ht => ?_⟩
  have hs : (fun y => u (y, t)) = fun y => u' (y, t) :=
    funext fun y => (hequ (y, t) ⟨trivial, ht.1.le, ht.2⟩).symm
  rw [hs]
  exact hC3 t ht

end PDEBase.Parabolic

end
