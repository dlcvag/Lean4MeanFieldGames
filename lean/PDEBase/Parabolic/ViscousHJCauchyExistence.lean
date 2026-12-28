/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJCauchyGlobal

/-!
# Theorem 1.25 of Tran's book: global existence and the Bernstein bound (packet B4b, part 3)

Plan: see `ViscousHJCauchyBridge.lean`; the differences from the book are listed in
`ViscousHJCauchyGlobal.lean`.

## Main declarations

* `viscous_hj_cauchy_existence`: global existence with explicit constants `C₀`, `A1`, `R`.
* `tran_theorem_1_25`: Theorem 1.25 of H. V. Tran, *Hamilton–Jacobi Equations: Theory and
  Applications*, `chapter1-HJ.tex` lines 1283 to 1413 (statement 1297 to 1304), for the solutions
  constructed here.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Global existence on `ℝⁿ × [0, ∞)`, with explicit constants.**  Let `0 < n`, `0 < ε`,
`ε n < 1`, `H` with `IsBoundedHamiltonian 3`, `u₀` an initial datum (`InitialDatum u₀ A0 A1 A2`),
`C₀` a bound of `|H(x, Du₀)| + |Δu₀|`, and `R ≥ 0` with `½ H² + D_xH · p ≥ C₀²` for `|p| ≥ R`.
Then there is a global classical solution `u` of `u_t + H(x, Du) = ε Δu` with `u(·, 0) = u₀`
(`IsGlobalHJSolution`), of class `C³` in `x` for `t > 0`, and:

* it is the only function that is in `IsViscousHJSolutionL ε 0 H T` for every `T > 0` with
  `u(·, 0) = u₀` (so the solutions on different `[0, T]` agree);
* `|u_t| ≤ C₀` for `t > 0` and `|Du| ≤ max A1 R` for `t ≥ 0`, both independent of `ε` and `T`.

Source: Theorem 1.25, `chapter1-HJ.tex` lines 1283 to 1413.  See the module docstring of
`ViscousHJCauchyGlobal.lean` for the differences from the book. -/
theorem viscous_hj_cauchy_existence (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p) :
    ∃ u : Eucl n × ℝ → ℝ, IsGlobalHJSolution ε 0 H u₀ u ∧
      (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε 0 H T u) ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ 3 (fun y => u (y, t))) ∧
      (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε 0 H T v) →
        (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = u (x, t)) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 < t → |deriv (fun s => u (x, s)) t| ≤ C₀) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → ‖gradient (fun y => u (y, t)) x‖ ≤ max A1 R) := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  have hfam : ∀ T : ℝ, 0 < T → ∃ w : Eucl n × ℝ → ℝ,
      (∃ A0' A1' A2' : ℝ, IsClosedHJSolution ε 0 H T w A0' A1' A2') ∧ (∀ x, w (x, 0) = u₀ x) ∧
      IsViscousHJSolutionL ε 0 H T w ∧
      (∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε 0 H T v → (∀ x, v (x, 0) = u₀ x) →
        ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = w p) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun y => w (y, t)) := by
    intro T hT
    obtain ⟨C0, C1, C2, -, -, -, -, w, -, hcl, hinit, hL, huniq, hC3⟩ :=
      cauchy_local_existence hn hε hεn hH hu₀ hC₀ hR hcoer hT
    exact ⟨w, ⟨_, _, _, hcl⟩, hinit, hL, huniq, hC3⟩
  obtain ⟨u, hglob, hL, hC3⟩ := exists_global_of_family hHc hfam
  refine ⟨u, hglob, hL, hC3, ?_, ?_, ?_⟩
  · intro v hv hinit x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨C0, C1, C2, -, -, -, -, w, -, hcl, hinit', hL', huniq, -⟩ :=
      cauchy_local_existence hn hε hεn hH hu₀ hC₀ hR hcoer hT
    have hp : (x, t) ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) (t + 1) :=
      ⟨trivial, ht, by linarith⟩
    obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
    have e1 := huniq v (hv _ hT) hinit (x, t) hp
    have e2 := huniq u (hA.toSolutionL hHc hT) hglob.init (x, t) hp
    exact e1.trans e2.symm
  · intro x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
    exact closed_time_derivative_bound hn hε hεn hH hu₀ hC₀ hR hcoer hT hA hglob.init x t
      ⟨ht, by linarith⟩
  · intro x t ht
    have hT : 0 < t + 1 := by linarith
    obtain ⟨A0', A1', A2', hA⟩ := hglob.closed (t + 1) hT
    have := closed_gradient_bound hn hε hεn hH hu₀ hC₀ hR hcoer hT hA hglob.init x t
      ⟨ht, by linarith⟩
    rwa [norm_dx1_eq_gradient] at this

/-- The constants of the bound, in terms of the data: with `C0` a bound of `|H|` on
`ℝⁿ × B(0, A1)` and `A2` a bound of `D²u₀`, one has `|H(x, Du₀)| + |Δu₀| ≤ C0 + n A2`. -/
theorem datum_const_bound {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2)
    {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2) (x : Eucl n) :
    |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C0 + n * A2 := by
  have h1 : |H x (gradient u₀ x)| ≤ C0 := by
    refine (hb x _ ?_).1
    rw [← rieszSymm_gradient, norm_rieszSymm]
    exact hu₀.bound1 x
  have h2 : ∀ i : Fin n, |fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)| ≤ A2 := fun i => by
    have := (fderiv ℝ (fderiv ℝ u₀) x).le_opNorm₂ (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)
    rw [Real.norm_eq_abs] at this
    have hn1 : ‖(EuclideanSpace.single i (1 : ℝ) : Eucl n)‖ = 1 := by simp
    rw [hn1, mul_one, mul_one] at this
    exact this.trans (hu₀.bound2 x)
  have h3 : |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)| ≤ n * A2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    simp
  linarith

/-- **Theorem 1.25 of Tran's book (`chapter1-HJ.tex` lines 1283 to 1413; statement 1297 to 1304)
for the solutions constructed in this library.**  Let `n ≥ 1`, `H` with `IsBoundedHamiltonian 3`
(`C³`, derivatives bounded on `ℝⁿ × B(0, R)`), `IsCoercivePhi H`
(`½ H² + D_xH · p → ∞` as `|p| → ∞`, uniformly in `x`), `u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀`
bounded.  There is a constant `C ≥ 0`, depending on `n`, `H` and `u₀` only, such that for every
`ε` with `0 < ε` and `ε n < 1` there is a global classical solution `u` of
`u_t + H(x, Du) = ε Δu` on `ℝⁿ × [0, ∞)` with `u(·, 0) = u₀`, `u ∈ C²` in `x` and `C³` for `t > 0`,
unique among the solutions that are, on every `ℝⁿ × [0, T]`, bounded with bounded gradient
(`IsViscousHJSolutionL`), and `|u_t| + |Du| ≤ C` for `t > 0`.  The solutions on `[0, T]` for
different `T` agree (uniqueness), which gives the solution on `[0, ∞)`.

Differences from the book: (1) `H ∈ C³` instead of `C²`; (2) `ε n < 1` instead of `ε ∈ (0, 1)`;
(3) the existence of the solution is proved here, the book quotes it from the literature;
(4) the bound on `u_t` is for `t > 0`.  The constant is `C = C₀ + max A1 R`, where
`C₀ = C0 + n A2`. -/
theorem tran_theorem_1_25 (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) (hΦ : IsCoercivePhi H)
    {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε * n < 1 →
      ∃ u : Eucl n × ℝ → ℝ, IsGlobalHJSolution ε 0 H u₀ u ∧
        (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε 0 H T u) ∧
        (∀ t : ℝ, 0 < t → ContDiff ℝ 3 (fun y => u (y, t))) ∧
        (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε 0 H T v) →
          (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = u (x, t)) ∧
        ∀ x : Eucl n, ∀ t : ℝ, 0 < t →
          |deriv (fun s => u (x, s)) t| + ‖gradient (fun y => u (y, t)) x‖ ≤ C := by
  obtain ⟨A0n, A1n, A2n⟩ := hu₀.nonneg
  obtain ⟨C0, C1, C2, h0, -, -, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) A1n
  set C₀ : ℝ := C0 + n * A2 with hC₀def
  have hC₀nn : 0 ≤ C₀ := add_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) A2n)
  obtain ⟨R, hR, hcoer⟩ := hΦ (C₀ ^ 2)
  refine ⟨C₀ + max A1 R, add_nonneg hC₀nn (le_max_of_le_right hR), fun ε hε hεn => ?_⟩
  obtain ⟨u, hglob, hL, hC3, huniq, hut, hdu⟩ :=
    viscous_hj_cauchy_existence hn hε hεn hH hu₀ (datum_const_bound hu₀ hb) hR hcoer
  exact ⟨u, hglob, hL, hC3, huniq, fun x t ht => add_le_add (hut x t ht) (hdu x t ht.le)⟩

end PDEBase.Parabolic

end
