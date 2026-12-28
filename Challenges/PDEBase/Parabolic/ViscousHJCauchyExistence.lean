/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Challenge: Theorem 1.25 (Bernstein's bound) for the solutions the library constructs

Targets from `PDEBase.Parabolic.ViscousHJCauchyExistence`, for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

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
  sorry

end PDEBase.Parabolic

end
