/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Challenge: Theorem 1.13 with nothing assumed on the viscous solutions

Targets from `PDEBase.HamiltonJacobi.VanishingViscosityCauchy`, for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped RealInnerProductSpace
open PDEBase.Parabolic

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {Hs : Eucl n → ℝ}

/-- **Theorem 1.13 of Tran's book with nothing assumed on the viscous solutions, for any
admissible sequence of viscosities.**  Source: `chapter1-HJ.tex` lines 659 to 700, with the
solutions and the bound of the book's hypotheses supplied by Theorem 1.25
(`tran_theorem_1_25`, existence and Bernstein's bound).

Let `Hs ∈ C³(ℝⁿ)` with `|Hs(p)| → ∞` as `|p| → ∞`, `u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀` bounded,
`n ≥ 1`, and `ε_k > 0` with `ε_k n < 1` and `ε_k → 0`.  There is `C` and, for each `k`, a
global classical solution `U_k` of `u_t + Hs(Du) = ε_k Δu` on `ℝⁿ × [0, ∞)`, `U_k(·, 0) = u₀`
(unique in the class of bounded solutions with bounded gradient on every `[0, T]`), with
`|∂_t U_k| + |D U_k| ≤ C` for `t > 0`, and a strictly increasing `σ` and a continuous `u` on
`[0, ∞) × ℝⁿ` such that `U_{σ j} → u` locally uniformly on `[0, ∞) × ℝⁿ` (the solutions are
functions of `(x, t)`, `u` of `(t, x)`: `U_{σ j}(x, t) → u(t, x)`), `u(0, ·) = u₀` and `u` is a
viscosity solution of `u_t + Hs(Du) = 0` on `(0, ∞) × ℝⁿ`, where `Hs` is evaluated at the vector
`rieszSymm n (Du)` that represents the differential `Du`; also `ε_{σ j} → 0`. -/
theorem vanishing_viscosity_cauchy (hn : 0 < n) (hHs : ContDiff ℝ 3 Hs)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ |Hs p|)
    {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2)
    {E : ℕ → ℝ} (hE : ∀ k, 0 < E k ∧ E k * n < 1) (hE0 : Tendsto E atTop (𝓝 0)) :
    ∃ (C : ℝ) (U : ℕ → Eucl n × ℝ → ℝ),
      (∀ k, IsGlobalHJSolution (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) u₀ (U k) ∧
        (∀ T : ℝ, 0 < T →
          IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T (U k)) ∧
        (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T →
            IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T v) →
          (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = U k (x, t)) ∧
        ∀ x : Eucl n, ∀ t : ℝ, 0 < t →
          |deriv (fun s => U k (x, s)) t| + ‖gradient (fun y => U k (y, t)) x‖ ≤ C) ∧
      ∃ (σ : ℕ → ℕ) (u : ℝ × Eucl n → ℝ), StrictMono σ ∧
        Tendsto (fun j => E (σ j)) atTop (𝓝 0) ∧
        ContinuousOn u (Ici 0 ×ˢ univ) ∧
        TendstoLocallyUniformlyOn (fun j (z : ℝ × Eucl n) => U (σ j) (z.2, z.1)) u atTop
          (Ici 0 ×ˢ univ) ∧
        (∀ x : Eucl n, u (0, x) = u₀ x) ∧
        IsViscositySolution (Ioi 0) (fun _ _ p => Hs (rieszSymm n p)) u := by
  sorry

/-- **Theorem 1.13 of Tran's book with nothing assumed on the viscous solutions** (`H = H(p)`),
for the viscosities `ε_k = 1 / (n (k + 2))`.  This is `vanishing_viscosity_cauchy` with that
sequence (`ε_k n < 1`, `ε_k → 0`); see there and in the module docstring for the statement and the
differences from the book. -/
theorem tran_theorem_1_13_unconditional (hn : 0 < n) (hHs : ContDiff ℝ 3 Hs)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ |Hs p|)
    {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2) :
    ∃ E : ℕ → ℝ, (∀ k, 0 < E k ∧ E k * n < 1) ∧ Tendsto E atTop (𝓝 0) ∧
    ∃ (C : ℝ) (U : ℕ → Eucl n × ℝ → ℝ),
      (∀ k, IsGlobalHJSolution (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) u₀ (U k) ∧
        (∀ T : ℝ, 0 < T →
          IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T (U k)) ∧
        (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T →
            IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T v) →
          (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = U k (x, t)) ∧
        ∀ x : Eucl n, ∀ t : ℝ, 0 < t →
          |deriv (fun s => U k (x, s)) t| + ‖gradient (fun y => U k (y, t)) x‖ ≤ C) ∧
      ∃ (σ : ℕ → ℕ) (u : ℝ × Eucl n → ℝ), StrictMono σ ∧
        Tendsto (fun j => E (σ j)) atTop (𝓝 0) ∧
        ContinuousOn u (Ici 0 ×ˢ univ) ∧
        TendstoLocallyUniformlyOn (fun j (z : ℝ × Eucl n) => U (σ j) (z.2, z.1)) u atTop
          (Ici 0 ×ˢ univ) ∧
        (∀ x : Eucl n, u (0, x) = u₀ x) ∧
        IsViscositySolution (Ioi 0) (fun _ _ p => Hs (rieszSymm n p)) u := by
  sorry

end PDEBase.HamiltonJacobi

end
