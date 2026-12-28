/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.Spec.HamiltonJacobi.TerminalViscosity
import PDEBase.Spec.Control.DifferentialGame

/-!
# Challenge: solutions as lower values of differential games

Targets from `PDEBase.HamiltonJacobi.GameRepresentation`, for Theorems 3.11 and 3.13 and Remark 3.12
(`chapter3-HJ.tex`, lines 572–603 and 632–650) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric PDEBase.Control
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 3.11** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 572–589, proof lines 591–599): a Lipschitz solution of a
terminal value problem with a Lipschitz, possibly nonconvex, Hamiltonian is the lower value of a
differential game.

Let `H` satisfy `|H(x, 0)| ≤ C` and `|H(x, p) - H(y, q)| ≤ C (‖x - y‖ + ‖p - q‖)`, and let `g` be
bounded by `C` and `C`-Lipschitz. Let `u` be bounded, uniformly continuous on `[0, T] × ℝⁿ`, a
viscosity solution in the sense of Definition 3.1 (`IsTerminalViscositySolution`) of
`u_t + H(x, Du) = 0` in `(0, T) × ℝⁿ` with `u(T, ·) = g`, and `R`-Lipschitz in `x` at each time of
`(0, T)`. Then `u` is the lower value (`lowerGameValue`) of the game with
`A = closedBall 0 R`, `B = closedBall 0 1`, `f(x, a, b) = C b` and
`h(x, a, b) = H(x, a) - C ⟪a, b⟫`, at every `(t, x)` with `0 ≤ t ≤ T`; the book states it for
`0 < t < T`. The trajectory of the game solves `y' = C β[a]` and the payoff is
`∫_t^T (H(y(s), a(s)) - C a(s) · β[a](s)) ds + g(y(T))`, which is the displayed formula of the book.

The game of Section 3.1 requires its constant to bound `f`, `h` and `g` and to be a Lipschitz
constant of each in `x`. It is `C (1 + 2 R)` here, not the `C` of the Hamiltonian: `‖f‖ ≤ C`,
`|h| ≤ |H(x, a)| + C |⟪a, b⟫| ≤ C + C R + C R`, and `g` is bounded by `C`.

Differences from the book, all on purpose. Coercivity of `H` is not assumed: it serves only to make
the solution Lipschitz, and here `u` and `R` are hypotheses. And the book applies Theorem 3.4 (i)
as if the lower Hamiltonian of the game were `H`, while Lemma 3.10 gives that only for `‖p‖ ≤ R`:
here `u` is shown to solve the equation with the lower Hamiltonian, since a test function touching
an `R`-Lipschitz function has space gradient of norm at most `R`
(`norm_spaceGradient_le_of_isLocalMax`, `norm_spaceGradient_le_of_isLocalMin`), and the uniqueness
in Theorem 3.4 (i) (`lowerGameValue_unique`) identifies `u` with the lower value. -/
theorem terminalViscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
        (hH0 : ∀ x, |H x 0| ≤ C)
    (hHLip : ∀ x y p q, |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_bdd : ∀ x, |g x| ≤ C)
        (hg_lip : ∀ x y, |g x - g y| ≤ C * ‖x - y‖)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
        (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
    (hu_term : ∀ x, u (T, x) = g x)
    (hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, |u (t, x) - u (t, y)| ≤ R * ‖x - y‖) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) = lowerGameValue (A := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
          (B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ _ b => C • (b : EuclideanSpace ℝ (Fin n)))
            (fun x a b
            => H x a - C * inner ℝ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)))
        g T t x := by
  sorry

/-- **Remark 3.12** (`chapter3-HJ.tex`, lines 601–603): in the game of Theorem 3.11, whose control
set for player I is `A = closedBall 0 R`, the controls of player I on `[t, T]` are exactly the
measurable maps with values of norm at most `R`. The game takes controls `ℝ → A` that are
measurable (`lowerGameValue`); such a map is a measurable `a : ℝ → ℝⁿ` with `‖a s‖ ≤ R` for every
`s`, and conversely. The book speaks of the essentially bounded maps `[t, T] → ℝⁿ` with
`‖a‖_{L^∞} ≤ R`, that is, bounded by `R` almost everywhere: they are the same up to the
modification on a null set of the value of a control, which `gamePayoff_congr_ae` shows to change
nothing. -/
theorem exists_measurable_ball_control_iff {n : ℕ} {R : ℝ} {a : ℝ → EuclideanSpace ℝ (Fin n)} :
    (∃ α : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Measurable α ∧ ∀ s,
        (α s : EuclideanSpace ℝ (Fin n)) = a s) ↔
      Measurable a ∧ ∀ s, ‖a s‖ ≤ R := by
  sorry

/-- **Theorem 3.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 632–650, proof lines 654–672): the initial value problem.

Let `H` satisfy `|H(x, 0)| ≤ C` and `|H(x, p) - H(y, q)| ≤ C (‖x - y‖ + ‖p - q‖)`, and let `u₀` be
bounded by `C` and `C`-Lipschitz. Let `u` be bounded, uniformly continuous on `[0, T] × ℝⁿ`, a
viscosity solution in the library's sense for initial value problems (`IsViscositySolution`) of
`u_t + H(x, Du) = 0` in `(0, T) × ℝⁿ` with `u(0, ·) = u₀`, and `R`-Lipschitz in `x` at each time of
`(0, T)`. Then, for `0 ≤ t ≤ T`, `u(t, x)` is the lower value, at time `T - t`, of the game of
Theorem 3.11 for `f(x, a, b) = C b` and `h(x, a, b) = -H(x, a) - C ⟪a, b⟫`, with terminal payoff
`u₀`. The book states it for `0 < t < T`. As there, the proof is Theorem 3.11 for
`v(t, x) = u(T - t, x)` and `K = -H`, through the time reversal of `TerminalViscosity.lean`
(`isTerminalViscositySolution_iff_timeReverse`). The constant of the game is `C (1 + 2 R)`, and the
differences from the book are those of Theorem 3.11 (`terminalViscositySolution_eq_lowerGameValue`):
no coercivity, and `u` with its Lipschitz constant `R` are hypotheses. -/
theorem viscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
        (hH0 : ∀ x, |H x 0| ≤ C)
    (hHLip : ∀ x y p q, |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_bdd : ∀ x, |u₀ x| ≤ C)
        (hu₀_lip : ∀ x y, |u₀ x - u₀ y| ≤ C * ‖x - y‖)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
        (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsViscositySolution (Set.Ioo 0 T)
      (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x)
    (hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, |u (t, x) - u (t, y)| ≤ R * ‖x - y‖) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) = lowerGameValue (A := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
          (B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ _ b => C • (b : EuclideanSpace ℝ (Fin n)))
            (fun x a b
            => -H x a - C * inner ℝ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)))
        u₀ T (T - t) x := by
  sorry

end PDEBase.HamiltonJacobi

end
