/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli

/-!
# Challenge: minimizers of the action have bounded speed

Targets from `PDEBase.Control.MinimizerSpeedBoundTorus` and the modules it imports, for Lemma 7.2
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`,
lines 111–145): the lemma itself, and the form with a bound on the displacement that its proof
goes through. Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

/-- **Lemma 7.2 with a bound on the displacement** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 111–145): under `IsPeriodicTonelli L θ`, for any
`T > 0` and `D ≥ 0`, there exists a constant `C > 0` depending only on `L`, `θ`, `T`, and `D` such
that every action minimizer `ω` on `[0, T]` with `‖path x₀ 0 ω T - x₀‖ ≤ D` has speed bounded by
`C` at every `t ∈ [0, T]`. The book's lemma, with no bound on the displacement, is
`minimizer_speed_bound_torus`. -/
theorem minimizer_speed_bound {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T D : ℝ} (hT : 0 < T) (_hD : 0 ≤ D) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      IsActionMinimizer L T x₀ ω → ‖path x₀ 0 ω T - x₀‖ ≤ D →
        ∀ t ∈ Set.Icc 0 T, ‖derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t‖ ≤ C := by
  sorry

/-- **Lemma 7.2** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 111–145): under `IsPeriodicTonelli L θ`, for any `T > 0` there is a
constant `C > 0`, depending only on `L`, `θ`, `n` and `T` (the book's `C_T`), such that every
action minimizer `ω` on `[0, T]` (Definition 7.1, `IsActionMinimizer`) has speed at most `C` at
every `t ∈ [0, T]`. -/
theorem minimizer_speed_bound_torus {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      IsActionMinimizer L T x₀ ω →
        ∀ t ∈ Set.Icc 0 T, ‖derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t‖ ≤ C := by
  sorry

end PDEBase.Control
