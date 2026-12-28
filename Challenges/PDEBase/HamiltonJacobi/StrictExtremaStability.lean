/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: stability of strict local extrema under uniform convergence

Targets from `PDEBase.HamiltonJacobi.StrictExtremaStability`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Filter Topology Metric Set

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Stability of strict local maxima (ball form)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Lemma 1.12, `chapter1-HJ.tex`, lines 624–629, proof lines 632–647):

If continuous functions `u k : EuclideanSpace ℝ (Fin n) → ℝ` converge locally uniformly to `v`,
`φ` is continuous (the book takes `φ ∈ C¹`, but only continuity is used), and `v - φ` has a strict
local maximum at `x₀`, then for every `r > 0`, eventually in `k` there exists `x ∈ ball x₀ r` at
which `u k - φ` attains a local maximum.

Stated for a sequence `u : ℕ → _ → ℝ` rather than a continuous parameter `ε → 0⁺`, and without the
normalization `v x₀ = φ x₀` (which is absorbed into `v x₀ - φ x₀`). -/
theorem eventually_exists_isLocalMax_in_ball_of_strictLocalMax {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu_cont : ∀ k, Continuous (u k)) (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformly u v atTop)
    (hstrict : ∀ᶠ y in 𝓝[≠] x₀, v y - φ y < v x₀ - φ x₀)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∃ x ∈ Metric.ball x₀ r, IsLocalMax (fun y => u k y - φ y) x := by
  sorry

/-- **Stability of strict local maxima (subsequence form)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Lemma 1.12, `chapter1-HJ.tex`, lines 624–629, proof lines 648–651):

Under the assumptions of `eventually_exists_isLocalMax_in_ball_of_strictLocalMax`, there exist a
sequence of points `x : ℕ → EuclideanSpace ℝ (Fin n)` and a strictly increasing subsequence
`σ : ℕ → ℕ` such that eventually `u k - φ` has a local maximum at `x k`, and `x (σ j) → x₀` as
`j → ∞`. -/
theorem exists_isLocalMax_subseq_tendsto_of_strictLocalMax {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu_cont : ∀ k, Continuous (u k)) (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformly u v atTop)
    (hstrict : ∀ᶠ y in 𝓝[≠] x₀, v y - φ y < v x₀ - φ x₀) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ᶠ k in atTop, IsLocalMax (fun y => u k y - φ y) (x k)) ∧
      Tendsto (x ∘ σ) atTop (𝓝 x₀) := by
  sorry

/-- **Stability of strict local minima (ball form)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Lemma 1.12, `chapter1-HJ.tex`, lines 624–629):

Mirror of `eventually_exists_isLocalMax_in_ball_of_strictLocalMax` for strict local minima:
if continuous functions `u k` converge locally uniformly to `v`, `φ` is continuous, and `v - φ` has
a strict local minimum at `x₀`, then for every `r > 0`, eventually in `k` there exists
`x ∈ ball x₀ r` at which `u k - φ` attains a local minimum. -/
theorem eventually_exists_isLocalMin_in_ball_of_strictLocalMin {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu_cont : ∀ k, Continuous (u k)) (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformly u v atTop)
    (hstrict : ∀ᶠ y in 𝓝[≠] x₀, v x₀ - φ x₀ < v y - φ y)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∃ x ∈ Metric.ball x₀ r, IsLocalMin (fun y => u k y - φ y) x := by
  sorry

/-- **Stability of strict local minima (subsequence form)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Lemma 1.12, `chapter1-HJ.tex`, lines 624–629):

Mirror of `exists_isLocalMax_subseq_tendsto_of_strictLocalMax` for strict local minima: there exist
`x : ℕ → EuclideanSpace ℝ (Fin n)` and a strictly increasing `σ : ℕ → ℕ` such that eventually
`u k - φ` has a local minimum at `x k`, and `x (σ j) → x₀` as `j → ∞`. -/
theorem exists_isLocalMin_subseq_tendsto_of_strictLocalMin {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu_cont : ∀ k, Continuous (u k)) (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformly u v atTop)
    (hstrict : ∀ᶠ y in 𝓝[≠] x₀, v x₀ - φ x₀ < v y - φ y) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ᶠ k in atTop, IsLocalMin (fun y => u k y - φ y) (x k)) ∧
      Tendsto (x ∘ σ) atTop (𝓝 x₀) := by
  sorry

end PDEBase.HamiltonJacobi

end
