/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StrictLocalMaxStability

/-!
# Stability of Strict Extrema under Locally Uniform Convergence

This file formalizes Lemma 1.12 (`Stability lemma`) of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter1-HJ.tex`, lines 624–629; proof lines 632–652), on
`EuclideanSpace ℝ (Fin n)`.

## Differences of form from the book

* The book considers a family `{u^ε}_{ε > 0}` converging locally uniformly as `ε → 0⁺`; here we
  state the results for a sequence `u : ℕ → E → ℝ` (`TendstoLocallyUniformly u v atTop`), which
  is the form used in sequential stability and vanishing-viscosity arguments.
* The book assumes `φ ∈ C¹(ℝⁿ)` and `u(x₀) = φ(x₀)`. Because the proof only uses continuity of `φ`
  and the strict local extremum condition `∀ᶠ y in 𝓝[≠] x₀, v y - φ y < v x₀ - φ x₀` (respectively
  `>` for minima), we state the lemmas for continuous `φ` without assuming `v x₀ = φ x₀`.

## Main results

* `PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax`:
  for every `r > 0`, eventually in `k` there is a local maximum of `u k - φ` in `ball x₀ r`.
* `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax`:
  the book's conclusion for maxima: eventually `x k` is a local maximum of `u k - φ`, and a
  subsequence `x ∘ σ` converges to `x₀`.
* `PDEBase.HamiltonJacobi.eventually_exists_isLocalMin_in_ball_of_strictLocalMin`:
  the corresponding ball form for strict local minima.
* `PDEBase.HamiltonJacobi.exists_isLocalMin_subseq_tendsto_of_strictLocalMin`:
  the corresponding subsequence form for strict local minima.
-/

set_option autoImplicit false

open Filter Topology Metric Set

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
  filter_upwards [eventually_exists_isLocalMax_in_ball_of_strictLocalMax_on isOpen_univ
    (Set.mem_univ x₀) (fun k => (hu_cont k).continuousOn) hφ_cont.continuousOn
    (tendstoLocallyUniformlyOn_univ.mpr htend) hstrict hr] with k hk
  obtain ⟨z, hz, -, hmax⟩ := hk
  exact ⟨z, hz, hmax⟩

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
  have hball : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ∃ y ∈ Metric.ball x₀ (1 / ((j : ℝ) + 1)), IsLocalMax (fun z => u k z - φ z) y := fun j =>
    Filter.eventually_atTop.mp
      (eventually_exists_isLocalMax_in_ball_of_strictLocalMax hu_cont hφ_cont htend hstrict
        (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
  choose N hN using hball
  -- Inductive strictly increasing subsequence σ with N j ≤ σ j
  let σ : ℕ → ℕ := Nat.rec (N 0) fun j prev => max (prev + 1) (N (j + 1))
  have hσ_strict : StrictMono σ := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (σ j)) (le_max_left _ _)
  have hσ_ge : ∀ j : ℕ, N j ≤ σ j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  -- Pick a local maximum in ball x₀ (1 / (j + 1)) at index σ j
  have hex_sub : ∀ j : ℕ,
      ∃ y ∈ Metric.ball x₀ (1 / ((j : ℝ) + 1)), IsLocalMax (fun z => u (σ j) z - φ z) y :=
    fun j => hN j (σ j) (hσ_ge j)
  choose ysub hysub_ball hysub_max using hex_sub
  -- Pick a local maximum in ball x₀ 1 for all k ≥ N 0
  have hex_all : ∀ k : ℕ, N 0 ≤ k → ∃ y : EuclideanSpace ℝ (Fin n),
      IsLocalMax (fun z => u k z - φ z) y := fun k hk => by
    obtain ⟨y, _, hy⟩ := hN 0 k hk
    exact ⟨y, hy⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    @dite _ (∃ j : ℕ, σ j = k) (Classical.propDecidable _)
      (fun h => ysub h.choose)
      (fun _ => if hk : N 0 ≤ k then (hex_all k hk).choose else x₀)
  have hx_sub : ∀ j : ℕ, x (σ j) = ysub j := fun j => by
    have hex : ∃ i : ℕ, σ i = σ j := ⟨j, rfl⟩
    have hch : hex.choose = j := hσ_strict.injective hex.choose_spec
    simp only [x, dite_eq_left_of_eq_true (eq_true hex), hch]
  refine ⟨x, σ, hσ_strict, ?_, ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨N 0, fun k hk => ?_⟩
    dsimp only [x]
    rcases Classical.em (∃ j : ℕ, σ j = k) with h | h
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have hmax := hysub_max h.choose
      rw [h.choose_spec] at hmax
      exact hmax
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true hk)]
      exact (hex_all k hk).choose_spec
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    refine ⟨J, fun j hj => ?_⟩
    simp only [Function.comp_apply, hx_sub]
    have hlt1 : dist (ysub j) x₀ < 1 / ((j : ℝ) + 1) := Metric.mem_ball.mp (hysub_ball j)
    have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := by
      gcongr
    linarith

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
  have htend_neg : TendstoLocallyUniformly (fun k y => -u k y) (fun y => -v y) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at htend ⊢
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    have h := Metric.tendstoUniformlyOn_iff.mp (htend K hK)
    intro ε hε
    filter_upwards [h ε hε] with k hk x hx
    simpa [Real.dist_eq, abs_sub_comm] using hk x hx
  have hstrict_neg : ∀ᶠ y in 𝓝[≠] x₀, -v y - (-φ y) < -v x₀ - (-φ x₀) := by
    filter_upwards [hstrict] with y hy
    linarith
  have hmax := eventually_exists_isLocalMax_in_ball_of_strictLocalMax
    (fun k => (hu_cont k).neg) hφ_cont.neg htend_neg hstrict_neg hr
  filter_upwards [hmax] with k ⟨x, hx_ball, hx_max⟩
  refine ⟨x, hx_ball, ?_⟩
  filter_upwards [hx_max] with y hy
  simp only [Pi.neg_apply] at hy
  linarith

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
  have htend_neg : TendstoLocallyUniformly (fun k y => -u k y) (fun y => -v y) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at htend ⊢
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    have h := Metric.tendstoUniformlyOn_iff.mp (htend K hK)
    intro ε hε
    filter_upwards [h ε hε] with k hk x hx
    simpa [Real.dist_eq, abs_sub_comm] using hk x hx
  have hstrict_neg : ∀ᶠ y in 𝓝[≠] x₀, -v y - (-φ y) < -v x₀ - (-φ x₀) := by
    filter_upwards [hstrict] with y hy
    linarith
  obtain ⟨x, σ, hσ, hmax, hlim⟩ := exists_isLocalMax_subseq_tendsto_of_strictLocalMax
    (fun k => (hu_cont k).neg) hφ_cont.neg htend_neg hstrict_neg
  refine ⟨x, σ, hσ, ?_, hlim⟩
  filter_upwards [hmax] with k hk
  filter_upwards [hk] with y hy
  simp only [Pi.neg_apply] at hy
  linarith

end PDEBase.HamiltonJacobi
