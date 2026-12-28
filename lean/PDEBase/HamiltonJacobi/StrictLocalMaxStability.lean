/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Strict Local Maxima under Locally Uniform Convergence, on a Proper Metric Space

The one general form of the stability of a strict local maximum (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Lemma 1.12), shared by `StrictExtremaStability`,
`ViscosityStability` and `VanishingViscosity`.

Let `X` be a proper metric space, `Ω ⊆ X` open, `u k` and `φ` continuous on `Ω`, `u k → v` locally
uniformly on `Ω`, and let `v - φ` have a strict local maximum at `x₀ ∈ Ω`. Then, eventually in `k`,
`u k - φ` has a local maximum in any given ball around `x₀`, and a subsequence of such maxima
converges to `x₀`.

## Main results

* `PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax_on`: ball form.
* `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_on`: subsequence form.
-/

set_option autoImplicit false

open Filter Topology Metric Set

namespace PDEBase.HamiltonJacobi

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Strict local maximum stability, ball form, on an open subset of a proper metric space.**
If `u k → v` locally uniformly on the open set `Ω`, all functions `u k` and `φ` are continuous on
`Ω`, and `v - φ` has a strict local maximum at `x₀ ∈ Ω`, then for every `r > 0`, eventually in `k`
the function `u k - φ` has a local maximum at some point of `Ω ∩ ball x₀ r`. -/
theorem eventually_exists_isLocalMax_in_ball_of_strictLocalMax_on
    {Ω : Set X} (hΩ : IsOpen Ω) {u : ℕ → X → ℝ} {v φ : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (hu_cont : ∀ k, ContinuousOn (u k) Ω) (hφ_cont : ContinuousOn φ Ω)
    (htend : TendstoLocallyUniformlyOn u v atTop Ω)
    (hstrict : ∀ᶠ z in 𝓝[≠] x₀, v z - φ z < v x₀ - φ x₀)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∃ z ∈ Metric.ball x₀ r, z ∈ Ω ∧ IsLocalMax (fun y => u k y - φ y) z := by
  have hv_cont : ContinuousOn v Ω :=
    htend.continuousOn (Filter.Frequently.of_forall hu_cont)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hstrict
  obtain ⟨δ, hδ_pos, hδ⟩ := hstrict
  let r₁ : ℝ := min r (min (ε₀ / 2) (δ / 2))
  have hr₁_pos : 0 < r₁ := lt_min hr (lt_min (half_pos hε₀_pos) (half_pos hδ_pos))
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_lt_ε₀ : r₁ < ε₀ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hε₀_pos)
  have hr₁_lt_δ : r₁ < δ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ_pos)
  have hcb_sub : Metric.closedBall x₀ r₁ ⊆ Ω := fun z hz =>
    hε₀_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hr₁_lt_ε₀))
  have hsph_sub : Metric.sphere x₀ r₁ ⊆ Ω :=
    Subset.trans Metric.sphere_subset_closedBall hcb_sub
  -- a gap `α` for `v - φ` on the sphere (the sphere may be empty)
  obtain ⟨α, hα_lt, hα⟩ : ∃ α : ℝ, α < v x₀ - φ x₀ ∧
      ∀ y ∈ Metric.sphere x₀ r₁, v y - φ y ≤ α := by
    rcases (Metric.sphere x₀ r₁).eq_empty_or_nonempty with hempty | hne
    · exact ⟨v x₀ - φ x₀ - 1, by linarith, by simp [hempty]⟩
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
        (isCompact_sphere x₀ r₁).exists_isMaxOn hne
          ((hv_cont.mono hsph_sub).sub (hφ_cont.mono hsph_sub))
      have hy₀_ne : y₀ ≠ x₀ := by
        intro heq
        rw [heq, Metric.mem_sphere, dist_self] at hy₀_mem
        linarith
      have hy₀_lt_δ : dist y₀ x₀ < δ := by
        rw [Metric.mem_sphere] at hy₀_mem
        linarith
      exact ⟨v y₀ - φ y₀, hδ hy₀_lt_δ hy₀_ne, fun y hy => hy₀_max hy⟩
  let Δ : ℝ := (v x₀ - φ x₀) - α
  have hΔ_pos : 0 < Δ := sub_pos.mpr hα_lt
  have hunif : TendstoUniformlyOn u v atTop (Metric.closedBall x₀ r₁) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp htend
      (Metric.closedBall x₀ r₁) hcb_sub (isCompact_closedBall x₀ r₁)
  have hev : ∀ᶠ k in atTop, ∀ y ∈ Metric.closedBall x₀ r₁, dist (v y) (u k y) < Δ / 2 :=
    Metric.tendstoUniformlyOn_iff.mp hunif (Δ / 2) (half_pos hΔ_pos)
  filter_upwards [hev] with k hk
  have hdiff_cont : ContinuousOn (fun y => u k y - φ y) (Metric.closedBall x₀ r₁) :=
    ((hu_cont k).mono hcb_sub).sub (hφ_cont.mono hcb_sub)
  obtain ⟨zk, hzk_mem, hzk_max⟩ :=
    (isCompact_closedBall x₀ r₁).exists_isMaxOn
      ⟨x₀, Metric.mem_closedBall_self hr₁_pos.le⟩ hdiff_cont
  have hzk_lt : dist zk x₀ < r₁ := by
    by_contra hnotlt
    push Not at hnotlt
    have hzk_sph : zk ∈ Metric.sphere x₀ r₁ :=
      Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hzk_mem) hnotlt)
    have h1 : v zk - φ zk ≤ α := hα zk hzk_sph
    have h2 : |u k zk - v zk| < Δ / 2 := by
      have := hk zk hzk_mem
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this
    have h3 : |u k x₀ - v x₀| < Δ / 2 := by
      have := hk x₀ (Metric.mem_closedBall_self hr₁_pos.le)
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this
    have h4 : u k x₀ - φ x₀ ≤ u k zk - φ zk :=
      hzk_max (Metric.mem_closedBall_self hr₁_pos.le)
    have h2' := (abs_lt.mp h2).2
    have h3' := (abs_lt.mp h3).1
    linarith
  have hzk_ball : zk ∈ Metric.ball x₀ r₁ := Metric.mem_ball.mpr hzk_lt
  refine ⟨zk, Metric.mem_ball.mpr (lt_of_lt_of_le hzk_lt hr₁_le_r), hcb_sub hzk_mem, ?_⟩
  exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzk_ball) fun y hy =>
    hzk_max (Metric.ball_subset_closedBall hy)

/-- **Strict local maximum stability, subsequence form, on an open subset of a proper metric
space.** Under the hypotheses of `eventually_exists_isLocalMax_in_ball_of_strictLocalMax_on`, there
are a strictly increasing `σ : ℕ → ℕ` and points `z m ∈ Ω` converging to `x₀` such that
`u (σ m) - φ` has a local maximum at `z m` for every `m`. -/
theorem exists_isLocalMax_subseq_tendsto_of_strictLocalMax_on
    {Ω : Set X} (hΩ : IsOpen Ω) {u : ℕ → X → ℝ} {v φ : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (hu_cont : ∀ k, ContinuousOn (u k) Ω) (hφ_cont : ContinuousOn φ Ω)
    (htend : TendstoLocallyUniformlyOn u v atTop Ω)
    (hstrict : ∀ᶠ z in 𝓝[≠] x₀, v z - φ z < v x₀ - φ x₀) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → X),
      StrictMono σ ∧ (∀ m, z m ∈ Ω) ∧
      (∀ m, IsLocalMax (fun y => u (σ m) y - φ y) (z m)) ∧
      Tendsto z atTop (𝓝 x₀) := by
  have hball : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ∃ z ∈ Metric.ball x₀ (1 / ((m : ℝ) + 1)),
        z ∈ Ω ∧ IsLocalMax (fun y => u k y - φ y) z := fun m => by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simpa [Filter.eventually_atTop] using
      eventually_exists_isLocalMax_in_ball_of_strictLocalMax_on hΩ hx₀ hu_cont hφ_cont htend
        hstrict hpos
  choose N hN using hball
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun m prev => max (prev + 1) (N (m + 1)))
  have hσ_strict : StrictMono σ :=
    strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hσ_ge : ∀ m, N m ≤ σ m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hex : ∀ m : ℕ, ∃ z ∈ Metric.ball x₀ (1 / ((m : ℝ) + 1)),
      z ∈ Ω ∧ IsLocalMax (fun y => u (σ m) y - φ y) z :=
    fun m => hN m (σ m) (hσ_ge m)
  choose z hz_ball hz_Ω hz_max using hex
  refine ⟨σ, z, hσ_strict, hz_Ω, hz_max, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨M, fun m hm => ?_⟩
  have h1 : dist (z m) x₀ < 1 / ((m : ℝ) + 1) := Metric.mem_ball.mp (hz_ball m)
  have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hm 1
  exact lt_of_lt_of_le h1 (le_trans h2 hM.le)

end PDEBase.HamiltonJacobi
