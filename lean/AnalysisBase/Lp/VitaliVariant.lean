/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A variant of Vitali's covering theorem

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.25 (p. 37).

A family `F` of nondegenerate closed balls is a set of pairs `(c, r)` (center, radius `r > 0`) with
the ball `closedBall c r`, and `B̂ = closedBall c (5 r)` is the five-times enlargement. `F` is a
*fine cover* of `A` if every `x ∈ A` lies in balls of `F` of arbitrarily small radius. The theorem
says that if the radii are bounded, there is a countable disjoint subfamily `G ⊆ F` such that, for
each finite `S ⊆ F`, the points of `A` outside `⋃ S` lie in `B̂` for some `B ∈ G ∖ S`.

We work in any separable pseudo-metric space (the book has `ℝⁿ`). In `ℝⁿ` with `n ≥ 1` the book's
hypotheses `sup diam B < ∞` and `inf {diam B | x ∈ B ∈ F} = 0` are the bounds on the radii
and the smallness of radii used here, since `diam (closedBall c r) = 2 r`.
-/

namespace AnalysisBase.Lp

open Metric Set TopologicalSpace

variable {α : Type*} [PseudoMetricSpace α] [SeparableSpace α]

/-- **A variant of Vitali's covering theorem** (Evans–Gariepy, Theorem 1.25, p. 37). Let `F` be a
family of closed balls (pairs `(center, radius)` with positive radius) with bounded radii which is a
fine cover of `A`. Then there is a countable pairwise disjoint subfamily `G ⊆ F` such that for
every finite `S ⊆ F`, `A ∖ ⋃_{B ∈ S} B ⊆ ⋃_{B ∈ G ∖ S} B̂`, where `B̂` is the ball with the same
center and five times the radius. -/
theorem exists_countable_disjoint_subfamily_variant (F : Set (α × ℝ)) (hpos : ∀ p ∈ F, 0 < p.2)
    (R : ℝ) (hR : ∀ p ∈ F, p.2 ≤ R) (A : Set α)
    (hfine : ∀ x ∈ A, ∀ ε > 0, ∃ p ∈ F, x ∈ closedBall p.1 p.2 ∧ p.2 < ε) :
    ∃ G ⊆ F, G.Countable ∧ G.PairwiseDisjoint (fun p => closedBall p.1 p.2) ∧
      ∀ S : Finset (α × ℝ), (S : Set (α × ℝ)) ⊆ F →
        A \ ⋃ p ∈ S, closedBall p.1 p.2 ⊆
          ⋃ q ∈ G \ (S : Set (α × ℝ)), closedBall q.1 (5 * q.2) := by
  obtain ⟨G, hGF, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : α × ℝ => closedBall p.1 p.2) F Prod.snd 2 one_lt_two (fun p hp => (hpos p hp).le) R hR
    (fun p hp => ⟨p.1, mem_closedBall_self (hpos p hp).le⟩)
  refine ⟨G, hGF, ?_, hdisj, ?_⟩
  · exact hdisj.countable_of_nonempty_interior fun p hp =>
      ⟨p.1, mem_interior.2 ⟨ball p.1 p.2, ball_subset_closedBall, isOpen_ball,
        mem_ball_self (hpos p (hGF hp))⟩⟩
  · intro S hSF x ⟨hxA, hxS⟩
    have hopen : IsOpen ((⋃ p ∈ S, closedBall p.1 p.2)ᶜ) :=
      (S.finite_toSet.isClosed_biUnion fun p _ => isClosed_closedBall).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hxS
    obtain ⟨p, hpF, hxp, hpε⟩ := hfine x hxA (ε / 2) (half_pos hε)
    -- the ball `p` is disjoint from all balls of `S`
    have hpS : ∀ q ∈ S, Disjoint (closedBall p.1 p.2) (closedBall q.1 q.2) := by
      intro q hq
      rw [Set.disjoint_left]
      intro y hy hyq
      have : y ∈ ball x ε := by
        rw [mem_ball]
        calc dist y x ≤ dist y p.1 + dist p.1 x := dist_triangle _ _ _
          _ ≤ p.2 + p.2 := by
            gcongr
            · exact mem_closedBall.1 hy
            · rw [dist_comm]; exact mem_closedBall.1 hxp
          _ < ε := by linarith
      exact hball this (mem_iUnion₂.2 ⟨q, hq, hyq⟩)
    obtain ⟨b, hbG, ⟨z, hzp, hzb⟩, hrb⟩ := hcov p hpF
    have hbS : b ∉ (S : Set (α × ℝ)) := by
      intro hb
      exact Set.disjoint_left.1 (hpS b hb) hzp hzb
    refine mem_iUnion₂.2 ⟨b, ⟨hbG, hbS⟩, ?_⟩
    have h1 := mem_closedBall.1 hzp
    have h2 := mem_closedBall.1 hzb
    have h3 := mem_closedBall.1 hxp
    rw [mem_closedBall]
    have h1' : dist p.1 z ≤ p.2 := by rw [dist_comm]; exact h1
    linarith [dist_triangle4 x p.1 z b.1]

end AnalysisBase.Lp
