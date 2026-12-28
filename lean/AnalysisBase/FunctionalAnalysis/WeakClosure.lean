/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Mazur's lemma and weak lower semicontinuity

Weak convergence is expressed through continuous linear functionals. The equality of weak and
norm closures of convex sets gives norm approximations from each tail. Finite initial convex
hulls give the initial-segment version. Separating closed convex sublevel sets proves weak
lower semicontinuity along any filter, with the lower limit taken in a complete linear order
such as the extended reals, and hence for sequences.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Mazur's lemma, tail form.** A weak limit is a strong limit of convex combinations of the
tails of the sequence. -/
theorem exists_tendsto_convexHull_tail_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ y : ℕ → E, (∀ n, y n ∈ convexHull ℝ (u '' Set.Ici n)) ∧ Tendsto y atTop (𝓝 x) := by
  have htop : Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop
      (𝓝 (toWeakSpace ℝ E x)) := by
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip ?_).mpr
    · exact hweak
    · intro a b hab
      exact SeparatingDual.eq_iff_forall_dual_eq.mpr fun f => congrArg (fun g => g f) hab
  have hx_closure (n : ℕ) : x ∈ closure (convexHull ℝ (u '' Set.Ici n)) := by
    have hx_weak : toWeakSpace ℝ E x ∈
        closure (toWeakSpace ℝ E '' convexHull ℝ (u '' Set.Ici n)) := by
      apply mem_closure_of_tendsto htop
      filter_upwards [eventually_ge_atTop n] with k hk
      exact ⟨u k, subset_convexHull ℝ _ ⟨k, hk, rfl⟩, rfl⟩
    rw [← (convex_convexHull ℝ (u '' Set.Ici n)).toWeakSpace_closure ℝ] at hx_weak
    obtain ⟨v, hv, hvx⟩ := hx_weak
    exact (toWeakSpace ℝ E).injective hvx ▸ hv
  choose y hy_mem hy_dist using fun n =>
    Metric.mem_closure_iff.mp (hx_closure n) (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨y, hy_mem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun n => dist_nonneg)
    (fun n => (dist_comm (y n) x).trans_le (hy_dist n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Mazur's lemma, initial form.** A weak limit is a strong limit of convex combinations of the
first terms of the sequence. -/
theorem exists_tendsto_convexHull_initial_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ z : ℕ → E, (∀ n, z n ∈ convexHull ℝ (u '' Set.Iic n)) ∧ Tendsto z atTop (𝓝 x) := by
  classical
  let C : ℕ → Set E := fun n => convexHull ℝ (u '' Set.Iic n)
  have hmono : Monotone C := fun m n hmn =>
    convexHull_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  have hsubset : convexHull ℝ (Set.range u) ⊆ ⋃ n, C n := by
    apply convexHull_min
    · rintro _ ⟨n, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, subset_convexHull ℝ _ ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
    · exact hmono.directed_le.convex_iUnion (fun {n} => convex_convexHull ℝ _)
  -- Each finite convex hull is compact, so choose a point nearest to the weak limit.
  have hmin (n : ℕ) : ∃ z ∈ C n, ∀ w ∈ C n, dist z x ≤ dist w x := by
    refine (((Set.finite_Iic n).image u).isCompact_convexHull ℝ).exists_isMinOn
      (f := fun w => dist w x) ?_ ?_
    · exact ⟨u 0, subset_convexHull ℝ _ ⟨0, Set.mem_Iic.mpr (Nat.zero_le n), rfl⟩⟩
    · exact (continuous_id.dist continuous_const).continuousOn
  choose z hz hzmin using hmin
  refine ⟨z, hz, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨y, hy, hyt⟩ := exists_tendsto_convexHull_tail_of_weakly_tendsto hweak
  obtain ⟨k, hk⟩ := (hyt.eventually (Metric.ball_mem_nhds x hε)).exists
  have hyk : y k ∈ convexHull ℝ (Set.range u) :=
    convexHull_mono (Set.image_subset_range _ _) (hy k)
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (hsubset hyk)
  exact ⟨N, fun n hn => lt_of_le_of_lt (hzmin n (y k) (hmono hn hN)) hk⟩

/-- **Weak lower semicontinuity from closed convex sublevel sets, along a filter.** If every
sublevel set `{v | Φ v ≤ c}` of `Φ` with values in a densely ordered complete linear order is
convex and norm closed, and `u_net` converges weakly to `x` along a filter `l`, then
`Φ x ≤ liminf Φ (u_net i)`. No boundedness of `Φ ∘ u_net` is needed. This is the single
separation argument behind all the weak lower semicontinuity results in the library. -/
theorem le_liminf_of_weakly_tendsto_of_convex_isClosed_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Type*} [CompleteLinearOrder β]
    [DenselyOrdered β] {Φ : E → β} (hconv : ∀ c, Convex ℝ {v | Φ v ≤ c})
    (hclosed : ∀ c, IsClosed {v | Φ v ≤ c}) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun i => f (u i)) l (𝓝 (f x))) :
    Φ x ≤ liminf (fun i => Φ (u i)) l := by
  by_contra! h_lt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between h_lt
  have hx_not_mem : x ∉ {v | Φ v ≤ c} := not_le_of_gt hc_lt
  obtain ⟨g, s, hg_below, hg_above⟩ :=
    geometric_hahn_banach_closed_point (hconv c) (hclosed c) hx_not_mem
  have h_ev_gt : ∀ᶠ i in l, s < g (u i) :=
    (hweak g).eventually (eventually_gt_nhds hg_above)
  have h_ev_le : ∀ᶠ i in l, c ≤ Φ (u i) := by
    filter_upwards [h_ev_gt] with i hi
    by_contra! h_le
    exact (hg_below (u i) h_le.le).not_gt hi
  exact hc_gt.not_ge (le_liminf_of_le (by isBoundedDefault) h_ev_le)

/-- **Convex lower semicontinuous functions are weakly lower semicontinuous, along a filter.**
Here `φ` takes values in `(-∞, +∞]`, and convexity means convexity of its real values on the set
where it's finite. -/
theorem le_liminf_of_weakly_tendsto_filter_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hbot : ∀ y, φ y ≠ ⊥)
    (hconv : ConvexOn ℝ {y | φ y < ⊤} (fun y => (φ y).toReal)) (hlsc : LowerSemicontinuous φ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun i => f (u i)) l (𝓝 (f x))) :
    φ x ≤ liminf (fun i => φ (u i)) l := by
  refine le_liminf_of_weakly_tendsto_of_convex_isClosed_sublevel (fun c => ?_)
    (fun c => ?_) hweak
  · by_cases hc : c = ⊤
    · simp only [hc, le_top, Set.ofPred_true]
      exact convex_univ
    by_cases hcb : c = ⊥
    · have : {v | φ v ≤ c} = ∅ := by
        ext v
        simp only [hcb, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_ne bot_le (hbot v).symm
      rw [this]
      exact convex_empty
    · lift c to ℝ using ⟨hc, hcb⟩
      have hS_eq : {v | φ v ≤ (c : EReal)} = {v ∈ {y | φ y < ⊤} | (φ v).toReal ≤ c} := by
        ext v
        constructor
        · intro hv
          exact ⟨lt_of_le_of_lt hv (EReal.coe_lt_top c),
            by simpa using EReal.toReal_le_toReal hv (hbot v) (EReal.coe_ne_top c)⟩
        · rintro ⟨hvt, hvr⟩
          change φ v ≤ (c : EReal)
          rw [← EReal.coe_toReal hvt.ne (hbot v)]
          exact EReal.coe_le_coe_iff.mpr hvr
      rw [hS_eq]
      exact hconv.convex_le c
  · exact hlsc.isClosed_preimage c

/-- **Convex lower semicontinuous functions are weakly sequentially lower semicontinuous.** Here
`φ` takes values in `(-∞, +∞]`, and convexity means convexity of its real values on the set where
it's finite. -/
theorem le_liminf_of_weakly_tendsto_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hbot : ∀ y, φ y ≠ ⊥)
    (hconv : ConvexOn ℝ {y | φ y < ⊤} (fun y => (φ y).toReal)) (hlsc : LowerSemicontinuous φ)
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    φ x ≤ liminf (fun n => φ (u n)) atTop :=
  le_liminf_of_weakly_tendsto_filter_of_convexOn hbot hconv hlsc hweak

end AnalysisBase.FunctionalAnalysis
