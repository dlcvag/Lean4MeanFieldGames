/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceLocal
import AnalysisBase.Domains.LipschitzBoundary

/-! # A smooth partition of unity along the boundary of a Lipschitz domain

For a bounded set `Ω` with Lipschitz boundary, finitely many Lipschitz charts fitting `Ω` cover
the boundary (`exists_finite_chart_cover`). A smooth partition of unity subordinate to the chart
balls (Mathlib's `SmoothPartitionOfUnity`), equal to one on a neighbourhood of `∂Ω`, splits a
field of bounded deformation into pieces supported in one chart each (Temam and Strang,
*Functions of bounded deformation* (1980), proof of Theorem 1.1).

* `exists_cutoff_of_compact`: a smooth cutoff equal to one on a compact set, with compact support
  in a given open set.
* `BoundaryCover Ω`: charts `c k` fitting `Ω` at `x₀ k`, smooth functions `χ k` with compact
  support in the chart balls adding up to `1` on an open neighbourhood `N` of `∂Ω`, and cutoffs
  `η k` equal to `1` on `tsupport (χ k)`, with compact support in the chart balls.
* `exists_boundaryCover`: such a cover exists.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff Manifold

namespace AnalysisBase.BoundedVariation

noncomputable section

section Cutoff

variable {d : ℕ}

/-- **A smooth cutoff.** For a compact set `K` inside an open set `U` there is a smooth function
with values in `[0, 1]`, equal to `1` on `K`, with compact support inside `U`. -/
theorem exists_cutoff_of_compact {K U : Set (E d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ η : E d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ x ∈ K, η x = 1) ∧ ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (show IsOpen (thickening δ K) from isOpen_thickening) hK.isClosed (self_subset_thickening hδ K)
  have hts : tsupport f ⊆ cthickening δ K := by
    rw [tsupport, hsupp]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨f, hf, ?_, hts.trans hδU, fun x hx => (hone x).1 hx, fun x => ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (by rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ K)
  · exact hrange (mem_range_self x)

end Cutoff

section Cover

variable {n : ℕ}

/-- A finite cover of the boundary of `Ω` by Lipschitz charts, with a smooth partition of unity
and cutoffs subordinate to the chart balls. -/
structure BoundaryCover (Ω : Set (E (n + 1))) where
  /-- The index type. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The centres of the chart balls. -/
  x₀ : ι → E (n + 1)
  /-- The charts. -/
  c : ι → LipschitzChart n
  /-- The partition of unity. -/
  χ : ι → E (n + 1) → ℝ
  /-- The cutoffs, equal to `1` on the supports of the partition. -/
  η : ι → E (n + 1) → ℝ
  /-- An open neighbourhood of the boundary on which the partition adds up to `1`. -/
  N : Set (E (n + 1))
  fits : ∀ k, (c k).Fits Ω (x₀ k)
  χ_smooth : ∀ k, ContDiff ℝ ∞ (χ k)
  χ_compact : ∀ k, HasCompactSupport (χ k)
  χ_sub : ∀ k, tsupport (χ k) ⊆ ball (x₀ k) (c k).radius
  χ_nonneg : ∀ k x, 0 ≤ χ k x
  χ_le_one : ∀ k x, χ k x ≤ 1
  η_smooth : ∀ k, ContDiff ℝ ∞ (η k)
  η_compact : ∀ k, HasCompactSupport (η k)
  η_sub : ∀ k, tsupport (η k) ⊆ ball (x₀ k) (c k).radius
  η_one : ∀ k, ∀ x ∈ tsupport (χ k), η k x = 1
  N_open : IsOpen N
  frontier_sub : frontier Ω ⊆ N
  sum_eq_one : ∀ x ∈ N, ∑ k ∈ (Finset.univ : Finset ι), χ k x = 1

attribute [instance] BoundaryCover.fintype

/-- **A smooth partition of unity along the boundary** of a bounded set with Lipschitz boundary. -/
theorem exists_boundaryCover {Ω : Set (E (n + 1))} (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) : Nonempty (BoundaryCover Ω) := by
  obtain ⟨t, c, K, hc, hcov⟩ := exists_finite_chart_cover hb hL
  have hF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  set U : t → Set (E (n + 1)) := fun k => ball ((k.1 : frontier Ω) : E (n + 1)) (c k.1).radius
    with hU
  have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_ball
  have hcover : frontier Ω ⊆ ⋃ k, U k := fun x hx => by
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨a, hat⟩, hxa⟩
  obtain ⟨δ, hδ, hδU⟩ := hF.exists_cthickening_subset_open (isOpen_iUnion hUo) hcover
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E (n + 1)))
    (show IsClosed (cthickening δ (frontier Ω)) from isClosed_cthickening) U hUo hδU
  have hsub : ∀ k, tsupport (f k) ⊆ U k := hf
  have hcpt : ∀ k, HasCompactSupport (f k) := fun k =>
    IsCompact.of_isClosed_subset (isCompact_closedBall (((k.1 : frontier Ω)) : E (n + 1))
      (c k.1).radius) isClosed_closure ((hsub k).trans ball_subset_closedBall)
  have hsm : ∀ k, ContDiff ℝ ∞ (f k) := fun k => contMDiff_iff_contDiff.1 (f k).contMDiff
  have hex : ∀ k, ∃ η : E (n + 1) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ U k ∧ (∀ x ∈ tsupport (f k), η x = 1) ∧ ∀ x, 0 ≤ η x ∧ η x ≤ 1 :=
    fun k => exists_cutoff_of_compact (hcpt k) (hUo k) (hsub k)
  choose η hη1 hη2 hη3 hη4 _ using hex
  have hsum : ∀ x ∈ thickening δ (frontier Ω), ∑ k, f k x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (thickening_subset_cthickening δ _ hx)
  refine ⟨{
    ι := t
    x₀ := fun k => ((k.1 : frontier Ω) : E (n + 1))
    c := fun k => c k.1
    χ := fun k => f k
    η := η
    N := thickening δ (frontier Ω)
    fits := fun k => (hc k.1 k.2).1
    χ_smooth := hsm
    χ_compact := hcpt
    χ_sub := hsub
    χ_nonneg := fun k x => f.nonneg k x
    χ_le_one := fun k x => by
      have h1 := f.sum_le_one x
      rw [finsum_eq_sum_of_fintype] at h1
      exact (Finset.single_le_sum (f := fun j => f j x) (fun j _ => f.nonneg j x)
        (Finset.mem_univ k)).trans h1
    η_smooth := hη1
    η_compact := hη2
    η_sub := hη3
    η_one := hη4
    N_open := isOpen_thickening
    frontier_sub := self_subset_thickening hδ _
    sum_eq_one := hsum }⟩

end Cover

end

end AnalysisBase.BoundedVariation
