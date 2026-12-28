/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBoundaryStrip

/-! # Uniform smallness of bounded deformation fields near the boundary

Step 4 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, globalisation.

* `bd_boundary_strip`: for a bounded open set `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary and `ε > 0`
  there is `η > 0` such that `∫_{Ω ∩ {dist(·, ∂Ω) < η}} |u| ≤ ε ‖u‖_{BD(Ω)}` for every
  `u ∈ BD(Ω)`. Finitely many charts, with balls of one eighth of the chart radius, cover the
  compact frontier; a point of `Ω` within `η` of the frontier lies in the strip `{0 < h < Λ η}`
  of one of them, and `strip_norm_le_sqrt` bounds the mass there by `K √(Λ η) ‖u‖_{BD}`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

theorem toReal_bdNorm {d : ℕ} {Ω : Set (E d)} {u : E d → E d} (hu : MemBD Ω u) :
    (bdNorm Ω u).toReal = (∫ x in Ω, ‖u x‖) + (deformationVariation Ω u).toReal := by
  have e : eLpNorm u 1 (volume.restrict Ω) = ENNReal.ofReal (∫ x in Ω, ‖u x‖) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm hu.1]
    all_goals exact hu.1.aestronglyMeasurable
  unfold bdNorm
  rw [ENNReal.toReal_add (by rw [e]; exact ENNReal.ofReal_ne_top) hu.2.ne, e,
    ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]

/-- **Uniform smallness of the mass near the boundary.** -/
theorem bd_boundary_strip {n : ℕ} {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      ∫ x in Ω ∩ {x | Metric.infDist x (frontier Ω) < η}, ‖u x‖ ≤
        ε * (bdNorm Ω u).toReal := by
  by_cases hne : (frontier Ω).Nonempty
  swap
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have hcl : IsClopen Ω := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
    rcases isClopen_iff.1 hcl with h | h
    · simp only [h, Set.empty_inter, Measure.restrict_empty, integral_zero_measure]
      exact mul_nonneg hε.le ENNReal.toReal_nonneg
    · exact absurd (h ▸ hb) (NormedSpace.unbounded_univ ℝ (E (n + 1)))
  choose r h Λ κ C ξ hr hh hΛ hκ hC hlip hchart hξ hdir hspan using
    fun z : frontier Ω => exists_strip_chart hL z.2
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun z : frontier Ω => ball (z : E (n + 1)) (r z / 8)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by linarith [hr ⟨y, hy⟩])⟩)
  set K : frontier Ω → ℝ := fun z => C z * (n + 1) * (1 / κ z + 2) with hK
  set g : ℝ → ℝ := fun η => ∑ z ∈ t, K z * Real.sqrt (Λ z * η) with hg
  have hgc : Continuous g := continuous_finsetSum _ fun z _ =>
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have hg0 : Tendsto g (𝓝 0) (𝓝 0) := by
    have := hgc.tendsto 0
    simpa [hg] using this
  have E1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), g η < ε :=
    (hg0.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  have E2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z ∈ t, η ≤ r z / 8 ∧ Λ z * η ≤ (r z / 4) ^ 2 := by
    refine (Filter.eventually_all_finset t).2 fun z _ => ?_
    have a1 : ∀ᶠ η in 𝓝 (0 : ℝ), η < r z / 8 := Iio_mem_nhds (by linarith [hr z])
    have a2 : ∀ᶠ η in 𝓝 (0 : ℝ), Λ z * η < (r z / 4) ^ 2 := by
      have : Tendsto (fun η : ℝ => Λ z * η) (𝓝 0) (𝓝 (Λ z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by have := hr z; positivity))
    exact ((a1.and a2).filter_mono nhdsWithin_le_nhds).mono fun η h => ⟨h.1.le, h.2.le⟩
  obtain ⟨η, hη1, hη2, hη3⟩ := (E1.and (E2.and self_mem_nhdsWithin)).exists
  refine ⟨η, hη3, fun u hu => ?_⟩
  rw [toReal_bdNorm hu]
  set L : ℝ := ∫ x in Ω, ‖u x‖ with hLdef
  set V : ℝ := (deformationVariation Ω u).toReal with hVdef
  set A : frontier Ω → Set (E (n + 1)) := fun z =>
    ball (z : E (n + 1)) (r z / 4) ∩ {y | 0 < h z y ∧ h z y < Λ z * η} with hA
  have hAo : ∀ z, IsOpen (A z) := fun z => isOpen_ball.inter
    ((isOpen_lt continuous_const (hh z)).inter (isOpen_lt (hh z) continuous_const))
  have hAΩ : ∀ z, A z ⊆ Ω := fun z y hy =>
    (hchart z y (ball_subset_ball (by linarith [hr z]) hy.1)).2 hy.2.1
  -- the covering
  have hSA : Ω ∩ {x | Metric.infDist x (frontier Ω) < η} ⊆ ⋃ z ∈ t, A z := by
    rintro p ⟨hpΩ, hp⟩
    obtain ⟨q, hq, hpq⟩ := (Metric.infDist_lt_iff hne).1 hp
    obtain ⟨z, hzt, hqz⟩ := mem_iUnion₂.1 (ht hq)
    refine mem_iUnion₂.2 ⟨z, hzt, ?_, ?_, ?_⟩
    · rw [mem_ball] at hqz ⊢
      have := (hη2 z hzt).1
      calc dist p z ≤ dist p q + dist q z := dist_triangle _ _ _
        _ < r z / 4 := by linarith
    · have hz : p ∈ ball (z : E (n + 1)) (r z) := by
        rw [mem_ball] at hqz ⊢
        have := (hη2 z hzt).1
        calc dist p z ≤ dist p q + dist q z := dist_triangle _ _ _
          _ < r z := by linarith [hr z]
      exact (hchart z p hz).1 hpΩ
    · have hqΩ : q ∉ Ω := by
        rw [hΩ.frontier_eq] at hq; exact hq.2
      have hqb : q ∈ ball (z : E (n + 1)) (r z) := by
        rw [mem_ball] at hqz ⊢; linarith [hr z]
      have hq0 : h z q ≤ 0 := not_lt.1 fun hpos => hqΩ ((hchart z q hqb).2 hpos)
      have := hlip z p q
      rw [← dist_eq_norm] at this
      nlinarith [hΛ z]
  -- the bound for each chart
  have hone : ∀ z ∈ t, ∫ x in A z, ‖u x‖ ≤ K z * Real.sqrt (Λ z * η) * (L + V) := by
    intro z hzt
    have hδ : 0 < Λ z * η := mul_pos (hΛ z) hη3
    have hsr : 4 * Real.sqrt (Λ z * η) ≤ r z := by
      have : Real.sqrt (Λ z * η) ≤ r z / 4 := by
        rw [Real.sqrt_le_left (by linarith [hr z])]; exact (hη2 z hzt).2
      linarith
    have := strip_norm_le_sqrt hΩ hu.1 hu.2 (hh z) (hchart z) (hξ z) (hκ z) (hdir z)
      (hC z).le (hspan z) hδ hsr
    simpa [hK, Fintype.card_option, mul_assoc] using this
  calc ∫ x in Ω ∩ {x | Metric.infDist x (frontier Ω) < η}, ‖u x‖
      ≤ ∑ z ∈ t, ∫ x in A z, ‖u x‖ := by
        refine setIntegral_le_sum_of_subset (fun x => norm_nonneg _)
          (hΩ.measurableSet.inter (isOpen_lt (continuous_infDist_pt _) continuous_const
            |>.measurableSet)) t (fun z => (hAo z).measurableSet) hSA ?_
        intro z _
        exact hu.1.norm.mono_measure (Measure.restrict_mono (hAΩ z) le_rfl)
    _ ≤ ∑ z ∈ t, K z * Real.sqrt (Λ z * η) * (L + V) := Finset.sum_le_sum hone
    _ = g η * (L + V) := by rw [hg, Finset.sum_mul]
    _ ≤ ε * (L + V) := by
        have : 0 ≤ L + V := add_nonneg (integral_nonneg fun x => norm_nonneg _)
          ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_right hη1.le this

end AnalysisBase.BoundedVariation
