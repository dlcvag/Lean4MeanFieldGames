/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FirstExitTimeBasic
import AnalysisBase.Stochastic.HittingTimeContinuous

/-! # First exit times: identities of paths

Øksendal, *Stochastic Differential Equations*, Section 7.2: the facts about the first exit time
`τ_H^a = inf {t > a ; w t ∉ H}` that hold for each path `w`.

**Proof.** Monotonicity is `sInf_le_sInf` on the sets of exit times. The shift identity is proved by
two inequalities: every exit time `t > a` gives the exit time `t - a` of the shifted path, and
conversely an exit time of the shifted path below `d - a` gives one of the path below `d`. The
indicator identity follows by cases on whether the shifted exit time is finite. Up to `τ_G` a
continuous path is the limit from the left of points of `G`, so it is in `closure G`; this gives
(7.2.7) and, with continuity at `a`, the frontier statement. For a path that starts in an open set
the exit time is Mathlib's hitting time of the closed complement, which is a stopping time for
continuous paths (`isStoppingTime_hittingAfter_of_continuous`).

## Main results

* `AnalysisBase.Stochastic.firstExitTime_mono`: a larger set is left later.
* `AnalysisBase.Stochastic.firstExitTime_eq_add`: `τ_H^a` is `a` plus the first exit time of the
  path after `a`.
* `AnalysisBase.Stochastic.indicator_firstExitTime_shift`: (7.2.6).
* `AnalysisBase.Stochastic.mem_closure_of_le_firstExitTime`: up to the first exit time from `G`, a
  continuous path is in the closure of `G`.
* `AnalysisBase.Stochastic.firstExitTime_eq_of_closure_subset`: `τ_H^a = τ_H` at `a = τ_G`, which is
  (7.2.7).
* `AnalysisBase.Stochastic.mem_frontier_of_firstExitTime_eq`: a path leaves `G` through `∂G`.
* `AnalysisBase.Stochastic.isStoppingTime_firstExitTime_of_isOpen`: Example 7.2.2, for an open
  set. -/

open MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- A path leaves a larger set later. -/
theorem firstExitTime_mono {E : Type*} {G H : Set E} (hGH : G ⊆ H) (a : ℝ≥0) (w : ℝ≥0 → E) :
    firstExitTime G a w ≤ firstExitTime H a w :=
  sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, fun h ↦ ht.2 (hGH h)⟩)

/-- The first exit time after `a` is `a` plus the first exit time of the path after `a`. -/
theorem firstExitTime_eq_add {E : Type*} (H : Set E) (w : ℝ≥0 → E) (a : ℝ≥0) :
    firstExitTime H a w = a + firstExitTime H 0 fun r ↦ w (a + r) := by
  refine le_antisymm ?_ ?_
  · induction h : (firstExitTime H 0 fun r ↦ w (a + r)) using WithTop.recTopCoe with
    | top => exact le_of_le_of_eq le_top (WithTop.add_top _).symm
    | coe c =>
      refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
      induction x using WithTop.recTopCoe with
      | top => exact le_top
      | coe d =>
        have hd : a + c < d := WithTop.coe_lt_coe.1 hx
        have hcd : (c : WithTop ℝ≥0) < ((d - a : ℝ≥0) : WithTop ℝ≥0) := by
          rw [WithTop.coe_lt_coe]
          exact lt_tsub_iff_left.2 hd
        rw [← h] at hcd
        obtain ⟨s, hs0, hsd, hs⟩ := firstExitTime_lt_coe_iff.1 hcd
        have has : a < a + s := lt_add_of_pos_right a hs0
        have hlt : a + s < d := by
          have := lt_tsub_iff_left.1 hsd
          exact this
        exact (firstExitTime_le has hs).trans (WithTop.coe_le_coe.2 hlt.le)
  · refine le_sInf ?_
    rintro _ ⟨t, ⟨hat, ht⟩, rfl⟩
    have h1 : (firstExitTime H 0 fun r ↦ w (a + r)) ≤ ((t - a : ℝ≥0) : WithTop ℝ≥0) := by
      refine firstExitTime_le (tsub_pos_of_lt hat) ?_
      simpa [add_tsub_cancel_of_le hat.le] using ht
    calc (a : WithTop ℝ≥0) + (firstExitTime H 0 fun r ↦ w (a + r))
        ≤ (a : WithTop ℝ≥0) + ((t - a : ℝ≥0) : WithTop ℝ≥0) := by gcongr
      _ = t := by
        rw [← WithTop.coe_add, add_tsub_cancel_of_le hat.le]

/-- **The shift and first exit times** (Øksendal, (7.2.6)): let `η(v) = g(v_{τ_H}) 1_{τ_H < ∞}` for
a path `v`. For the path `w` after the time `a`, `η` is `g(w_{τ_H^a}) 1_{τ_H^a < ∞}`, with
`τ_H^a = inf {t > a ; w_t ∉ H}`. At a path with `α(ω) = a < ∞` this is
`θ_α η = g(X_{τ_H^α}) 1_{τ_H^α < ∞}`. -/
theorem indicator_firstExitTime_shift {E : Type*} (H : Set E) (g : E → ℝ) (w : ℝ≥0 → E)
    (a : ℝ≥0) :
    {v | firstExitTime H 0 v ≠ ⊤}.indicator (fun v ↦ g (v (firstExitTime H 0 v).untopA))
        (fun r ↦ w (a + r)) =
      {v | firstExitTime H a v ≠ ⊤}.indicator (fun v ↦ g (v (firstExitTime H a v).untopA)) w := by
  have h := firstExitTime_eq_add H w a
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [h]
  induction hF : (firstExitTime H 0 fun r ↦ w (a + r)) using WithTop.recTopCoe with
  | top => rw [WithTop.add_top]; simp
  | coe c =>
    rw [← WithTop.coe_add]
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ite_true, WithTop.untopD_coe]

/-- Up to the first exit time from `G`, and at that time, a continuous path is in the closure of
`G`. Time `0` is left out: the path may start outside `closure G`. -/
theorem mem_closure_of_le_firstExitTime {E : Type*} [TopologicalSpace E] {G : Set E} {w : ℝ≥0 → E}
    (hw : Continuous w) {s : ℝ≥0} (hs : 0 < s) (h : (s : WithTop ℝ≥0) ≤ firstExitTime G 0 w) :
    w s ∈ closure G := by
  have hev : ∀ᶠ r in nhdsWithin s (Set.Iio s), w r ∈ G := by
    filter_upwards [Ioo_mem_nhdsLT hs] with r hr
    by_contra hG
    have := firstExitTime_le hr.1 hG
    exact absurd (lt_of_le_of_lt (h.trans this) (WithTop.coe_lt_coe.2 hr.2)) (lt_irrefl _)
  have : (nhdsWithin s (Set.Iio s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  exact mem_closure_of_tendsto (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- **The first exit time after `τ_G`** (Øksendal, (7.2.7)): if `closure G ⊆ H` and the path `w` is
continuous and leaves `G` at the time `τ_G = a < ∞`, then `τ_H^a = τ_H`: the first exit time from
`H` after `τ_G` is the first exit time from `H`. -/
theorem firstExitTime_eq_of_closure_subset {E : Type*} [TopologicalSpace E] {G H : Set E}
    (hGH : closure G ⊆ H) {w : ℝ≥0 → E} (hw : Continuous w) {a : ℝ≥0}
    (ha : firstExitTime G 0 w = a) : firstExitTime H a w = firstExitTime H 0 w := by
  unfold firstExitTime
  congr 2
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hat, ht⟩
    exact ⟨lt_of_le_of_lt zero_le hat, ht⟩
  · rintro ⟨h0t, ht⟩
    refine ⟨lt_of_not_ge fun hta ↦ ht ?_, ht⟩
    exact hGH (mem_closure_of_le_firstExitTime hw h0t (by rw [ha]; exact_mod_cast hta))

/-- **A path leaves `G` through `∂G`** (Øksendal, p. 123): a continuous path that starts in `G` is
in the boundary of `G` at the first exit time from `G`, if that time is finite. -/
theorem mem_frontier_of_firstExitTime_eq {E : Type*} [TopologicalSpace E] {G : Set E}
    {w : ℝ≥0 → E} (hw : Continuous w) (h0 : w 0 ∈ G) {a : ℝ≥0} (ha : firstExitTime G 0 w = a) :
    w a ∈ frontier G := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl | hne
    · exact subset_closure h0
    · exact mem_closure_of_le_firstExitTime hw (pos_iff_ne_zero.2 hne) ha.ge
  · intro hint
    have hopen : IsOpen (w ⁻¹' interior G) := isOpen_interior.preimage hw
    obtain ⟨d, had, hd⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hint) ⟨a + 1, by simp⟩
    have hlt : firstExitTime G 0 w < d := by rw [ha]; exact_mod_cast had
    obtain ⟨s, hs0, hsd, hs⟩ := firstExitTime_lt_coe_iff.1 hlt
    have has : a ≤ s := by
      have := firstExitTime_le hs0 hs
      rw [ha] at this
      exact_mod_cast this
    exact hs (interior_subset (hd ⟨has, hsd⟩))

/-- **The first exit time from an open set is a stopping time** (Øksendal, Example 7.2.2): if `X` is
adapted to `ℱ`, every path is continuous and every path starts in the open set `U`, then
`τ_U = inf {t > 0 ; X_t ∉ U}` is a stopping time for `ℱ`. -/
theorem isStoppingTime_firstExitTime_of_isOpen {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {U : Set E} (hU : IsOpen U) (hX0 : ∀ ω, X 0 ω ∈ U) :
    IsStoppingTime ℱ fun ω ↦ firstExitTime U 0 fun t ↦ X t ω := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hfun : (fun ω ↦ firstExitTime U 0 fun t ↦ X t ω) = hittingAfter X Uᶜ 0 := by
    funext ω
    have hS : {t : ℝ≥0 | 0 < t ∧ X t ω ∉ U} = {i | 0 ≤ i ∧ X i ω ∈ Uᶜ} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      refine ⟨fun h ↦ ⟨zero_le, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
      refine pos_iff_ne_zero.2 ?_
      rintro rfl
      exact h.2 (hX0 ω)
    unfold firstExitTime hittingAfter
    rw [hS]
    split_ifs with hex
    · obtain ⟨j, hj0, hj⟩ := hex
      have hne : Set.Nonempty {i : ℝ≥0 | 0 ≤ i ∧ X i ω ∈ Uᶜ} := ⟨j, hj0, hj⟩
      have hbd : BddBelow {i : ℝ≥0 | 0 ≤ i ∧ X i ω ∈ Uᶜ} := ⟨0, fun _ h ↦ h.1⟩
      exact (WithTop.coe_sInf' hne hbd).symm
    · have : {i : ℝ≥0 | 0 ≤ i ∧ X i ω ∈ Uᶜ} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hex ⟨i, h⟩
      rw [this]
      simp
  rw [hfun]
  exact isStoppingTime_hittingAfter_of_continuous hX hXc hU.isClosed_compl 0

end AnalysisBase.Stochastic
