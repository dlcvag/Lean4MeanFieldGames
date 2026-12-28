/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Hitting times of processes with continuous paths

Mathlib proves that the hitting time `hittingAfter u s n` of a measurable set by an adapted
process is a stopping time when the index set is countable and well founded
(`MeasureTheory.Adapted.isStoppingTime_hittingAfter`). For the index `ℝ≥0` this file proves it
for a closed set and a process whose paths are all continuous. Then the set of times at which a
path is in `s` is closed, so the infimum is attained, and whether it is at most `i` can be read
from countably many times in `[n, i]`.

This is groundwork for the localization of the Itô integral on the class `W` (Øksendal,
Section 3.3): the hitting times of `{x | k ≤ |x|}` by a continuous version of the integral.

## Main results

* `AnalysisBase.Stochastic.hittingAfter_le_iff_of_continuous`
* `AnalysisBase.Stochastic.hittingAfter_mem_of_continuous`
* `AnalysisBase.Stochastic.isStoppingTime_hittingAfter_of_continuous`
* `AnalysisBase.Stochastic.abs_le_of_le_hittingAfter`
* `AnalysisBase.Stochastic.abs_stoppedProcess_hittingAfter_le`
-/

open MeasureTheory Set
open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} [PseudoMetricSpace β]

/-- For a process with continuous paths and a closed set `s`, the set of times after `n` at which
the path is in `s` contains its infimum, when it is nonempty. -/
private lemma csInf_mem_of_continuous {u : ℝ≥0 → Ω → β} {s : Set β} {n : ℝ≥0}
    (hc : ∀ ω, Continuous fun t ↦ u t ω) (hs : IsClosed s) {ω : Ω}
    (h : ∃ j, n ≤ j ∧ u j ω ∈ s) :
    sInf {i | n ≤ i ∧ u i ω ∈ s} ∈ {i | n ≤ i ∧ u i ω ∈ s} := by
  have hcl : IsClosed {i | n ≤ i ∧ u i ω ∈ s} := isClosed_Ici.inter (hs.preimage (hc ω))
  exact hcl.csInf_mem h ⟨n, fun _ h ↦ h.1⟩

omit [PseudoMetricSpace β] in
/-- If the hitting time of `s` after `n` is finite, the path is in `s` at some time after `n`. -/
private lemma exists_of_hittingAfter_ne_top {u : ℝ≥0 → Ω → β} {s : Set β} {n : ℝ≥0} {ω : Ω}
    (h : hittingAfter u s n ω ≠ ⊤) : ∃ j, n ≤ j ∧ u j ω ∈ s := by
  by_contra hne
  exact h (hittingAfter_eq_top_iff.2 fun j hj hjs ↦ hne ⟨j, hj, hjs⟩)

/-- For a process with continuous paths and a closed set `s`, the hitting time of `s` after `n` is
at most `i` exactly when the path is in `s` at some time of `[n, i]`. -/
theorem hittingAfter_le_iff_of_continuous {u : ℝ≥0 → Ω → β} {s : Set β} {n : ℝ≥0}
    (hc : ∀ ω, Continuous fun t ↦ u t ω) (hs : IsClosed s) {ω : Ω} {i : ℝ≥0} :
    hittingAfter u s n ω ≤ i ↔ ∃ j ∈ Icc n i, u j ω ∈ s := by
  constructor
  · intro h'
    have h_ex := exists_of_hittingAfter_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top h')
    have hmem := csInf_mem_of_continuous hc hs h_ex
    rw [hittingAfter, ite_eq_left h_ex] at h'
    exact ⟨_, ⟨hmem.1, mod_cast h'⟩, hmem.2⟩
  · rintro ⟨j, hj₁, hj₂⟩
    exact (hittingAfter_le_of_mem hj₁.1 hj₂).trans (mod_cast hj₁.2)

/-- For a process with continuous paths and a closed set `s`, the path is in `s` at its hitting
time of `s`, when that time is finite. -/
theorem hittingAfter_mem_of_continuous {u : ℝ≥0 → Ω → β} {s : Set β} {n : ℝ≥0}
    (hc : ∀ ω, Continuous fun t ↦ u t ω) (hs : IsClosed s) {ω : Ω}
    (h : hittingAfter u s n ω ≠ ⊤) :
    u (hittingAfter u s n ω).untopA ω ∈ s := by
  have h_ex := exists_of_hittingAfter_ne_top h
  rw [hittingAfter, ite_eq_left h_ex]
  exact (csInf_mem_of_continuous hc hs h_ex).2

/-- The hitting time of a closed set by an adapted process indexed by `ℝ≥0` whose paths are all
continuous is a stopping time. -/
theorem isStoppingTime_hittingAfter_of_continuous [MeasurableSpace β] [OpensMeasurableSpace β]
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → β} {s : Set β} (hu : Adapted ℱ u)
    (hc : ∀ ω, Continuous fun t ↦ u t ω) (hs : IsClosed s) (n : ℝ≥0) :
    IsStoppingTime ℱ (hittingAfter u s n) := by
  intro i
  obtain ⟨D, hDsub, hDc, hDd⟩ :=
    (isCompact_Icc : IsCompact (Icc n i)).exists_countable_dense_subset
  have hset : {ω | hittingAfter u s n ω ≤ i} =
      ⋂ m : ℕ, ⋃ q ∈ D, u q ⁻¹' Metric.thickening (1 / ((m : ℝ) + 1)) s := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_preimage, exists_prop, Set.mem_ofPred_eq]
    rw [hittingAfter_le_iff_of_continuous hc hs]
    constructor
    · rintro ⟨j, hj, hjs⟩ m
      have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨q, hqU, hqD⟩ := mem_closure_iff.1 (hDd hj) _
        (Metric.isOpen_thickening.preimage (hc ω)) (Metric.self_subset_thickening hδ s hjs)
      exact ⟨q, hqD, hqU⟩
    · intro h
      by_contra hne
      have hdisj : Disjoint ((fun t ↦ u t ω) '' Icc n i) s := by
        rw [Set.disjoint_left]
        rintro _ ⟨j, hj, rfl⟩ hjs
        exact hne ⟨j, hj, hjs⟩
      obtain ⟨δ, hδ, hδdisj⟩ := hdisj.exists_thickenings (isCompact_Icc.image (hc ω)) hs
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      obtain ⟨q, hqD, hq⟩ := h m
      exact Set.disjoint_left.1 hδdisj
        (Metric.self_subset_thickening hδ _ (mem_image_of_mem _ (hDsub hqD)))
        (Metric.thickening_mono hm.le s hq)
  rw [hset]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.biUnion hDc fun q hq ↦
    ℱ.mono (hDsub hq).2 _ (hu q Metric.isOpen_thickening.measurableSet)

/-- Up to the time when `|u|` first reaches `k`, a real path that is continuous stays bounded by
`k`, or by its starting value if that is larger. -/
theorem abs_le_of_le_hittingAfter {u : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t ↦ u t ω)
    {k : ℝ} {ω : Ω} {r : ℝ≥0} (hr : (r : WithTop ℝ≥0) ≤ hittingAfter u {x | k ≤ |x|} 0 ω) :
    |u r ω| ≤ max k |u 0 ω| := by
  rcases (zero_le : (0 : ℝ≥0) ≤ r).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact le_max_right _ _
  · refine le_max_of_le_left ?_
    have hcl : IsClosed {r' : ℝ≥0 | |u r' ω| ≤ k} :=
      isClosed_le (continuous_abs.comp (hc ω)) continuous_const
    have hsub : Ico 0 r ⊆ {r' : ℝ≥0 | |u r' ω| ≤ k} := fun r' hr' ↦ by
      have h : ¬ k ≤ |u r' ω| :=
        notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.2 hr'.2).trans_le hr) hr'.1
      exact (not_le.1 h).le
    have hmem : r ∈ closure (Ico 0 r) := by
      rw [closure_Ico hpos.ne]
      exact right_mem_Icc.2 hpos.le
    exact closure_minimal hsub hcl hmem

/-- A real process with continuous paths, stopped when `|u|` first reaches `k`, stays bounded by
`k`, or by its starting value if that is larger. -/
theorem abs_stoppedProcess_hittingAfter_le {u : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ u t ω) (k : ℝ) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess u (hittingAfter u {x | k ≤ |x|} 0) t ω| ≤ max k |u 0 ω| := by
  rcases le_total (t : WithTop ℝ≥0) (hittingAfter u {x | k ≤ |x|} 0 ω) with h | h
  · rw [stoppedProcess_eq_of_le h]
    exact abs_le_of_le_hittingAfter hc h
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [stoppedProcess_eq_of_ge h, ← hT]
    exact abs_le_of_le_hittingAfter hc hT.le

end AnalysisBase.Stochastic
