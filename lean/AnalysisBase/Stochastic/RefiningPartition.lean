/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Partitions of `[0, t]` that refine a finite set of times

Groundwork for Øksendal's Theorem 4.1.2, the Itô formula. Its proof expands `g(t, X_t)` along
partitions of `[0, t]` whose mesh tends to `0` and which contain the end points of the intervals
of an elementary process, so that the process is constant on each cell. The `N`-th partition here
is the sorted union of the finite set (cut to `[0, t]`), the end points `0` and `t`, and the
uniform grid `i t / (N + 1)`; its mesh is at most `t / (N + 1)`.

## Main results

* `AnalysisBase.Stochastic.exists_partitions_refining`: for `t ≥ 0` and a finite set `F` of
  times, partitions `0 = τ_N 0 ≤ ⋯ ≤ τ_N (K N) = t` whose mesh tends to `0` and which contain
  every point of `F` in `[0, t]`.
-/

open Filter Topology
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The times of the `N`-th refining partition: `0`, `t`, the points of `F` in `[0, t]`, and the
uniform grid `i t / (N + 1)`, `i ≤ N + 1`. -/
private noncomputable def refiningSet (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) : Finset ℝ≥0 :=
  insert 0 (insert t (F.filter (· ≤ t) ∪
    (Finset.range (N + 2)).image fun i : ℕ ↦ (i : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)))

private lemma zero_mem_refiningSet (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    0 ∈ refiningSet t F N := by
  simp [refiningSet]

private lemma self_mem_refiningSet (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    t ∈ refiningSet t F N := by
  simp [refiningSet]

private lemma mem_refiningSet_of_mem {t : ℝ≥0} {F : Finset ℝ≥0} (N : ℕ) {a : ℝ≥0}
    (ha : a ∈ F) (hat : a ≤ t) : a ∈ refiningSet t F N := by
  simp [refiningSet, ha, hat]

private lemma grid_mem_refiningSet (t : ℝ≥0) (F : Finset ℝ≥0) {N i : ℕ} (hi : i < N + 2) :
    (i : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) ∈ refiningSet t F N := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)))

private lemma grid_le {t : ℝ≥0} {N i : ℕ} (hi : i ≤ N + 1) :
    (i : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) ≤ t := by
  have hN : (0 : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := by positivity
  rw [div_le_iff₀ hN, mul_comm t]
  gcongr

private lemma le_of_mem_refiningSet {t : ℝ≥0} {F : Finset ℝ≥0} {N : ℕ} {a : ℝ≥0}
    (ha : a ∈ refiningSet t F N) : a ≤ t := by
  simp only [refiningSet, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | rfl | ⟨-, h⟩ | ⟨i, hi, rfl⟩
  · exact zero_le
  · exact le_rfl
  · exact h
  · exact grid_le (by omega)

private lemma card_refiningSet_pos (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    0 < (refiningSet t F N).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_refiningSet t F N⟩

/-- The `N`-th refining partition, as a monotone sequence that stays at `t` from its last index
`(refiningSet t F N).card - 1` on. -/
private noncomputable def refiningSeq (t : ℝ≥0) (F : Finset ℝ≥0) (N j : ℕ) : ℝ≥0 :=
  (refiningSet t F N).orderEmbOfFin rfl
    ⟨min j ((refiningSet t F N).card - 1), by
      have := card_refiningSet_pos t F N
      omega⟩

private lemma monotone_refiningSeq (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    Monotone (refiningSeq t F N) := by
  intro i j hij
  exact ((refiningSet t F N).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))

private lemma refiningSeq_mem (t : ℝ≥0) (F : Finset ℝ≥0) (N j : ℕ) :
    refiningSeq t F N j ∈ refiningSet t F N :=
  Finset.orderEmbOfFin_mem _ rfl _

private lemma exists_refiningSeq_eq {t : ℝ≥0} {F : Finset ℝ≥0} {N : ℕ} {a : ℝ≥0}
    (ha : a ∈ refiningSet t F N) :
    ∃ i ≤ (refiningSet t F N).card - 1, refiningSeq t F N i = a := by
  rw [← Finset.mem_coe, ← (refiningSet t F N).range_orderEmbOfFin rfl] at ha
  obtain ⟨i, rfl⟩ := ha
  have hi := i.isLt
  refine ⟨i, by omega, ?_⟩
  exact congrArg _ (Fin.ext (by simp only; omega))

private lemma refiningSeq_zero (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    refiningSeq t F N 0 = 0 := by
  have hk := card_refiningSet_pos t F N
  have h0 : refiningSeq t F N 0 = (refiningSet t F N).orderEmbOfFin rfl ⟨0, hk⟩ :=
    congrArg _ (Fin.ext (by simp))
  rw [h0, Finset.orderEmbOfFin_zero rfl hk]
  exact le_antisymm (Finset.min'_le _ _ (zero_mem_refiningSet t F N)) zero_le

private lemma refiningSeq_last (t : ℝ≥0) (F : Finset ℝ≥0) (N : ℕ) :
    refiningSeq t F N ((refiningSet t F N).card - 1) = t := by
  have hk := card_refiningSet_pos t F N
  have h1 : refiningSeq t F N ((refiningSet t F N).card - 1) =
      (refiningSet t F N).orderEmbOfFin rfl
        ⟨(refiningSet t F N).card - 1, Nat.sub_lt hk (Nat.succ_pos 0)⟩ :=
    congrArg _ (Fin.ext (by simp))
  rw [h1, Finset.orderEmbOfFin_last rfl hk]
  exact le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ le_of_mem_refiningSet hy)
    (Finset.le_max' _ _ (self_mem_refiningSet t F N))

/-- The next time of the partition after `τ_j` is at most any later point of the set. -/
private lemma refiningSeq_succ_le {t : ℝ≥0} {F : Finset ℝ≥0} {N j : ℕ} {a : ℝ≥0}
    (ha : a ∈ refiningSet t F N) (hja : refiningSeq t F N j < a) :
    refiningSeq t F N (j + 1) ≤ a := by
  obtain ⟨k, -, rfl⟩ := exists_refiningSeq_eq ha
  have hjk : j < k := by
    by_contra h
    exact absurd (monotone_refiningSeq t F N (not_lt.mp h)) (not_le.mpr hja)
  exact monotone_refiningSeq t F N hjk

/-- Consecutive times of the `N`-th partition are at most `t / (N + 1)` apart. -/
private lemma refiningSeq_succ_le_add (t : ℝ≥0) (F : Finset ℝ≥0) (N j : ℕ) :
    refiningSeq t F N (j + 1) ≤ refiningSeq t F N j + t / ((N + 1 : ℕ) : ℝ≥0) := by
  set a := refiningSeq t F N j with ha_def
  set h := t / ((N + 1 : ℕ) : ℝ≥0) with hh
  rcases le_or_gt t (a + h) with hat | hat
  · exact (le_of_mem_refiningSet (refiningSeq_mem t F N (j + 1))).trans hat
  have hex : ∃ i : ℕ, a < (i : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) := by
    refine ⟨N + 1, ?_⟩
    have hN : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ t hN]
    exact lt_of_le_of_lt le_self_add hat
  classical
  set i₀ := Nat.find hex with hi₀
  have hlt : a < (i₀ : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) := Nat.find_spec hex
  have hi₀0 : i₀ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul, zero_div] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi₀0
  have hkle : (k : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) ≤ a := by
    have hmin := Nat.find_min hex (show k < i₀ by omega)
    exact not_lt.mp hmin
  have hsplit : (i₀ : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) =
      (k : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) + h := by
    rw [hk, hh, Nat.cast_succ, add_mul, one_mul, add_div]
  have hupper : (i₀ : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) ≤ a + h := by
    rw [hsplit]
    exact add_le_add hkle le_rfl
  have hi₀N : i₀ < N + 2 := by
    by_contra hge'
    have hge : N + 2 ≤ i₀ := not_lt.mp hge'
    have hN : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    have : t ≤ (i₀ : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0) := by
      rw [le_div_iff₀ (by positivity), mul_comm t]
      gcongr
      exact_mod_cast (show N + 1 ≤ i₀ by omega)
    exact absurd (this.trans hupper) (not_le.mpr hat)
  exact (refiningSeq_succ_le (grid_mem_refiningSet t F hi₀N) hlt).trans hupper

/-- **Partitions of `[0, t]` refining a finite set**: for `t ≥ 0` and a finite set `F` of times
there are partitions `0 = τ_N 0 ≤ τ_N 1 ≤ ⋯ ≤ τ_N (K N) = t` whose mesh tends to `0` and which
contain every point of `F` in `[0, t]`. -/
theorem exists_partitions_refining (t : ℝ≥0) (F : Finset ℝ≥0) :
    ∃ (K : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0), (∀ N, Monotone (τ N)) ∧ (∀ N, τ N 0 = 0) ∧
      (∀ N, τ N (K N) = t) ∧
      Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0) ∧
      ∀ N, ∀ a ∈ F, a ≤ t → ∃ j ≤ K N, τ N j = a := by
  refine ⟨fun N ↦ (refiningSet t F N).card - 1, refiningSeq t F, monotone_refiningSeq t F,
    refiningSeq_zero t F, refiningSeq_last t F, ?_, ?_⟩
  · have hlim : Tendsto (fun N : ℕ ↦ t / ((N + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun N ↦ Finset.sup_le fun j _ ↦ ?_
    rw [tsub_le_iff_left]
    exact refiningSeq_succ_le_add t F N j
  · intro N a ha hat
    exact exists_refiningSeq_eq (mem_refiningSet_of_mem N ha hat)

end AnalysisBase.Stochastic
