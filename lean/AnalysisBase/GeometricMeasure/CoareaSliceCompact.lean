/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Slices of a compact set: Case 1 of Evans–Gariepy, Lemma 3.5

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.5, proof, Case 1 (printed pp. 129 to 130): for `A` compact and `f` continuous,
`y ↦ H^d(A ∩ f⁻¹{y})` is Borel measurable.

The book shows that the sets `U_i` of those `y` whose slice has a cover by finitely many open
sets of diameter at most `1/i` and `α(d) ∑ (diam C / 2)^d ≤ t + 1/i` are open, and that their
intersection is the sublevel set `{y | H^d(A ∩ f⁻¹{y}) ≤ t}`. Here `sliceCovers A f d r s` is the
set of `y` whose slice has a countable cover by open sets of diameter at most `r` with total cost
`< s`. It is open by compactness of the slice, and the sublevel set is `⋂ₖ sliceCovers` at the
radii `1/(k+1)` and the levels `t + 1/(k+1)`. Mathlib's `μH[d]` is used in place of the book's
normalised `H^d`, which differs from it by a constant factor.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric EMetric
open scoped ENNReal NNReal Topology

section Compact

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The cost `⨆ (T nonempty), diam(T)^d` of one piece in the definition of `μH[d]`. -/
noncomputable def pieceCost (d : ℝ) (T : Set X) : ℝ≥0∞ := ⨆ _ : T.Nonempty, ediam T ^ d

/-- The Hausdorff `r`-premeasure: the infimum of the total cost of the countable covers by sets of
diameter at most `r`. Then `μH[d] S = ⨆ r > 0, hausdorffPre d r S`. -/
noncomputable def hausdorffPre (d : ℝ) (r : ℝ≥0∞) (S : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r), ∑' n, pieceCost d (t n)

/-- The `y` whose slice `A ∩ f⁻¹{y}` has a countable cover by open sets of diameter at most `r`
and total cost below `s`. -/
def sliceCovers (A : Set X) (f : X → Y) (d : ℝ) (r s : ℝ≥0∞) : Set Y :=
  {y | ∃ O : ℕ → Set X, (∀ k, IsOpen (O k)) ∧ A ∩ f ⁻¹' {y} ⊆ ⋃ k, O k ∧
    (∀ k, ediam (O k) ≤ r) ∧ ∑' k, pieceCost d (O k) < s}

theorem isOpen_sliceCovers {A : Set X} (hA : IsCompact A) {f : X → Y} (hf : Continuous f)
    (d : ℝ) (r s : ℝ≥0∞) : IsOpen (sliceCovers A f d r s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨O, hO, hcov, hdiam, hsum⟩
  have hSc : IsCompact (A ∩ f ⁻¹' {y}) := hA.inter_right (isClosed_singleton.preimage hf)
  set U : ℕ → Set X := fun K => ⋃ k, ⋃ (_ : k < K), O k with hU
  have hUo : ∀ K, IsOpen (U K) := fun K => isOpen_iUnion fun k => isOpen_iUnion fun _ => hO k
  have hUm : Monotone U := fun K L hKL => iUnion_mono fun k => iUnion_mono' fun hk =>
    ⟨hk.trans_le hKL, subset_rfl⟩
  obtain ⟨K, hK⟩ := hSc.elim_directed_cover U hUo
    (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨k + 1, mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, hk⟩⟩)
    hUm.directed_le
  have hT : IsCompact (f '' (A \ U K)) := (hA.diff (hUo K)).image hf
  refine ⟨(f '' (A \ U K))ᶜ, ?_, hT.isClosed.isOpen_compl, ?_⟩
  · intro y' hy'
    refine ⟨O, hO, ?_, hdiam, hsum⟩
    intro x ⟨hxA, hxy⟩
    by_contra hx
    have hxU : x ∉ U K := fun h => hx (by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨_, hk⟩ := mem_iUnion.1 hk
      exact mem_iUnion.2 ⟨k, hk⟩)
    exact hy' ⟨x, ⟨hxA, hxU⟩, hxy⟩
  · rintro ⟨x, ⟨hxA, hxU⟩, hxy⟩
    exact hxU (hK ⟨hxA, hxy⟩)

theorem exists_thickening_cost {d : ℝ} (hd : 0 ≤ d) (T : Set X) {r' : ℝ≥0∞}
    (hT : ediam T < r') {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ η : ℝ≥0, 0 < η ∧ ediam (thickening (η : ℝ) T) ≤ r' ∧
      pieceCost d (thickening (η : ℝ) T) ≤ pieceCost d T + ε := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, ?_, ?_⟩ <;> simp [pieceCost]
  have he : ediam T ≠ ∞ := hT.ne_top
  have hlt : ediam T ^ d < ediam T ^ d + ε :=
    ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg hd he) hε
  have hg : Tendsto (fun η : ℝ≥0 => (ediam T + 2 * (η : ℝ≥0∞)) ^ d) (𝓝[>] 0)
      (𝓝 (ediam T ^ d)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun η : ℝ≥0 => (ediam T + 2 * (η : ℝ≥0∞)) ^ d :=
      (ENNReal.continuous_rpow_const (y := d)).comp
        (continuous_const.add
        ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_coe))
    simpa using hc.tendsto 0
  have hg2 : Tendsto (fun η : ℝ≥0 => ediam T + 2 * (η : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (ediam T)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun η : ℝ≥0 => ediam T + 2 * (η : ℝ≥0∞) :=
      continuous_const.add
        ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_coe)
    simpa using hc.tendsto 0
  obtain ⟨η, h1, h2, h3⟩ := ((hg.eventually (gt_mem_nhds hlt)).and
    ((hg2.eventually (gt_mem_nhds hT)).and self_mem_nhdsWithin)).exists
  refine ⟨η, h3, (ediam_thickening_le η).trans h2.le, ?_⟩
  have hne' : (thickening (η : ℝ) T).Nonempty := hne.mono
    (self_subset_thickening (by exact_mod_cast h3) T)
  unfold pieceCost
  rw [iSup_pos hne, iSup_pos hne']
  exact (ENNReal.rpow_le_rpow (ediam_thickening_le η) hd).trans h1.le

end Compact

section Measure

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem hausdorffMeasure_eq_iSup_pre [MeasurableSpace X] [BorelSpace X] (d : ℝ) (S : Set X) :
    (μH[d] : Measure X) S = ⨆ (r : ℝ≥0∞) (_ : 0 < r), hausdorffPre d r S :=
  hausdorffMeasure_apply d S

theorem hausdorffPre_anti (d : ℝ) (S : Set X) {r r' : ℝ≥0∞} (h : r ≤ r') :
    hausdorffPre d r' S ≤ hausdorffPre d r S :=
  le_iInf fun t => le_iInf fun h1 => le_iInf fun h2 =>
    iInf_le_of_le t (iInf_le_of_le h1 (iInf_le_of_le (fun n => (h2 n).trans h) le_rfl))

theorem hausdorffPre_le_hausdorffMeasure [MeasurableSpace X] [BorelSpace X] (d : ℝ)
    (S : Set X) {r : ℝ≥0∞} (hr : 0 < r) :
    hausdorffPre d r S ≤ (μH[d] : Measure X) S := by
  rw [hausdorffMeasure_eq_iSup_pre]
  exact le_iSup₂_of_le r hr le_rfl

omit [MetricSpace Y] in
theorem mem_sliceCovers_of_pre_lt {d : ℝ} (hd : 0 ≤ d) {A : Set X} {f : X → Y} {y : Y}
    {r r' s : ℝ≥0∞} (hr : r < r') (h : hausdorffPre d r (A ∩ f ⁻¹' {y}) < s) :
    y ∈ sliceCovers A f d r' s := by
  simp only [hausdorffPre, iInf_lt_iff] at h
  obtain ⟨t, hcov, hdiam, hsum⟩ := h
  have hcs : ∑' n, pieceCost d (t n) ≠ ⊤ := ne_top_of_lt hsum
  obtain ⟨ε', hε'pos, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (tsub_pos_of_lt hsum).ne' ℕ
  have hη : ∀ k, ∃ η : ℝ≥0, 0 < η ∧ ediam (thickening (η : ℝ) (t k)) ≤ r' ∧
      pieceCost d (thickening (η : ℝ) (t k)) ≤ pieceCost d (t k) + ε' k := fun k =>
    exists_thickening_cost hd (t k) ((hdiam k).trans_lt hr) (by exact_mod_cast (hε'pos k).ne')
  choose η hη0 hηd hηc using hη
  refine ⟨fun k => thickening (η k : ℝ) (t k), fun k => isOpen_thickening,
    hcov.trans (iUnion_mono fun k => self_subset_thickening (by exact_mod_cast hη0 k) _),
    hηd, ?_⟩
  calc ∑' k, pieceCost d (thickening (η k : ℝ) (t k))
      ≤ ∑' k, (pieceCost d (t k) + ε' k) := ENNReal.tsum_le_tsum hηc
    _ = ∑' k, pieceCost d (t k) + ∑' k, (ε' k : ℝ≥0∞) := ENNReal.tsum_add
    _ < ∑' k, pieceCost d (t k) + (s - ∑' k, pieceCost d (t k)) :=
        ENNReal.add_lt_add_left hcs hε'sum
    _ = s := add_tsub_cancel_of_le hsum.le

omit [MetricSpace Y] in
theorem pre_lt_of_mem_sliceCovers {d : ℝ} {A : Set X} {f : X → Y} {y : Y} {r s : ℝ≥0∞}
    (h : y ∈ sliceCovers A f d r s) : hausdorffPre d r (A ∩ f ⁻¹' {y}) < s := by
  obtain ⟨O, _, hcov, hdiam, hsum⟩ := h
  exact lt_of_le_of_lt (iInf_le_of_le O (iInf_le_of_le hcov (iInf_le_of_le hdiam le_rfl))) hsum

/-- The radii `1 / (k + 1)` used to describe a sublevel set of the slice measure. -/
noncomputable def sliceRadius (k : ℕ) : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹

theorem sliceRadius_ne_zero (k : ℕ) : sliceRadius k ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)

theorem sliceRadius_ne_top (k : ℕ) : sliceRadius k ≠ ⊤ :=
  ENNReal.inv_ne_top.2 (by simp)

omit [MetricSpace Y] in
theorem sliceCovers_iInter_eq [MeasurableSpace X] [BorelSpace X] {d : ℝ} (hd : 0 ≤ d)
    (A : Set X) (f : X → Y) {t : ℝ≥0∞}
    (ht : t ≠ ⊤) :
    {y | (μH[d] : Measure X) (A ∩ f ⁻¹' {y}) ≤ t} =
      ⋂ k : ℕ, sliceCovers A f d (sliceRadius k) (t + sliceRadius k) := by
  ext y
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro h k
    have hpos : 0 < sliceRadius k / 2 :=
      ENNReal.div_pos (sliceRadius_ne_zero k) (by norm_num)
    refine mem_sliceCovers_of_pre_lt hd (ENNReal.half_lt_self (sliceRadius_ne_zero k)
      (sliceRadius_ne_top k)) ?_
    exact ((hausdorffPre_le_hausdorffMeasure d _ hpos).trans h).trans_lt
      (ENNReal.lt_add_right ht (sliceRadius_ne_zero k))
  · intro h
    rw [hausdorffMeasure_eq_iSup_pre]
    refine iSup₂_le fun r hr => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hm : min r (ε : ℝ≥0∞) ≠ 0 := (lt_min hr (by exact_mod_cast hε)).ne'
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hm
    have hk : sliceRadius n ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (le_self_add)
    have h1 : sliceRadius n ≤ r := (hk.trans hn.le).trans (min_le_left _ _)
    have h2 : sliceRadius n ≤ ε := (hk.trans hn.le).trans (min_le_right _ _)
    calc hausdorffPre d r (A ∩ f ⁻¹' {y}) ≤ hausdorffPre d (sliceRadius n) (A ∩ f ⁻¹' {y}) :=
          hausdorffPre_anti d _ h1
      _ ≤ t + sliceRadius n := (pre_lt_of_mem_sliceCovers (h n)).le
      _ ≤ t + ε := by gcongr

/-- **Case 1 of Lemma 3.5** (Evans–Gariepy, p. 129): for `A` compact and `f` continuous, the slice
Hausdorff measure `y ↦ μH[d] (A ∩ f⁻¹{y})` is Borel measurable. -/
theorem measurable_hausdorffMeasure_inter_preimage_singleton_of_isCompact [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} (hd : 0 ≤ d) {A : Set X}
    (hA : IsCompact A) {f : X → Y}
    (hf : Continuous f) :
    Measurable fun y : Y => (μH[d] : Measure X) (A ∩ f ⁻¹' {y}) := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : t = ⊤
  · simp [ht]
  have := sliceCovers_iInter_eq hd A f ht
  have h' : (fun y : Y => (μH[d] : Measure X) (A ∩ f ⁻¹' {y})) ⁻¹' Iic t =
      ⋂ k : ℕ, sliceCovers A f d (sliceRadius k) (t + sliceRadius k) := this
  rw [h']
  exact MeasurableSet.iInter fun k => (isOpen_sliceCovers hA hf d _ _).measurableSet

end Measure


end AnalysisBase.GeometricMeasure
