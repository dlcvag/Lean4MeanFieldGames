/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.HausdorffBasics

/-!
# Density theorems for Hausdorff measure

This module proves the upper density theorems for `s`-dimensional Hausdorff measure on `ℝⁿ`,
following Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (`evansgariepy2015`), Section 2.3, printed pp. 92–96:

* `AnalysisBase.GeometricMeasure.hausdorffDensity_eq_zero_ae_compl` (**Theorem 2.6**, p. 92):
  if `E ⊆ ℝⁿ` is `μH[s]`-measurable with `μH[s] E < ∞` and `s > 0`, then the `s`-dimensional
  Hausdorff density of `E` vanishes at `μH[s]`-almost every `x ∈ Eᶜ`.
* `AnalysisBase.GeometricMeasure.hausdorffUpperDensity_bounds_ae` (**Theorem 2.7**, p. 93):
  if `E ⊆ ℝⁿ` is `μH[s]`-measurable with `μH[s] E < ∞` and `s > 0`, then at `μH[s]`-almost every
  `x ∈ E`, the `s`-dimensional upper Hausdorff density of `E` lies in `[2⁻ˢ, 1]`.

Normalization: Mathlib's `MeasureTheory.Measure.hausdorffMeasure s` (`μH[s]`) uses the gauge
`Metric.ediam C ^ s`, whereas Evans–Gariepy's `H^s` uses `α(s) (diam C / 2)^s` with
`α(s) = √π^s / Γ(s / 2 + 1)`. Thus the normalized measure is `(α(s) / 2^s) • μH[s]`, and the
book's density ratio `H^s(B(x, r) ∩ E) / (α(s) r^s)` is written explicitly with `α(s)` in the
public theorems (and cancels `α(s)` internally to `μH[s](B(x, r) ∩ E) / (2 r)^s`).
-/

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal

namespace AnalysisBase.GeometricMeasure

section Helpers

/-- The `δ`-approximating unnormalized `s`-dimensional Hausdorff content. -/
private noncomputable def hContent {X : Type*} [EMetricSpace X] (s : ℝ) (δ : ℝ≥0∞) (A : Set X) :
    ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ k, t k) (_ : ∀ k, Metric.ediam (t k) ≤ δ),
    ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s

private lemma hContent_mono {X : Type*} [EMetricSpace X] {s : ℝ} {δ : ℝ≥0∞} {A B : Set X}
    (hAB : A ⊆ B) : hContent s δ A ≤ hContent s δ B :=
  le_iInf fun t => le_iInf fun ht => le_iInf fun hδ =>
    iInf₂_le_of_le t (hAB.trans ht) (iInf_le_of_le hδ le_rfl)

private lemma hContent_le_hausdorffMeasure {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} {δ : ℝ≥0∞} (hδ : 0 < δ) (A : Set X) :
    hContent s δ A ≤ μH[s] A := by
  rw [hausdorffMeasure_apply]
  exact le_iSup₂_of_le δ hδ le_rfl

private lemma hausdorffMeasure_eq_iSup_hContent {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : ℝ) (A : Set X) :
    μH[s] A = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), hContent s δ A :=
  hausdorffMeasure_apply s A

private lemma hContent_iUnion_le {X : Type*} [EMetricSpace X] {s : ℝ} {δ : ℝ≥0∞}
    (f : ℕ → Set X) :
    hContent s δ (⋃ k, f k) ≤ ∑' k, hContent s δ (f k) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hterm_ne : ∀ k, hContent s δ (f k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum (f := fun j => hContent s δ (f j)) k)
  have hchoose : ∀ k : ℕ, ∃ t : ℕ → Set X, f k ⊆ ⋃ j, t j ∧
      (∀ j, Metric.ediam (t j) ≤ δ) ∧
      (∑' j, ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ s) ≤
        hContent s δ (f k) + (ε : ℝ≥0∞) / 2 ^ (k + 1) := by
    intro k
    have hpos : 0 < (ε : ℝ≥0∞) / 2 ^ (k + 1) :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne')
        (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have hlt : hContent s δ (f k) < hContent s δ (f k) + (ε : ℝ≥0∞) / 2 ^ (k + 1) :=
      ENNReal.lt_add_right (hterm_ne k) hpos.ne'
    rcases (by simpa only [hContent, iInf_lt_iff, exists_prop] using hlt) with ⟨t, ht, hδt, hs⟩
    exact ⟨t, ht, hδt, hs.le⟩
  choose t ht_cov ht_diam ht_sum using hchoose
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let g : ℕ → Set X := fun m => t (e m).1 (e m).2
  have hg_cov : (⋃ k, f k) ⊆ ⋃ m, g m := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    rcases mem_iUnion.mp (ht_cov k hxk) with ⟨j, hxj⟩
    exact mem_iUnion.mpr ⟨e.symm (k, j), by simpa [g] using hxj⟩
  have hg_diam : ∀ m, Metric.ediam (g m) ≤ δ := fun m => ht_diam (e m).1 (e m).2
  calc hContent s δ (⋃ k, f k)
      ≤ ∑' m, ⨆ _ : (g m).Nonempty, Metric.ediam (g m) ^ s :=
        iInf₂_le_of_le g hg_cov (iInf_le_of_le hg_diam le_rfl)
    _ = ∑' p : ℕ × ℕ, ⨆ _ : (t p.1 p.2).Nonempty, Metric.ediam (t p.1 p.2) ^ s :=
        e.tsum_eq (fun p : ℕ × ℕ => ⨆ _ : (t p.1 p.2).Nonempty, Metric.ediam (t p.1 p.2) ^ s)
    _ = ∑' k, ∑' j, ⨆ _ : (t k j).Nonempty, Metric.ediam (t k j) ^ s :=
        ENNReal.tsum_prod'
    _ ≤ ∑' k, (hContent s δ (f k) + (ε : ℝ≥0∞) / 2 ^ (k + 1)) :=
        ENNReal.tsum_le_tsum ht_sum
    _ = (∑' k, hContent s δ (f k)) + ∑' k, (ε : ℝ≥0∞) / 2 ^ (k + 1) :=
        ENNReal.tsum_add
    _ = (∑' k, hContent s δ (f k)) + (ε : ℝ≥0∞) := by
        congr 1
        simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
        have hgeom : ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = 1 := by
          have h1 : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
            intro k
            rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ENNReal.inv_pow]
          simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
            refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
            simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
          rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        rw [hgeom, mul_one]

private lemma hContent_le_tsum_of_countable_cover {X : Type*} [EMetricSpace X] {s : ℝ}
    {δ : ℝ≥0∞} {ι : Type*} [Countable ι] {A : Set X} (C : ι → Set X)
    (hcov : A ⊆ ⋃ i, C i) (hdiam : ∀ i, Metric.ediam (C i) ≤ δ) :
    hContent s δ A ≤ ∑' i, Metric.ediam (C i) ^ s := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let g : ℕ → Set X := fun k => if ∀ j < k, f j ≠ f k then C (f k) else ∅
    have hg_cov : A ⊆ ⋃ k, g k := by
      intro x hx
      rcases mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
      have hex : ∃ k, f k = i := hf i
      let k₀ := Nat.find hex
      have hk₀ : f k₀ = i := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨k₀, ?_⟩
      have hmin : ∀ j < k₀, f j ≠ f k₀ := fun j hj hEq =>
        Nat.find_min hex hj (hEq.trans hk₀)
      dsimp only [g]
      split_ifs
      rwa [hk₀]
    have hg_diam : ∀ k, Metric.ediam (g k) ≤ δ := by
      intro k
      dsimp only [g]
      split_ifs
      · exact hdiam (f k)
      · simp
    calc hContent s δ A
        ≤ ∑' k, ⨆ _ : (g k).Nonempty, Metric.ediam (g k) ^ s :=
          iInf₂_le_of_le g hg_cov (iInf_le_of_le hg_diam le_rfl)
      _ ≤ ∑' i : ι, Metric.ediam (C i) ^ s := by
          have hinj : Function.Injective
              (fun k : {k : ℕ // ∀ j < k, f j ≠ f k} => f k.1) := by
            intro a b hab
            apply Subtype.ext
            by_contra hne_ab
            rcases lt_or_gt_of_ne hne_ab with hlt | hgt
            · exact b.2 a.1 hlt hab
            · exact a.2 b.1 hgt hab.symm
          have hsupp : Function.support (fun k => ⨆ _ : (g k).Nonempty, Metric.ediam (g k) ^ s) ⊆
              {k : ℕ | ∀ j < k, f j ≠ f k} := by
            intro k hk
            by_contra hnot
            have hgk : g k = ∅ := by
              dsimp only [g]
              split_ifs with h
              · exact (hnot h).elim
              · rfl
            exact hk (by simp [hgk])
          have htsum_eq :
              (∑' k, ⨆ _ : (g k).Nonempty, Metric.ediam (g k) ^ s) =
                ∑' k : {k : ℕ // ∀ j < k, f j ≠ f k},
                  ⨆ _ : (C (f k.1)).Nonempty, Metric.ediam (C (f k.1)) ^ s := by
            rw [← tsum_subtype_eq_of_support_subset hsupp]
            refine tsum_congr fun k => ?_
            have hgk : g k.1 = C (f k.1) := by
              dsimp only [g]
              split_ifs with h
              · rfl
              · exact (h k.2).elim
            rw [hgk]
          rw [htsum_eq]
          calc ∑' k : {k : ℕ // ∀ j < k, f j ≠ f k},
                ⨆ _ : (C (f k.1)).Nonempty, Metric.ediam (C (f k.1)) ^ s
              ≤ ∑' k : {k : ℕ // ∀ j < k, f j ≠ f k}, Metric.ediam (C (f k.1)) ^ s :=
                ENNReal.tsum_le_tsum fun k => ciSup_le' fun _ => le_rfl
            _ ≤ ∑' i : ι, Metric.ediam (C i) ^ s :=
                ENNReal.tsum_comp_le_tsum_of_injective hinj (fun i => Metric.ediam (C i) ^ s)
  · have hA : A = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      rcases mem_iUnion.mp (hcov hx) with ⟨i, _⟩
      exact hne ⟨i⟩
    rw [hA]
    refine le_trans (iInf₂_le_of_le (fun _ => ∅) (by simp) (iInf_le_of_le (by simp) le_rfl)) ?_
    simp

private lemma hContent_union_le {X : Type*} [EMetricSpace X] {s : ℝ} {δ : ℝ≥0∞} (A B : Set X) :
    hContent s δ (A ∪ B) ≤ hContent s δ A + hContent s δ B := by
  let f : ℕ → Set X := fun k => match k with | 0 => A | 1 => B | _ => ∅
  have hcov : A ∪ B ⊆ ⋃ k, f k := by
    intro x hx
    rcases hx with hxA | hxB
    · exact mem_iUnion.mpr ⟨0, hxA⟩
    · exact mem_iUnion.mpr ⟨1, hxB⟩
  calc hContent s δ (A ∪ B)
      ≤ hContent s δ (⋃ k, f k) := hContent_mono hcov
    _ ≤ ∑' k, hContent s δ (f k) := hContent_iUnion_le f
    _ = hContent s δ A + hContent s δ B := by
        rw [tsum_eq_sum (s := {0, 1})]
        · simp [f]
        · intro k hk
          have hk0 : k ≠ 0 := fun h => hk (by simp [h])
          have hk1 : k ≠ 1 := fun h => hk (by simp [h])
          have hfk : f k = ∅ := by
            cases k with
            | zero => contradiction
            | succ m => cases m with | zero => contradiction | succ _ => rfl
          rw [hfk]
          exact le_antisymm
            (iInf₂_le_of_le (fun _ => ∅) (by simp) (iInf_le_of_le (by simp) (by simp))) bot_le

private lemma exists_finset_tsum_compl_le {ι : Type*} {φ : ι → ℝ≥0∞}
    (hfin : ∑' i, φ i ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ v : Finset ι, (∑' i : {i : ι // i ∉ v}, φ i.1) ≤ η := by
  classical
  by_cases hzero : (∑' i, φ i) = 0
  · refine ⟨∅, ?_⟩
    have hle0 : (∑' i : {i : ι // i ∉ (∅ : Finset ι)}, φ i.1) ≤ 0 := by
      rw [← hzero]
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective φ
    exact hle0.trans bot_le
  · have hS_pos : 0 < ∑' i, φ i := pos_iff_ne_zero.mpr hzero
    have hlt : (∑' i, φ i) - η < ⨆ v : Finset ι, ∑ i ∈ v, φ i := by
      rw [← ENNReal.tsum_eq_iSup_sum]
      exact ENNReal.sub_lt_self hfin hS_pos.ne' hη.ne'
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp hlt
    refine ⟨v, ?_⟩
    have hfin_v : (∑ i ∈ v, φ i) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (ENNReal.sum_le_tsum v)
    have hle_add : (∑' i, φ i) ≤ (∑ i ∈ v, φ i) + η := tsub_le_iff_right.mp hv.le
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun w => ?_
    let w' : Finset ι := w.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint v w' := by
      rw [Finset.disjoint_left]
      intro a hav haw
      rcases Finset.mem_map.mp haw with ⟨⟨b, hb⟩, _, rfl⟩
      exact hb hav
    have hsum_union : (∑ i ∈ v, φ i) + (∑ i ∈ w, φ i.1) = ∑ i ∈ v ∪ w', φ i := by
      rw [Finset.sum_union hdisj, Finset.sum_map]
      rfl
    have hstep : (∑ i ∈ v, φ i) + (∑ i ∈ w, φ i.1) ≤ (∑ i ∈ v, φ i) + η :=
      hsum_union.le.trans ((ENNReal.sum_le_tsum (v ∪ w')).trans hle_add)
    exact (ENNReal.add_le_add_iff_left hfin_v).mp hstep

/-- Core Vitali covering upper bound for Hausdorff measure on an open set `U` where the upper
density of `E` exceeds `t` everywhere on `A ⊆ U`. This single sharp bound powers both
Theorem 2.6 (density 0 off `E`) and Theorem 2.7 Claim #1 (upper density ≤ 1 on `E`). -/
private lemma hausdorffMeasure_le_div_of_forall_limsup_gt {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E U A : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hAU : A ⊆ U)
    (hE_fin : μH[s] E < ⊤) {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ⊤)
    (hlim : ∀ x ∈ A, t < Filter.limsup
      (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)) :
    μH[s] A ≤ μH[s] (U ∩ E) / t := by
  rw [hausdorffMeasure_eq_iSup_hContent]
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ENNReal.ofReal (10 * δ₀) ≤ δ := by
    by_cases hδ_top : δ = ⊤
    · exact ⟨1, one_pos, by simp [hδ_top]⟩
    · refine ⟨δ.toReal / 20, div_pos (ENNReal.toReal_pos hδ.ne' hδ_top) (by norm_num), ?_⟩
      have h1 : 10 * (δ.toReal / 20) ≤ δ.toReal := by linarith [ENNReal.toReal_nonneg (a := δ)]
      exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_toReal hδ_top).le
  have hmon : hContent s δ A ≤ hContent s (ENNReal.ofReal (10 * δ₀)) A := by
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hfd =>
      iInf₂_le_of_le f hf (iInf_le_of_le (fun k => (hfd k).trans hδ₀_le) le_rfl)
  refine hmon.trans ?_
  let F : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {p | p.1 ∈ A ∧ 0 < p.2 ∧ p.2 < δ₀ ∧ Metric.closedBall p.1 p.2 ⊆ U ∧
      t * ENNReal.ofReal (2 * p.2) ^ s ≤ μH[s] (Metric.closedBall p.1 p.2 ∩ E)}
  obtain ⟨u, huF, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => Metric.closedBall p.1 p.2) F
    (fun p => p.2) 2 (by norm_num) (fun p hp => hp.2.1.le) δ₀ (fun p hp => hp.2.2.1.le)
    (fun p hp => ⟨p.1, Metric.mem_closedBall_self hp.2.1.le⟩)
  have hu_count : u.Countable := by
    have hdisj_open : u.PairwiseDisjoint (fun p => Metric.ball p.1 p.2) :=
      fun p hp q hq hpq =>
        (hu_disj hp hq hpq).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hne_open : ∀ p ∈ u, (Metric.ball p.1 p.2).Nonempty := fun p hp =>
      ⟨p.1, Metric.mem_ball_self (huF hp).2.1⟩
    exact hdisj_open.countable_of_nonempty_interior fun p hp => by
      simpa [Metric.isOpen_ball.interior_eq] using hne_open p hp
  have : Countable u := hu_count.to_subtype
  have hsum_le : ∑' q : u, μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E) ≤ μH[s] (U ∩ E) := by
    have hmeas' : ∀ q : u, MeasurableSet (Metric.closedBall q.1.1 q.1.2) :=
      fun q => Metric.isClosed_closedBall.measurableSet
    have hdisj_u : Pairwise (Function.onFun Disjoint fun q : u =>
        Metric.closedBall q.1.1 q.1.2) :=
      fun q₁ q₂ hne => hu_disj q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hrestrict : (∑' q : u, μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E)) =
        (μH[s].restrict E) (⋃ q : u, Metric.closedBall q.1.1 q.1.2) := by
      rw [measure_iUnion hdisj_u hmeas']
      refine tsum_congr fun q => ?_
      rw [Measure.restrict_apply (hmeas' q)]
    rw [hrestrict]
    have hsubU : (⋃ q : u, Metric.closedBall q.1.1 q.1.2) ⊆ U :=
      iUnion_subset fun q => (huF q.2).2.2.2.1
    exact (measure_mono hsubU).trans (by rw [Measure.restrict_apply hU.measurableSet])
  have hsum_ne_top : (∑' q : u, μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E)) ≠ ⊤ :=
    ne_top_of_le_ne_top (lt_of_le_of_lt (measure_mono inter_subset_right) hE_fin).ne hsum_le
  have h_ediam_ball : ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      Metric.ediam (Metric.closedBall c r) ≤ ENNReal.ofReal (2 * r) := by
    intro c r
    rw [Metric.ediam_le_iff]
    intro a ha b hb
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist a b ≤ dist a c + dist c b := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp ha)
          (by rw [dist_comm]; exact Metric.mem_closedBall.mp hb)
      _ = 2 * r := by ring
  have htail_bound : ∀ v : Finset u,
      hContent s (ENNReal.ofReal (10 * δ₀)) A ≤
        μH[s] (U ∩ E) / t +
          (ENNReal.ofReal (5 ^ s) / t) *
            ∑' q : {q : u // q ∉ v}, μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E) := by
    intro v
    set Kv : Set (EuclideanSpace ℝ (Fin n)) := ⋃ q ∈ v, Metric.closedBall q.1.1 q.1.2
    have hKv_closed : IsClosed Kv :=
      v.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
    set A1 : Set (EuclideanSpace ℝ (Fin n)) := ⋃ q : v, Metric.closedBall q.1.1.1 q.1.1.2
    set A2 : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ q : {q : u // q ∉ v}, Metric.closedBall q.1.1.1 (5 * q.1.1.2)
    have hA_sub : A ⊆ A1 ∪ A2 := by
      intro x hx
      by_cases hxK : x ∈ Kv
      · rcases mem_iUnion₂.mp hxK with ⟨q, hqv, hxq⟩
        exact Or.inl (mem_iUnion.mpr ⟨⟨q, hqv⟩, hxq⟩)
      · have hxOpen : x ∈ U \ Kv := ⟨hAU hx, hxK⟩
        have hOpen : IsOpen (U \ Kv) := hU.sdiff hKv_closed
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hOpen x hxOpen
        have hlim_x := hlim x hx
        have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ),
            t < μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s :=
          Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlim_x
        have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < min δ₀ (η / 2) := by
          have hmem : Ioo (0 : ℝ) (min δ₀ (η / 2)) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (lt_min hδ₀_pos (half_pos hη_pos))
          exact Filter.mem_of_superset hmem fun r hr => hr
        obtain ⟨r, hr_dens, hr0, hr_lt⟩ := (hfreq.and_eventually hev).exists
        have hr_δ₀ : r < δ₀ := lt_of_lt_of_le hr_lt (min_le_left _ _)
        have hr_η : r < η :=
          lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (half_lt_self hη_pos).le)
        have hball_sub : Metric.closedBall x r ⊆ U \ Kv :=
          (Metric.closedBall_subset_ball hr_η).trans hη_sub
        have hmul : t * ENNReal.ofReal (2 * r) ^ s ≤ μH[s] (Metric.closedBall x r ∩ E) := by
          have hpos_den : ENNReal.ofReal (2 * r) ^ s ≠ 0 :=
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne'
          have htop_den : ENNReal.ofReal (2 * r) ^ s ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
          exact (ENNReal.le_div_iff_mul_le (Or.inl hpos_den) (Or.inl htop_den)).mp hr_dens.le
        have hpF : (x, r) ∈ F := ⟨hx, hr0, hr_δ₀, hball_sub.trans sdiff_subset, hmul⟩
        obtain ⟨q, hqu, ⟨z, hzp, hzq⟩, hrq⟩ := hu_cov (x, r) hpF
        have hq_not_v : (⟨q, hqu⟩ : u) ∉ v := by
          intro hqv
          have hzKv : z ∈ Kv := mem_iUnion₂.mpr ⟨⟨q, hqu⟩, hqv, hzq⟩
          exact (hball_sub hzp).2 hzKv
        have hx_in : x ∈ Metric.closedBall q.1 (5 * q.2) := by
          have h1 : dist x z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hzp
          have h2 : dist z q.1 ≤ q.2 := Metric.mem_closedBall.mp hzq
          have h3 : dist x q.1 ≤ 5 * q.2 := by
            calc dist x q.1 ≤ dist x z + dist z q.1 := dist_triangle x z q.1
              _ ≤ r + q.2 := add_le_add h1 h2
              _ ≤ 2 * q.2 + q.2 := add_le_add hrq le_rfl
              _ ≤ 5 * q.2 := by linarith [(huF hqu).2.1]
          exact Metric.mem_closedBall.mpr h3
        exact Or.inr (mem_iUnion.mpr ⟨⟨⟨q, hqu⟩, hq_not_v⟩, hx_in⟩)
    have hcov1 : hContent s (ENNReal.ofReal (10 * δ₀)) A1 ≤
        ∑' q : v, Metric.ediam (Metric.closedBall q.1.1.1 q.1.1.2) ^ s :=
      hContent_le_tsum_of_countable_cover (s := s)
        (fun q : v => Metric.closedBall q.1.1.1 q.1.1.2) subset_rfl
        (fun q => (h_ediam_ball q.1.1.1 q.1.1.2).trans
          (ENNReal.ofReal_le_ofReal (by linarith [(huF q.1.2).2.1, (huF q.1.2).2.2.1])))
    have hcov2 : hContent s (ENNReal.ofReal (10 * δ₀)) A2 ≤
        ∑' q : {q : u // q ∉ v}, Metric.ediam (Metric.closedBall q.1.1.1 (5 * q.1.1.2)) ^ s :=
      hContent_le_tsum_of_countable_cover (s := s)
        (fun q : {q : u // q ∉ v} => Metric.closedBall q.1.1.1 (5 * q.1.1.2)) subset_rfl
        (fun q => (h_ediam_ball q.1.1.1 (5 * q.1.1.2)).trans
          (ENNReal.ofReal_le_ofReal (by linarith [(huF q.1.2).2.1, (huF q.1.2).2.2.1])))
    have hcov_est : hContent s (ENNReal.ofReal (10 * δ₀)) A ≤
        (∑' q : v, Metric.ediam (Metric.closedBall q.1.1.1 q.1.1.2) ^ s) +
        (∑' q : {q : u // q ∉ v}, Metric.ediam (Metric.closedBall q.1.1.1 (5 * q.1.1.2)) ^ s) :=
      ((hContent_mono hA_sub).trans (hContent_union_le A1 A2)).trans (add_le_add hcov1 hcov2)
    have hpart1 : (∑' q : v, Metric.ediam (Metric.closedBall q.1.1.1 q.1.1.2) ^ s) ≤
        μH[s] (U ∩ E) / t := by
      calc ∑' q : v, Metric.ediam (Metric.closedBall q.1.1.1 q.1.1.2) ^ s
          ≤ ∑' q : v, ENNReal.ofReal (2 * q.1.1.2) ^ s :=
            ENNReal.tsum_le_tsum fun q =>
              ENNReal.rpow_le_rpow (h_ediam_ball q.1.1.1 q.1.1.2) hs.le
        _ ≤ ∑' q : v, μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E) / t := by
            refine ENNReal.tsum_le_tsum fun q => ?_
            rw [ENNReal.le_div_iff_mul_le (Or.inl ht0.ne') (Or.inl ht_top), mul_comm]
            exact (huF q.1.2).2.2.2.2
        _ = (∑' q : v, μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E)) / t := by
            simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
        _ ≤ (∑' q : u, μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E)) / t := by
            refine ENNReal.div_le_div_right ?_ t
            exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun q : u => μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E))
        _ ≤ μH[s] (U ∩ E) / t := ENNReal.div_le_div_right hsum_le t
    have hpart2 :
        (∑' q : {q : u // q ∉ v},
          Metric.ediam (Metric.closedBall q.1.1.1 (5 * q.1.1.2)) ^ s) ≤
        (ENNReal.ofReal (5 ^ s) / t) *
          ∑' q : {q : u // q ∉ v}, μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E) := by
      calc ∑' q : {q : u // q ∉ v},
            Metric.ediam (Metric.closedBall q.1.1.1 (5 * q.1.1.2)) ^ s
          ≤ ∑' q : {q : u // q ∉ v}, ENNReal.ofReal (2 * (5 * q.1.1.2)) ^ s :=
            ENNReal.tsum_le_tsum fun q =>
              ENNReal.rpow_le_rpow (h_ediam_ball q.1.1.1 (5 * q.1.1.2)) hs.le
        _ = ∑' q : {q : u // q ∉ v}, ENNReal.ofReal (5 ^ s) * ENNReal.ofReal (2 * q.1.1.2) ^ s := by
            refine tsum_congr fun q => ?_
            have hmul : 2 * (5 * q.1.1.2) = 5 * (2 * q.1.1.2) := by ring
            rw [hmul, ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hs.le,
              ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 5)]
        _ ≤ ∑' q : {q : u // q ∉ v},
            (ENNReal.ofReal (5 ^ s) / t) * μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E) := by
            refine ENNReal.tsum_le_tsum fun q => ?_
            rw [div_eq_mul_inv, mul_assoc]
            refine mul_le_mul' le_rfl ?_
            rw [mul_comm t⁻¹, ← div_eq_mul_inv,
              ENNReal.le_div_iff_mul_le (Or.inl ht0.ne') (Or.inl ht_top), mul_comm]
            exact (huF q.1.2).2.2.2.2
        _ = (ENNReal.ofReal (5 ^ s) / t) *
            ∑' q : {q : u // q ∉ v}, μH[s] (Metric.closedBall q.1.1.1 q.1.1.2 ∩ E) := by
            rw [ENNReal.tsum_mul_left]
    exact hcov_est.trans (add_le_add hpart1 hpart2)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hc_ne_top : ENNReal.ofReal (5 ^ s) / t ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top ht0.ne'
  have hc_pos : 0 < ENNReal.ofReal (5 ^ s) / t :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) s)).ne' ht_top
  set η : ℝ≥0∞ := (ε : ℝ≥0∞) / (ENNReal.ofReal (5 ^ s) / t)
  have hη_pos : 0 < η := ENNReal.div_pos (by exact_mod_cast hε.ne') hc_ne_top
  let φ : u → ℝ≥0∞ := fun q => μH[s] (Metric.closedBall q.1.1 q.1.2 ∩ E)
  obtain ⟨v, hv⟩ := exists_finset_tsum_compl_le (φ := φ) hsum_ne_top hη_pos
  calc hContent s (ENNReal.ofReal (10 * δ₀)) A
      ≤ μH[s] (U ∩ E) / t + (ENNReal.ofReal (5 ^ s) / t) * η :=
        (htail_bound v).trans (add_le_add le_rfl (mul_le_mul' le_rfl hv))
    _ = μH[s] (U ∩ E) / t + (ε : ℝ≥0∞) := by
        congr 1
        exact ENNReal.mul_div_cancel hc_pos.ne' hc_ne_top

private lemma unnormalized_ratio_eq_normalized {n : ℕ} {s : ℝ} (hs : 0 < s)
    (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) / ENNReal.ofReal (2 ^ s)) *
        μH[s] (Metric.closedBall x r ∩ E)) /
      (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) * ENNReal.ofReal (r ^ s)) =
    μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s := by
  set α : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1))
  set c2 : ℝ≥0∞ := ENNReal.ofReal (2 ^ s)
  set cr : ℝ≥0∞ := ENNReal.ofReal (r ^ s)
  have hα_pos : 0 < α := ENNReal.ofReal_pos.mpr
    (div_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr Real.pi_pos) s)
      (Real.Gamma_pos_of_pos (by linarith)))
  have hα_ne_top : α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2_pos : 0 < c2 := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) s)
  have hc2_ne_top : c2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2r : ENNReal.ofReal (2 * r) ^ s = c2 * cr := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hs.le,
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_rpow_of_pos hr]
  rw [h2r, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hα_pos.ne') (Or.inl hα_ne_top),
    ENNReal.mul_inv (Or.inl hc2_pos.ne') (Or.inl hc2_ne_top)]
  calc α * c2⁻¹ * μH[s] (Metric.closedBall x r ∩ E) * (α⁻¹ * cr⁻¹)
      = (α * α⁻¹) * (μH[s] (Metric.closedBall x r ∩ E) * (c2⁻¹ * cr⁻¹)) := by ring
    _ = μH[s] (Metric.closedBall x r ∩ E) * (c2⁻¹ * cr⁻¹) := by
        rw [ENNReal.mul_inv_cancel hα_pos.ne' hα_ne_top, one_mul]

private lemma limsup_normalized_eq_unnormalized {n : ℕ} {s : ℝ} (hs : 0 < s)
    (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Filter.limsup
      (fun r : ℝ =>
        ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) /
            ENNReal.ofReal (2 ^ s)) * μH[s] (Metric.closedBall x r ∩ E)) /
          (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) *
            ENNReal.ofReal (r ^ s)))
      (𝓝[>] 0) =
    Filter.limsup
      (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
      (𝓝[>] 0) := by
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact unnormalized_ratio_eq_normalized hs E x hr

end Helpers

/-- **Theorem 2.6 (Density at points not in `E`)** (Evans–Gariepy, `evansgariepy2015`, Section 2.3,
printed p. 92). Let `E ⊆ ℝⁿ` be measurable with `μH[s] E < ∞` and `s > 0`. Then at `μH[s]`-almost
every `x ∈ Eᶜ`, the `s`-dimensional Hausdorff density of `E` converges to `0` as `r → 0⁺`:
`((α(s) / 2^s) * μH[s] (closedBall x r ∩ E)) / (α(s) * r^s) → 0` as `r → 0⁺`,
where `α(s) = √π^s / Γ(s / 2 + 1)`.

Where Lean differs from the source: Evans–Gariepy states `0 < s < n` and `H^s`-measurability; the
proof holds for all `s > 0` and Borel-measurable `E` (`MeasurableSet E`, which suffices for the
restriction `μH[s].restrict E` to be a finite Radon measure on `EuclideanSpace ℝ (Fin n)`). -/
theorem hausdorffDensity_eq_zero_ae_compl {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hE_fin : μH[s] E < ⊤) :
    ∀ᵐ x ∂(μH[s].restrict Eᶜ),
      Tendsto
        (fun r : ℝ =>
          ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) /
              ENNReal.ofReal (2 ^ s)) * μH[s] (Metric.closedBall x r ∩ E)) /
            (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) *
              ENNReal.ofReal (r ^ s)))
        (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (μH[s].restrict E) := isFiniteMeasure_restrict.mpr hE_fin.ne
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    {x ∈ Eᶜ | ((k : ℝ≥0∞) + 1)⁻¹ < Filter.limsup
      (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)}
  have hA_zero : ∀ k : ℕ, μH[s] (A k) = 0 := by
    intro k
    have ht0 : 0 < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    have ht_top : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hεt : 0 < (ε : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.mul_pos (by exact_mod_cast hε.ne') ht0.ne'
    obtain ⟨K, hKE, hK_comp, hK_diff⟩ :=
      hE_meas.exists_isCompact_sdiff_lt (μ := μH[s].restrict E)
        (by rw [Measure.restrict_apply hE_meas, inter_self]; exact hE_fin.ne) hεt.ne'
    have hU_open : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
    have hAU : A k ⊆ Kᶜ := fun x hx => fun hxK => hx.1 (hKE hxK)
    have hle := hausdorffMeasure_le_div_of_forall_limsup_gt hs hU_open hAU hE_fin ht0 ht_top
      (fun x hx => hx.2)
    have hdiff_eq : μH[s] (Kᶜ ∩ E) = (μH[s].restrict E) (E \ K) := by
      rw [Measure.restrict_apply (hE_meas.diff hK_comp.isClosed.measurableSet)]
      congr 1; ext x; simp [and_comm]
    calc μH[s] (A k) ≤ μH[s] (Kᶜ ∩ E) / ((k : ℝ≥0∞) + 1)⁻¹ := hle
      _ = (μH[s].restrict E) (E \ K) / ((k : ℝ≥0∞) + 1)⁻¹ := by rw [hdiff_eq]
      _ ≤ ((ε : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹) / ((k : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.div_le_div_right hK_diff.le _
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel_right ht0.ne' ht_top
  have hunion_zero : μH[s] (⋃ k, A k) = 0 := measure_iUnion_null hA_zero
  rw [ae_restrict_iff' hE_meas.compl]
  have hae : ∀ᵐ x ∂μH[s], x ∉ ⋃ k, A k := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by simpa using hx) hunion_zero
  filter_upwards [hae] with x hx hxEc
  have hlimsup0 : Filter.limsup
      (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) =
      0 := by
    refine le_antisymm ?_ bot_le
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hgt.ne'
    apply hx
    refine mem_iUnion.mpr ⟨k, hxEc, ?_⟩
    exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (by norm_cast; omega)) hk
  have hlim_norm : Filter.limsup
      (fun r : ℝ =>
        ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) /
            ENNReal.ofReal (2 ^ s)) * μH[s] (Metric.closedBall x r ∩ E)) /
          (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) *
            ENNReal.ofReal (r ^ s)))
      (𝓝[>] 0) = 0 := by
    rw [limsup_normalized_eq_unnormalized hs E x, hlimsup0]
  exact tendsto_order.mpr ⟨fun a ha => absurd ha not_lt_bot,
    fun a ha => Filter.eventually_lt_of_limsup_lt (hlim_norm.symm ▸ ha)⟩

/-- **Theorem 2.7 (Density bounds for points in `E`)** (Evans–Gariepy, `evansgariepy2015`,
Section 2.3, printed p. 93). Let `E ⊆ ℝⁿ` be measurable with `μH[s] E < ∞` and `s > 0`. Then at
`μH[s]`-almost every `x ∈ E`,
`2⁻ˢ ≤ limsup_{r → 0⁺} ((α(s) / 2^s) * μH[s] (closedBall x r ∩ E)) / (α(s) * r^s) ≤ 1`,
where `α(s) = √π^s / Γ(s / 2 + 1)`.

Where Lean differs from the source: stated for all `s > 0` and Borel-measurable `E`
(`MeasurableSet E`), using `Filter.limsup` in `ℝ≥0∞` along `𝓝[>] 0`. -/
theorem hausdorffUpperDensity_bounds_ae {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hE_fin : μH[s] E < ⊤) :
    ∀ᵐ x ∂(μH[s].restrict E),
      ENNReal.ofReal (2 ^ s)⁻¹ ≤
        Filter.limsup
          (fun r : ℝ =>
            ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) /
                ENNReal.ofReal (2 ^ s)) * μH[s] (Metric.closedBall x r ∩ E)) /
              (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) *
                ENNReal.ofReal (r ^ s)))
          (𝓝[>] 0) ∧
      Filter.limsup
        (fun r : ℝ =>
          ((ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) /
              ENNReal.ofReal (2 ^ s)) * μH[s] (Metric.closedBall x r ∩ E)) /
            (ENNReal.ofReal (Real.sqrt Real.pi ^ s / Real.Gamma (s / 2 + 1)) *
              ENNReal.ofReal (r ^ s)))
        (𝓝[>] 0) ≤ 1 := by
  have : IsFiniteMeasure (μH[s].restrict E) := isFiniteMeasure_restrict.mpr hE_fin.ne
  -- Claim #1: upper bound `≤ 1` for `μH[s]`-a.e. `x ∈ E`
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    {x ∈ E | (1 : ℝ≥0∞) + ((k : ℝ≥0∞) + 1)⁻¹ < Filter.limsup
      (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)}
  have hB_zero : ∀ k : ℕ, μH[s] (B k) = 0 := by
    intro k
    set t : ℝ≥0∞ := 1 + ((k : ℝ≥0∞) + 1)⁻¹
    have ht_gt1 : 1 < t :=
      ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.mpr (by simp)).ne'
    have ht0 : 0 < t := zero_lt_one.trans ht_gt1
    have ht_top : t ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (by positivity)⟩
    have hB_sub : B k ⊆ E := fun x hx => hx.1
    have hB_fin : μH[s] (B k) ≠ ⊤ := (lt_of_le_of_lt (measure_mono hB_sub) hE_fin).ne
    have hle_div : μH[s] (B k) ≤ μH[s] (B k) / t := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hεt : 0 < (ε : ℝ≥0∞) * t := ENNReal.mul_pos (by exact_mod_cast hε.ne') ht0.ne'
      obtain ⟨U, hBU, hU_open, hU_le⟩ :=
        Set.exists_isOpen_le_add (B k) (μH[s].restrict E) hεt.ne'
      have hle := hausdorffMeasure_le_div_of_forall_limsup_gt hs hU_open hBU hE_fin ht0 ht_top
        (fun x hx => hx.2)
      have hUE_eq : μH[s] (U ∩ E) = (μH[s].restrict E) U := by
        rw [Measure.restrict_apply hU_open.measurableSet]
      have hBE_eq : (μH[s].restrict E) (B k) = μH[s] (B k) := by
        rw [Measure.restrict_apply' hE_meas, inter_eq_left.mpr hB_sub]
      calc μH[s] (B k) ≤ μH[s] (U ∩ E) / t := hle
        _ = (μH[s].restrict E) U / t := by rw [hUE_eq]
        _ ≤ (μH[s] (B k) + (ε : ℝ≥0∞) * t) / t := by
            rw [← hBE_eq]
            exact ENNReal.div_le_div_right hU_le t
        _ = μH[s] (B k) / t + (ε : ℝ≥0∞) := by
            rw [ENNReal.add_div, ENNReal.mul_div_cancel_right ht0.ne' ht_top]
    have hmul : μH[s] (B k) * t ≤ μH[s] (B k) :=
      (ENNReal.le_div_iff_mul_le (Or.inl ht0.ne') (Or.inl ht_top)).mp hle_div
    by_contra hne0
    have hpos : 0 < μH[s] (B k) := pos_iff_ne_zero.mpr hne0
    have hlt : μH[s] (B k) * 1 < μH[s] (B k) * t :=
      ENNReal.mul_lt_mul_right hpos.ne' hB_fin ht_gt1
    rw [mul_one] at hlt
    exact not_lt_of_ge hmul hlt
  -- Claim #2: lower bound `≥ 2⁻ˢ` for `μH[s]`-a.e. `x ∈ E`
  let Ebad : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    let δ : ℝ := ((k : ℝ) + 2)⁻¹
    {x ∈ E | ∀ C : Set (EuclideanSpace ℝ (Fin n)), x ∈ C →
      Metric.ediam C ≤ ENNReal.ofReal δ →
      hContent s (ENNReal.ofReal δ) (C ∩ E) ≤ ENNReal.ofReal (1 - δ) * Metric.ediam C ^ s}
  have hEbad_zero : ∀ k : ℕ, μH[s] (Ebad k) = 0 := by
    intro k
    set δ : ℝ := ((k : ℝ) + 2)⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := by
      have : (1 : ℝ) < (k : ℝ) + 2 := by linarith
      exact inv_lt_one_of_one_lt₀ this
    have hτ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
    have hτ_ne0 : ENNReal.ofReal (1 - δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hτ_pos).ne'
    have hτ_ne_top : ENNReal.ofReal (1 - δ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hτ_lt1 : ENNReal.ofReal (1 - δ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    have hself_le : hContent s (ENNReal.ofReal δ) (Ebad k) ≤
        ENNReal.ofReal (1 - δ) * hContent s (ENNReal.ofReal δ) (Ebad k) := by
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hτ_ne0) (Or.inl hτ_ne_top)]
      refine le_iInf fun C => le_iInf fun hC_cov => le_iInf fun hC_diam => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hτ_ne0) (Or.inl hτ_ne_top), mul_comm]
      have h_sub : Ebad k ⊆ ⋃ j, C j ∩ Ebad k := by
        intro x hx
        rcases mem_iUnion.mp (hC_cov hx) with ⟨j, hxj⟩
        exact mem_iUnion.mpr ⟨j, hxj, hx⟩
      calc hContent s (ENNReal.ofReal δ) (Ebad k)
          ≤ hContent s (ENNReal.ofReal δ) (⋃ j, C j ∩ Ebad k) := hContent_mono h_sub
        _ ≤ ∑' j, hContent s (ENNReal.ofReal δ) (C j ∩ Ebad k) := hContent_iUnion_le _
        _ ≤ ∑' j, ENNReal.ofReal (1 - δ) * (⨆ _ : (C j).Nonempty, Metric.ediam (C j) ^ s) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            by_cases hne : (C j ∩ Ebad k).Nonempty
            · obtain ⟨x, hxC, hxE⟩ := hne
              have hCj_ne : (C j).Nonempty := ⟨x, hxC⟩
              calc hContent s (ENNReal.ofReal δ) (C j ∩ Ebad k)
                  ≤ hContent s (ENNReal.ofReal δ) (C j ∩ E) :=
                    hContent_mono (inter_subset_inter_right _ fun y hy => hy.1)
                _ ≤ ENNReal.ofReal (1 - δ) * Metric.ediam (C j) ^ s :=
                    hxE.2 (C j) hxC (hC_diam j)
                _ = ENNReal.ofReal (1 - δ) * (⨆ _ : (C j).Nonempty, Metric.ediam (C j) ^ s) := by
                    simp [hCj_ne]
            · rw [not_nonempty_iff_eq_empty.mp hne]
              have hemp : hContent s (ENNReal.ofReal δ) (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
                le_antisymm (iInf₂_le_of_le (fun _ => ∅) (by simp)
                  (iInf_le_of_le (by simp) (by simp))) bot_le
              rw [hemp]
              exact bot_le
        _ = ENNReal.ofReal (1 - δ) * ∑' j, ⨆ _ : (C j).Nonempty, Metric.ediam (C j) ^ s := by
            rw [ENNReal.tsum_mul_left]
    have hcont_fin : hContent s (ENNReal.ofReal δ) (Ebad k) ≠ ⊤ := by
      have h1 : hContent s (ENNReal.ofReal δ) (Ebad k) ≤ μH[s] E :=
        (hContent_le_hausdorffMeasure (ENNReal.ofReal_pos.mpr hδ_pos) _).trans
          (measure_mono fun x hx => hx.1)
      exact (lt_of_le_of_lt h1 hE_fin).ne
    have hcont_zero : hContent s (ENNReal.ofReal δ) (Ebad k) = 0 := by
      by_contra hne0
      have hlt : ENNReal.ofReal (1 - δ) * hContent s (ENNReal.ofReal δ) (Ebad k) <
          1 * hContent s (ENNReal.ofReal δ) (Ebad k) :=
        ENNReal.mul_lt_mul_left hne0 hcont_fin hτ_lt1
      rw [one_mul] at hlt
      exact not_lt_of_ge hself_le hlt
    exact AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero hs.le hcont_zero
  have hnull : μH[s] ((⋃ k, B k) ∪ (⋃ k, Ebad k)) = 0 :=
    measure_union_null (measure_iUnion_null hB_zero) (measure_iUnion_null hEbad_zero)
  rw [ae_restrict_iff' hE_meas]
  have hae : ∀ᵐ x ∂μH[s], x ∉ (⋃ k, B k) ∪ (⋃ k, Ebad k) := by
    rw [ae_iff]
    exact measure_mono_null
      (fun x hx => by simp only [mem_ofPred_eq, not_not] at hx; exact hx) hnull
  filter_upwards [hae] with x hx hxE
  rw [limsup_normalized_eq_unnormalized hs E x]
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have h2s_pos : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hlt_real :
        (Filter.limsup
          (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
          (𝓝[>] 0)).toReal < (2 ^ s)⁻¹ := by
      have hne_top : Filter.limsup
          (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
          (𝓝[>] 0) ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
      have := (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr h2s_pos.le)] at this
    have hgap : 0 < 1 - (Filter.limsup
        (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0)).toReal * 2 ^ s := by
      have h1 : (Filter.limsup
          (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
          (𝓝[>] 0)).toReal * 2 ^ s < (2 ^ s)⁻¹ * 2 ^ s :=
        mul_lt_mul_of_pos_right hlt_real h2s_pos
      rw [inv_mul_cancel₀ h2s_pos.ne'] at h1
      linarith
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hgap
    set δ₁ : ℝ := ((k₁ : ℝ) + 2)⁻¹
    have hδ₁_lt_gap : δ₁ < 1 - (Filter.limsup
        (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0)).toReal * 2 ^ s := by
      have hle : δ₁ ≤ 1 / ((k₁ : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      exact lt_of_le_of_lt hle hk₁
    have hlim_lt : Filter.limsup
        (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) < ENNReal.ofReal ((1 - δ₁) * (2 ^ s)⁻¹) := by
      have hne_top : Filter.limsup
          (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
          (𝓝[>] 0) ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
      rw [← ENNReal.ofReal_toReal hne_top]
      refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_
      · refine mul_pos ?_ (inv_pos.mpr h2s_pos)
        have hnonneg : 0 ≤ (Filter.limsup
            (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
            (𝓝[>] 0)).toReal * 2 ^ s := mul_nonneg ENNReal.toReal_nonneg h2s_pos.le
        linarith
      · have h1 : (Filter.limsup
            (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
            (𝓝[>] 0)).toReal * 2 ^ s < 1 - δ₁ := by linarith
        exact (lt_mul_inv_iff₀ h2s_pos).mpr h1
    have hev := Filter.eventually_lt_of_limsup_lt hlim_lt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hr₀_pos
    set k : ℕ := max k₁ k₂
    set δ : ℝ := ((k : ℝ) + 2)⁻¹
    have hδ_le_δ₁ : δ ≤ δ₁ := inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 2)
    have hδ_lt_r₀ : δ < r₀ := by
      have h1 : δ ≤ 1 / ((k₂ : ℝ) + 1) := by
        rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        have : (k₂ : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ k₂
        linarith
      exact lt_of_le_of_lt h1 hk₂
    apply hx
    refine Or.inr (mem_iUnion.mpr ⟨k, hxE, fun C hxC hC_diam => ?_⟩)
    by_cases hC0 : Metric.ediam C = 0
    · have hsub_sing : C ∩ E ⊆ {x} := by
        intro y ⟨hyC, _⟩
        have hd : edist y x = 0 :=
          le_antisymm ((Metric.edist_le_ediam_of_mem hyC hxC).trans hC0.le) bot_le
        exact edist_eq_zero.mp hd
      have hsing : hContent s (ENNReal.ofReal δ) ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
        refine le_antisymm ?_ bot_le
        have h1 : hContent s (ENNReal.ofReal δ) ({x} : Set (EuclideanSpace ℝ (Fin n))) ≤
            ∑' j : ℕ, ⨆ _ : ((if j = 0 then ({x} : Set _) else ∅)).Nonempty,
              Metric.ediam (if j = 0 then ({x} : Set _) else ∅) ^ s :=
          iInf₂_le_of_le (fun j => if j = 0 then {x} else ∅)
            (fun y hy => mem_iUnion.mpr ⟨0, by simpa using hy⟩)
            (iInf_le_of_le (fun j => by dsimp only; split_ifs <;> simp) le_rfl)
        refine h1.trans ?_
        have hzero_term : ∀ j : ℕ, (⨆ _ : ((if j = 0 then ({x} : Set _) else ∅)).Nonempty,
            Metric.ediam (if j = 0 then ({x} : Set _) else ∅) ^ s) = 0 := by
          intro j
          split_ifs
          · simp [ENNReal.zero_rpow_of_pos hs]
          · simp
        simp [hzero_term]
      exact (hContent_mono hsub_sing).trans (by rw [hsing]; exact bot_le)
    · have hC_ne_top : Metric.ediam C ≠ ⊤ :=
        (lt_of_le_of_lt hC_diam ENNReal.ofReal_lt_top).ne
      set r : ℝ := (Metric.ediam C).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hC0 hC_ne_top
      have hr_le_δ : r ≤ δ :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          ((ENNReal.ofReal_toReal hC_ne_top).symm ▸ hC_diam)
      have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt hr_le_δ hδ_lt_r₀
      have hC_sub : C ⊆ Metric.closedBall x r := by
        intro y hyC
        rw [Metric.mem_closedBall, dist_comm, ← ENNReal.ofReal_le_ofReal_iff hr_pos.le,
          ← edist_dist, ENNReal.ofReal_toReal hC_ne_top]
        exact Metric.edist_le_ediam_of_mem hxC hyC
      have hratio : μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s <
          ENNReal.ofReal ((1 - δ₁) * (2 ^ s)⁻¹) :=
        hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_r₀) hr_pos
      have h2r_eq : ENNReal.ofReal (2 * r) ^ s = ENNReal.ofReal (2 ^ s) * Metric.ediam C ^ s := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hs.le,
          ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_toReal hC_ne_top]
      have hden_pos : ENNReal.ofReal (2 * r) ^ s ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne'
      have hden_top : ENNReal.ofReal (2 * r) ^ s ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
      have hmul : μH[s] (Metric.closedBall x r ∩ E) ≤
          ENNReal.ofReal ((1 - δ₁) * (2 ^ s)⁻¹) * ENNReal.ofReal (2 * r) ^ s :=
        (ENNReal.div_le_iff_le_mul (Or.inl hden_pos) (Or.inl hden_top)).mp hratio.le
      have h1δ₁ : 0 ≤ 1 - δ₁ := by
        have hlt1 : δ₁ < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (k₁ : ℝ) + 2)
        linarith
      have hsimp : ENNReal.ofReal ((1 - δ₁) * (2 ^ s)⁻¹) * ENNReal.ofReal (2 * r) ^ s =
          ENNReal.ofReal (1 - δ₁) * Metric.ediam C ^ s := by
        rw [h2r_eq, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg h1δ₁ (inv_nonneg.mpr h2s_pos.le)),
          mul_assoc, inv_mul_cancel₀ h2s_pos.ne', mul_one]
      calc hContent s (ENNReal.ofReal δ) (C ∩ E)
          ≤ hContent s (ENNReal.ofReal δ) (Metric.closedBall x r ∩ E) :=
            hContent_mono (inter_subset_inter_left E hC_sub)
        _ ≤ μH[s] (Metric.closedBall x r ∩ E) :=
            hContent_le_hausdorffMeasure (ENNReal.ofReal_pos.mpr (by positivity)) _
        _ ≤ ENNReal.ofReal (1 - δ₁) * Metric.ediam C ^ s := by rwa [← hsimp]
        _ ≤ ENNReal.ofReal (1 - δ) * Metric.ediam C ^ s :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · by_contra hgt
    rw [not_le] at hgt
    have hdiff : 0 < Filter.limsup
        (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) - 1 := tsub_pos_of_lt hgt
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hdiff.ne'
    apply hx
    refine Or.inl (mem_iUnion.mpr ⟨k, hxE, ?_⟩)
    have hle : ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    have hlt1 : ((k : ℝ≥0∞) + 1)⁻¹ <
        Filter.limsup
          (fun r : ℝ => μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal (2 * r) ^ s)
          (𝓝[>] 0) - 1 := lt_of_le_of_lt hle hk
    exact lt_tsub_iff_left.mp hlt1

end AnalysisBase.GeometricMeasure
