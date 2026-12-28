/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak (vague) convergence of Radon measures on `ℝⁿ`

This file formalizes Theorem 1.40 (printed p. 65) of Lawrence C. Evans and Ronald F. Gariepy,
*Measure Theory and Fine Properties of Functions* (revised edition, 2015): the equivalence of
convergence against `C_c(ℝⁿ, ℝ)`, the Portmanteau inequalities on compact and open sets, and
convergence on bounded Borel sets with `μ`-null boundary, for Radon measures (possibly infinite)
on `ℝⁿ`.

## Main declarations

* `AnalysisBase.Lp.radon_weak_convergence_tfae`: Evans–Gariepy Theorem 1.40 (printed p. 65).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal BigOperators CompactlySupported

noncomputable section

namespace AnalysisBase.Lp

section Helpers

variable {n : ℕ}

private lemma exists_cc_between_compact_open
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) ∧ (∀ x ∉ U, f x = 0) := by
  obtain ⟨g, hg1, hg0, hg_supp, hg_Icc⟩ := exists_continuous_one_zero_of_isCompact
    hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  refine ⟨⟨g, hg_supp⟩, fun x => (hg_Icc x).1, fun x => (hg_Icc x).2,
    fun x hx => hg1 hx, fun x hx => hg0 hx⟩

private lemma exists_mem_Ioo_measure_zero
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ν S < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g)
    {a b : ℝ} (hab : a < b) (hsub : ∀ t ∈ Ioo a b, g ⁻¹' {t} ⊆ S) :
    ∃ t ∈ Ioo a b, ν (g ⁻¹' {t}) = 0 := by
  by_contra h
  push Not at h
  let A : ℕ → Set ℝ := fun m => {t ∈ Ioo a b | ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν (g ⁻¹' {t})}
  have hcov : Ioo a b ⊆ ⋃ m : ℕ, A m := by
    intro t ht
    have hpos : 0 < ν (g ⁻¹' {t}) := pos_iff_ne_zero.mpr (h t ht)
    have hfin : ν (g ⁻¹' {t}) < ⊤ := (measure_mono (hsub t ht)).trans_lt hS
    have hreal_pos : 0 < (ν (g ⁻¹' {t})).toReal := ENNReal.toReal_pos (h t ht) hfin.ne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hreal_pos
    refine mem_iUnion.mpr ⟨m, ht, ?_⟩
    have hm' : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ ENNReal.ofReal (ν (g ⁻¹' {t})).toReal :=
      ENNReal.ofReal_le_ofReal hm.le
    rw [ENNReal.ofReal_toReal hfin.ne, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at hm'
    simpa [Nat.cast_add, Nat.cast_one] using hm'
  have hA_fin : ∀ m : ℕ, (A m).Finite := by
    intro m
    by_contra hinf
    obtain ⟨F, hFA, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor (((m : ℝ) + 1) * (ν S).toReal) + 1))
    have hdisj : Set.PairwiseDisjoint (↑F : Set ℝ) (fun t => g ⁻¹' {t}) := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
    have hmeas : ∀ t ∈ F, MeasurableSet (g ⁻¹' {t}) := fun t _ => hg (measurableSet_singleton t)
    have hsum_le : (F.card : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν S := by
      calc (F.card : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
          = ∑ _t ∈ F, ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ F, ν (g ⁻¹' {t}) := Finset.sum_le_sum fun t ht => (hFA ht).2
        _ = ν (⋃ t ∈ F, g ⁻¹' {t}) := (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ ν S := measure_mono (iUnion₂_subset fun t ht => hsub t (hFA ht).1)
    have hreal : (F.card : ℝ) * (((m : ℝ) + 1)⁻¹) ≤ (ν S).toReal := by
      have h1 := ENNReal.toReal_mono hS.ne hsum_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hlt : ((m : ℝ) + 1) * (ν S).toReal < (F.card : ℝ) := by
      rw [hFcard]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : (F.card : ℝ) ≤ ((m : ℝ) + 1) * (ν S).toReal := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hreal hm_pos.le
      have hcancel : ((m : ℝ) + 1) * ((F.card : ℝ) * ((m : ℝ) + 1)⁻¹) = (F.card : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    linarith
  have hcnt : (Ioo a b).Countable :=
    (countable_iUnion fun m => (hA_fin m).countable).mono hcov
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hab] at hcnt
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hcnt

private lemma imp_1_2 {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)]
    (h1 : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      Tendsto (fun k => ∫ x, f x ∂(μ_seq k)) atTop (𝓝 (∫ x, f x ∂μ))) :
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        Filter.limsup (fun k => μ_seq k K) atTop ≤ μ K) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
        μ U ≤ Filter.liminf (fun k => μ_seq k U) atTop) := by
  constructor
  · intro K hK
    rw [Set.measure_eq_iInf_isOpen K μ]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨f, hf0, hf1, hfK, hfU⟩ := exists_cc_between_compact_open hK hU hKU
    have hlim : Tendsto (fun k => ENNReal.ofReal (∫ x, f x ∂(μ_seq k))) atTop
        (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (h1 f)
    calc Filter.limsup (fun k => μ_seq k K) atTop
        ≤ Filter.limsup (fun k => ENNReal.ofReal (∫ x, f x ∂(μ_seq k))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k =>
            f.integrable.measure_le_integral (.of_forall hf0) fun x hx => (hfK x hx).ge)
      _ = ENNReal.ofReal (∫ x, f x ∂μ) := hlim.limsup_eq
      _ ≤ μ U := integral_le_measure (fun x _ => hf1 x) fun x hx => (hfU x hx).le
  · intro U hU
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
    obtain ⟨f, hf0, hf1, hfK, hfU⟩ := exists_cc_between_compact_open hK hU hKU
    have hlim : Tendsto (fun k => ENNReal.ofReal (∫ x, f x ∂(μ_seq k))) atTop
        (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (h1 f)
    calc μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
          f.integrable.measure_le_integral (.of_forall hf0) fun x hx => (hfK x hx).ge
      _ = Filter.liminf (fun k => ENNReal.ofReal (∫ x, f x ∂(μ_seq k))) atTop :=
          hlim.liminf_eq.symm
      _ ≤ Filter.liminf (fun k => μ_seq k U) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k =>
            integral_le_measure (fun x _ => hf1 x) fun x hx => (hfU x hx).le)

private lemma imp_2_3 {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)]
    (h2 : (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        Filter.limsup (fun k => μ_seq k K) atTop ≤ μ K) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
        μ U ≤ Filter.liminf (fun k => μ_seq k U) atTop)) :
    ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → Bornology.IsBounded B →
      μ (frontier B) = 0 → Tendsto (fun k => μ_seq k B) atTop (𝓝 (μ B)) := by
  intro B _ hB_bdd hfront
  have hcl_compact : IsCompact (closure B) := hB_bdd.isCompact_closure
  have hint_eq : μ (interior B) = μ B := by
    have hsub : B ⊆ interior B ∪ frontier B := by
      intro x hx
      by_cases hxi : x ∈ interior B
      · exact Or.inl hxi
      · exact Or.inr ⟨subset_closure hx, hxi⟩
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ B ≤ μ (interior B ∪ frontier B) := measure_mono hsub
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ (interior B) := by rw [hfront, add_zero]
  have hcl_eq : μ (closure B) = μ B := by
    have hsub : closure B ⊆ interior B ∪ frontier B := by
      intro x hx
      by_cases hxi : x ∈ interior B
      · exact Or.inl hxi
      · exact Or.inr ⟨hx, hxi⟩
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc μ (closure B) ≤ μ (interior B ∪ frontier B) := measure_mono hsub
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ B := by rw [hfront, add_zero, hint_eq]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc μ B = μ (interior B) := hint_eq.symm
      _ ≤ Filter.liminf (fun k => μ_seq k (interior B)) atTop := h2.2 (interior B) isOpen_interior
      _ ≤ Filter.liminf (fun k => μ_seq k B) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => measure_mono interior_subset)
  · calc Filter.limsup (fun k => μ_seq k B) atTop
        ≤ Filter.limsup (fun k => μ_seq k (closure B)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k => measure_mono subset_closure)
      _ ≤ μ (closure B) := h2.1 (closure B) hcl_compact
      _ = μ B := hcl_eq

private lemma mono_le_of_lt_succ {N : ℕ} {t : ℕ → ℝ} (ht : ∀ i < N, t i < t (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (ht m (by omega)).le

private lemma mono_lt_of_lt_succ {N : ℕ} {t : ℕ → ℝ} (ht : ∀ i < N, t i < t (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) : t i < t j := by
  have h1 : t i < t (i + 1) := ht i (by omega)
  have h2 : t (i + 1) ≤ t j := mono_le_of_lt_succ ht (Nat.succ_le_of_lt hij) hj
  exact lt_of_lt_of_le h1 h2

private lemma integral_bounds_step
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasureOnCompacts ν]
    {f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ}
    (hf0 : ∀ x, 0 ≤ f x) {R : ℝ} (hR : tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R)
    {N : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : ∀ i < N, t i < t (i + 1))
    (hf_lt : ∀ x, f x < t N) :
    let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => f ⁻¹' Ico (t i) (t (i + 1))
    (∑ i ∈ Finset.Ico 1 N, t i * ν.real (B i)) ≤ ∫ x, f x ∂ν ∧
      ∫ x, f x ∂ν ≤ (∑ i ∈ Finset.Ico 1 N, t (i + 1) * ν.real (B i)) +
        t 1 * ν.real (ball 0 R) := by
  intro B
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i =>
    f.continuous.measurable measurableSet_Ico
  have hB_sub : ∀ i ∈ Finset.Ico 1 N, B i ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro i hi x hx
    have hti_pos : 0 < t i := by
      have hi1 : 0 < i := lt_of_lt_of_le zero_lt_one (Finset.mem_Ico.mp hi).1
      have hiN : i ≤ N := (Finset.mem_Ico.mp hi).2.le
      linarith [ht0, mono_lt_of_lt_succ ht_mono hi1 hiN]
    have hfx_ne : f x ≠ 0 := ne_of_gt (lt_of_lt_of_le hti_pos hx.1)
    exact hR (subset_tsupport f hfx_ne)
  have hball_fin : ν (ball (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hB_fin : ∀ i ∈ Finset.Ico 1 N, ν (B i) < ⊤ := fun i hi =>
    (measure_mono (hB_sub i hi)).trans_lt hball_fin
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 N) : Set ℕ) B := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : t (i + 1) ≤ t j :=
        mono_le_of_lt_succ ht_mono (Nat.succ_le_of_lt hlt) (Finset.mem_Ico.mp hj).2.le
      linarith [hxi.2, hxj.1]
    · have hle : t (j + 1) ≤ t i :=
        mono_le_of_lt_succ ht_mono (Nat.succ_le_of_lt hgt) (Finset.mem_Ico.mp hi).2.le
      linarith [hxj.2, hxi.1]
  have hint_ind_B : ∀ i ∈ Finset.Ico 1 N, ∀ c : ℝ,
      Integrable ((B i).indicator (fun _ => c)) ν := fun i hi c =>
    (integrableOn_const (hs := (hB_fin i hi).ne)).integrable_indicator (hB_meas i)
  have hint_ind_ball : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun _ => t 1)) ν :=
    (integrableOn_const (hs := hball_fin.ne)).integrable_indicator isOpen_ball.measurableSet
  constructor
  · let g_lo : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      ∑ i ∈ Finset.Ico 1 N, (B i).indicator (fun _ => t i) x
    have hg_lo_int : Integrable g_lo ν :=
      integrable_finsetSum _ fun i hi => hint_ind_B i hi (t i)
    have hg_lo_le : ∀ x, g_lo x ≤ f x := by
      intro x
      by_cases hx : ∃ i ∈ Finset.Ico 1 N, x ∈ B i
      · rcases hx with ⟨i₀, hi₀, hxi₀⟩
        have hsum : g_lo x = t i₀ := by
          simp only [g_lo]
          rw [Finset.sum_eq_single i₀]
          · exact indicator_of_mem hxi₀ _
          · intro j hj hji
            have hnot : x ∉ B j :=
              Set.disjoint_left.mp (hdisj hi₀ hj hji.symm) hxi₀
            exact indicator_of_notMem hnot _
          · intro hni; exact (hni hi₀).elim
        rw [hsum]
        exact hxi₀.1
      · push Not at hx
        have hsum : g_lo x = 0 := Finset.sum_eq_zero fun i hi =>
          indicator_of_notMem (hx i hi) _
        rw [hsum]
        exact hf0 x
    have hcalc : ∫ x, g_lo x ∂ν = ∑ i ∈ Finset.Ico 1 N, t i * ν.real (B i) := by
      simp only [g_lo]
      rw [integral_finsetSum _ fun i hi => hint_ind_B i hi (t i)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_indicator_const _ (hB_meas i), smul_eq_mul, mul_comm]
    rw [← hcalc]
    exact integral_mono hg_lo_int f.integrable hg_lo_le
  · let g_hi : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      (∑ i ∈ Finset.Ico 1 N, (B i).indicator (fun _ => t (i + 1)) x) +
        (ball 0 R).indicator (fun _ => t 1) x
    have hg_hi_int : Integrable g_hi ν :=
      (integrable_finsetSum _ fun i hi => hint_ind_B i hi (t (i + 1))).add hint_ind_ball
    have ht1_nonneg : 0 ≤ t 1 := by
      by_cases hN : 0 < N
      · linarith [ht0, ht_mono 0 hN]
      · have hfx0 : f 0 < t N := hf_lt 0
        have hN0 : N = 0 := by omega
        subst hN0
        linarith [hf0 0, ht0]
    have hf_le_hi : ∀ x, f x ≤ g_hi x := by
      intro x
      by_cases hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
      · by_cases hlt1 : f x < t 1
        · have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 N, (B i).indicator (fun _ => t (i + 1)) x := by
            refine Finset.sum_nonneg fun i hi => ?_
            by_cases hxi : x ∈ B i
            · rw [indicator_of_mem hxi]
              have hti_pos : 0 ≤ t (i + 1) := by
                have hiN : i < N := (Finset.mem_Ico.mp hi).2
                linarith [hf0 x, hxi.2]
              exact hti_pos
            · rw [indicator_of_notMem hxi]
          simp only [g_hi, indicator_of_mem hx_ball]
          linarith
        · push Not at hlt1
          have hmem : ∃ i ∈ Finset.Ico 1 N, x ∈ B i := by
            have hex : ∃ m, 1 ≤ m ∧ m < N ∧ t m ≤ f x := by
              have hN1 : 1 < N := by
                by_contra hle
                have hN_le : N ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN_le with rfl | rfl
                · linarith [hf_lt x, hf0 x, ht0]
                · linarith [hf_lt x, hlt1]
              exact ⟨1, le_rfl, hN1, hlt1⟩
            let S := (Finset.Ico 1 N).filter (fun m => t m ≤ f x)
            have hS_ne : S.Nonempty := by
              rcases hex with ⟨m, hm1, hmN, htm⟩
              exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hmN⟩, htm⟩⟩
            let i₀ := S.max' hS_ne
            have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS_ne
            have hi₀_Ico : i₀ ∈ Finset.Ico 1 N := (Finset.mem_filter.mp hi₀_mem).1
            have hi₀_le : t i₀ ≤ f x := (Finset.mem_filter.mp hi₀_mem).2
            have hi₀_lt : f x < t (i₀ + 1) := by
              by_cases hlast : i₀ + 1 = N
              · rw [hlast]; exact hf_lt x
              · by_contra hge
                push Not at hge
                have hsucc_mem : i₀ + 1 ∈ S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
                    ⟨by omega, by have := (Finset.mem_Ico.mp hi₀_Ico).2; omega⟩, hge⟩
                have hle_max := Finset.le_max' S (i₀ + 1) hsucc_mem
                omega
            exact ⟨i₀, hi₀_Ico, hi₀_le, hi₀_lt⟩
          rcases hmem with ⟨i₀, hi₀, hxi₀⟩
          have hsum : (∑ i ∈ Finset.Ico 1 N, (B i).indicator (fun _ => t (i + 1)) x) =
              t (i₀ + 1) := by
            rw [Finset.sum_eq_single i₀]
            · exact indicator_of_mem hxi₀ _
            · intro j hj hji
              have hnot : x ∉ B j :=
                Set.disjoint_left.mp (hdisj hi₀ hj hji.symm) hxi₀
              exact indicator_of_notMem hnot _
            · intro hni; exact (hni hi₀).elim
          simp only [g_hi, hsum, indicator_of_mem hx_ball]
          linarith [hxi₀.2]
      · have hfx0 : f x = 0 := by
          by_contra hne
          exact hx_ball (hR (subset_tsupport f hne))
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 N, (B i).indicator (fun _ => t (i + 1)) x := by
          refine Finset.sum_nonneg fun i hi => ?_
          by_cases hxi : x ∈ B i
          · rw [indicator_of_mem hxi]; linarith [hf0 x, hxi.2]
          · rw [indicator_of_notMem hxi]
        simp only [g_hi, hfx0, indicator_of_notMem hx_ball, add_zero]
        exact hsum_nn
    have hcalc : ∫ x, g_hi x ∂ν =
        (∑ i ∈ Finset.Ico 1 N, t (i + 1) * ν.real (B i)) + t 1 * ν.real (ball 0 R) := by
      simp only [g_hi]
      rw [integral_add (integrable_finsetSum _ fun i hi => hint_ind_B i hi (t (i + 1)))
          hint_ind_ball,
        integral_finsetSum _ fun i hi => hint_ind_B i hi (t (i + 1)),
        integral_indicator_const _ isOpen_ball.measurableSet, smul_eq_mul, mul_comm (ν.real _)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_indicator_const _ (hB_meas i), smul_eq_mul, mul_comm]
    rw [← hcalc]
    exact integral_mono f.integrable hg_hi_int hf_le_hi

private lemma imp_3_1_nonneg {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)]
    (h3 : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → Bornology.IsBounded B →
      μ (frontier B) = 0 → Tendsto (fun k => μ_seq k B) atTop (𝓝 (μ B)))
    (f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun k => ∫ x, f x ∂(μ_seq k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  have hR₀_pos : 0 < max R₀ 1 := by positivity
  let R₁ := max R₀ 1
  have htsupp_R₁ : tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R₁ :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨R, hR_Ioo, hR_sphere⟩ := exists_mem_Ioo_measure_zero
    (ν := μ) (S := closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₁ + 1))
    (isCompact_closedBall _ _).measure_lt_top
    (g := fun x => ‖x‖) continuous_norm.measurable
    (a := R₁) (b := R₁ + 1) (by linarith)
    (fun r hr x hx => by
      simp only [mem_preimage, mem_singleton_iff] at hx
      rw [mem_closedBall, dist_zero_right, hx]
      exact hr.2.le)
  have hR_sub : tsupport f ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    htsupp_R₁.trans (ball_subset_ball hR_Ioo.1.le)
  have hR_front : μ (frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) = 0 := by
    refine measure_mono_null ?_ hR_sphere
    intro x hx
    have hcl : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      closure_ball_subset_closedBall hx.1
    have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      simpa [isOpen_ball.interior_eq] using hx.2
    simp only [mem_preimage, mem_singleton_iff]
    rw [mem_closedBall, dist_zero_right] at hcl
    rw [mem_ball, dist_zero_right, not_lt] at hnot
    exact le_antisymm hcl hnot
  have hball_tendsto_enn : Tendsto (fun k => μ_seq k (ball 0 R)) atTop (𝓝 (μ (ball 0 R))) :=
    h3 (ball 0 R) isOpen_ball.measurableSet isBounded_ball hR_front
  have hball_fin : μ (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hball_tendsto : Tendsto (fun k => (μ_seq k).real (ball 0 R)) atTop (𝓝 (μ.real (ball 0 R))) :=
    (ENNReal.tendsto_toReal hball_fin).comp hball_tendsto_enn
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM_nn : 0 ≤ max M 1 := by positivity
  let M' := max M 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (μ.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((M' + h) / h)
  have hN_pos : 1 ≤ N := by
    have : 1 < (M' + h) / h := by
      rw [one_lt_div hh_pos]
      linarith [le_max_right M (1 : ℝ)]
    have h1 : (1 : ℝ) < (N : ℝ) := this.trans hN
    exact_mod_cast h1.le
  have hchoose : ∀ i : ℕ, ∃ t_val : ℝ,
      (i = 0 → t_val = 0) ∧
      (0 < i → t_val ∈ Ioo ((i : ℝ) * h - h / 2) ((i : ℝ) * h) ∧ μ (f ⁻¹' {t_val}) = 0) := by
    intro i
    by_cases hi : i = 0
    · exact ⟨0, fun _ => rfl, fun hpos => (Nat.ne_of_gt hpos hi).elim⟩
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
      have hlo_pos : 0 < (i : ℝ) * h - h / 2 := by
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi_pos
        nlinarith
      obtain ⟨tv, htv_Ioo, htv_zero⟩ := exists_mem_Ioo_measure_zero
        (ν := μ) (S := ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (lt_top_iff_ne_top.mpr hball_fin)
        f.continuous.measurable
        (a := (i : ℝ) * h - h / 2) (b := (i : ℝ) * h) (by linarith)
        (fun s hs x hx => by
          simp only [mem_preimage, mem_singleton_iff] at hx
          have hfx : f x = s := hx
          have hfx_ne : f x ≠ 0 := ne_of_gt (by linarith [hs.1, hlo_pos, hfx])
          exact hR_sub (subset_tsupport f hfx_ne))
      exact ⟨tv, fun h0 => (hi h0).elim, fun _ => ⟨htv_Ioo, htv_zero⟩⟩
  choose t ht0_fn ht_pos using hchoose
  have ht0 : t 0 = 0 := ht0_fn 0 rfl
  have hh_eq : h = δ / 2 := rfl
  have ht_mono : ∀ i < N, t i < t (i + 1) := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      have h1 := (ht_pos 1 (by omega)).1.1
      rw [ht0]
      push_cast at h1
      linarith
    · have h1 := (ht_pos i (Nat.pos_of_ne_zero hi)).1.2
      have h2 := (ht_pos (i + 1) (by omega)).1.1
      push_cast at h2
      linarith
  have ht_gap : ∀ i, 1 ≤ i → t (i + 1) - t i < δ := by
    intro i hi
    have h1 := (ht_pos i hi).1.1
    have h2 := (ht_pos (i + 1) (by omega)).1.2
    push_cast at h2
    linarith [hh_eq]
  have ht1_lt : t 1 < δ := by
    have h1 := (ht_pos 1 (by omega)).1.2
    push_cast at h1
    linarith [hh_eq]
  have hf_lt : ∀ x, f x < t N := by
    intro x
    have h1 := (ht_pos N (by omega)).1.1
    have h2 : M' + h < (N : ℝ) * h := (div_lt_iff₀ hh_pos).mp hN
    have hfx_le : f x ≤ M' := by
      have hnx := hM x
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] at hnx
      exact hnx.trans (le_max_left M 1)
    linarith
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => f ⁻¹' Ico (t i) (t (i + 1))
  have hB_tendsto : ∀ i ∈ Finset.Ico 1 N,
      Tendsto (fun k => (μ_seq k).real (B i)) atTop (𝓝 (μ.real (B i))) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hti_pos : 0 < t i := by
      have h1 := (ht_pos i hi1).1.1
      have hi_r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      nlinarith
    have hB_sub : B i ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R := fun x hx =>
      hR_sub (subset_tsupport f (ne_of_gt (lt_of_lt_of_le hti_pos hx.1)))
    have hB_front : μ (frontier (B i)) = 0 := by
      have hsub_f : frontier (B i) ⊆ f ⁻¹' {t i} ∪ f ⁻¹' {t (i + 1)} := by
        intro x hx
        have hcl : f x ∈ Icc (t i) (t (i + 1)) := by
          have : closure (B i) ⊆ f ⁻¹' Icc (t i) (t (i + 1)) :=
            closure_minimal (preimage_mono Ico_subset_Icc_self)
              (isClosed_Icc.preimage f.continuous)
          exact this hx.1
        have hnot_oo : f x ∉ Ioo (t i) (t (i + 1)) := by
          intro hoo
          have hsub_int : f ⁻¹' Ioo (t i) (t (i + 1)) ⊆ interior (B i) :=
            interior_maximal (preimage_mono Ioo_subset_Ico_self)
              (isOpen_Ioo.preimage f.continuous)
          exact hx.2 (hsub_int hoo)
        simp only [mem_union, mem_preimage, mem_singleton_iff]
        rcases eq_or_lt_of_le hcl.1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hcl.2 with h2 | h2
          · exact Or.inr h2
          · exact (hnot_oo ⟨h1, h2⟩).elim
      refine measure_mono_null hsub_f ?_
      exact measure_union_null (ht_pos i hi1).2 (ht_pos (i + 1) (by omega)).2
    have hB_enn := h3 (B i) (f.continuous.measurable measurableSet_Ico)
      (isBounded_ball.subset hB_sub) hB_front
    have hB_fin : μ (B i) ≠ ⊤ := ((measure_mono hB_sub).trans_lt
      (lt_top_iff_ne_top.mpr hball_fin)).ne
    exact (ENNReal.tendsto_toReal hB_fin).comp hB_enn
  have hsum_lo : Tendsto (fun k => ∑ i ∈ Finset.Ico 1 N, t i * (μ_seq k).real (B i)) atTop
      (𝓝 (∑ i ∈ Finset.Ico 1 N, t i * μ.real (B i))) :=
    tendsto_finsetSum _ fun i hi => (hB_tendsto i hi).const_mul (t i)
  have hsum_hi : Tendsto
      (fun k => (∑ i ∈ Finset.Ico 1 N, t (i + 1) * (μ_seq k).real (B i)) +
        t 1 * (μ_seq k).real (ball 0 R)) atTop
      (𝓝 ((∑ i ∈ Finset.Ico 1 N, t (i + 1) * μ.real (B i)) + t 1 * μ.real (ball 0 R))) :=
    (tendsto_finsetSum _ fun i hi => (hB_tendsto i hi).const_mul (t (i + 1))).add
      (hball_tendsto.const_mul (t 1))
  have hμ_bounds := integral_bounds_step μ hf0 hR_sub ht0 ht_mono hf_lt
  have hsum_B_le : (∑ i ∈ Finset.Ico 1 N, μ.real (B i)) ≤ μ.real (ball 0 R) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 N) : Set ℕ) B := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : t (i + 1) ≤ t j :=
          mono_le_of_lt_succ ht_mono (Nat.succ_le_of_lt hlt) (Finset.mem_Ico.mp hj).2.le
        linarith [hxi.2, hxj.1]
      · have hle : t (j + 1) ≤ t i :=
          mono_le_of_lt_succ ht_mono (Nat.succ_le_of_lt hgt) (Finset.mem_Ico.mp hi).2.le
        linarith [hxj.2, hxi.1]
    have hsub_u : (⋃ i ∈ Finset.Ico 1 N, B i) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      refine iUnion₂_subset fun i hi x hx => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hti_pos : 0 < t i := by
        have h1 := (ht_pos i hi1).1.1
        have hi_r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        nlinarith
      exact hR_sub (subset_tsupport f (ne_of_gt (lt_of_lt_of_le hti_pos hx.1)))
    have hfin_i : ∀ i ∈ Finset.Ico 1 N, μ (B i) ≠ ⊤ := fun i hi =>
      ((measure_mono (subset_trans (subset_biUnion_of_mem hi) hsub_u)).trans_lt
        (lt_top_iff_ne_top.mpr hball_fin)).ne
    rw [← measureReal_biUnion_finset hdisj (fun i _ => f.continuous.measurable measurableSet_Ico)
        hfin_i]
    exact measureReal_mono hsub_u hball_fin
  have hgap_bound :
      ((∑ i ∈ Finset.Ico 1 N, t (i + 1) * μ.real (B i)) + t 1 * μ.real (ball 0 R)) -
        (∑ i ∈ Finset.Ico 1 N, t i * μ.real (B i)) ≤ 2 * δ * μ.real (ball 0 R) := by
    have hdiff : (∑ i ∈ Finset.Ico 1 N, t (i + 1) * μ.real (B i)) -
        (∑ i ∈ Finset.Ico 1 N, t i * μ.real (B i)) =
        ∑ i ∈ Finset.Ico 1 N, (t (i + 1) - t i) * μ.real (B i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h1 : ∑ i ∈ Finset.Ico 1 N, (t (i + 1) - t i) * μ.real (B i) ≤
        δ * ∑ i ∈ Finset.Ico 1 N, μ.real (B i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (ht_gap i (Finset.mem_Ico.mp hi).1).le measureReal_nonneg
    have h2 : δ * ∑ i ∈ Finset.Ico 1 N, μ.real (B i) ≤ δ * μ.real (ball 0 R) :=
      mul_le_mul_of_nonneg_left hsum_B_le hδ_pos.le
    have h3' : t 1 * μ.real (ball 0 R) ≤ δ * μ.real (ball 0 R) :=
      mul_le_mul_of_nonneg_right ht1_lt.le measureReal_nonneg
    linarith
  have h2δ_lt : 2 * δ * μ.real (ball 0 R) < 2 * ε / 3 := by
    have hpos : 0 < μ.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) + 1 := by positivity
    have hlt1 : μ.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) <
        μ.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) + 1 := lt_add_one _
    calc 2 * δ * μ.real (ball 0 R)
        < 2 * δ * (μ.real (ball 0 R) + 1) := by nlinarith
      _ = 2 * ε / 3 := by
          simp only [δ]
          field_simp [hpos.ne']
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hsum_lo (ε / 3) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hsum_hi (ε / 3) (by linarith)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hk1 := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
  have hk2 := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
  rw [Real.dist_eq, abs_lt] at hk1 hk2
  have hk_bounds := integral_bounds_step (μ_seq k) hf0 hR_sub ht0 ht_mono hf_lt
  dsimp only at hμ_bounds hk_bounds
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hμ_bounds.1, hμ_bounds.2, hk_bounds.1, hk_bounds.2]

private lemma imp_3_1 {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)]
    (h3 : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → Bornology.IsBounded B →
      μ (frontier B) = 0 → Tendsto (fun k => μ_seq k B) atTop (𝓝 (μ B))) :
    ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      Tendsto (fun k => ∫ x, f x ∂(μ_seq k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  intro f
  let fp : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ :=
    ⟨⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩,
      HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx =>
        subset_tsupport f fun h0 => hx (by simp [h0])⟩
  let fm : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ :=
    ⟨⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩,
      HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx =>
        subset_tsupport f fun h0 => hx (by simp [h0])⟩
  have hfp := imp_3_1_nonneg h3 fp (fun x => le_max_right _ _)
  have hfm := imp_3_1_nonneg h3 fm (fun x => le_max_right _ _)
  have hdecomp : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), [IsFiniteMeasureOnCompacts ν] →
      ∫ x, f x ∂ν = (∫ x, fp x ∂ν) - ∫ x, fm x ∂ν := by
    intro ν _
    rw [← integral_sub fp.integrable fm.integrable]
    congr 1
    ext x
    simp only [fp, fm, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  simp_rw [hdecomp]
  exact hfp.sub hfm

end Helpers

/-- **Evans–Gariepy Theorem 1.40 (printed p. 65): Equivalent characterizations of weak convergence
of Radon measures on `ℝⁿ`.**

For Borel measures `μ, μ_k` on `EuclideanSpace ℝ (Fin n)` that are finite on compact sets
(equivalently, Radon measures on `ℝⁿ`), the following three conditions are equivalent:
1. `∫ f dμ_k → ∫ f dμ` for every `f ∈ C_c(ℝⁿ, ℝ)`.
2. `lim sup_k μ_k(K) ≤ μ(K)` for every compact `K ⊆ ℝⁿ` and `μ(U) ≤ lim inf_k μ_k(U)` for every
   open `U ⊆ ℝⁿ`.
3. `μ_k(B) → μ(B)` for every bounded Borel set `B ⊆ ℝⁿ` with `μ(∂B) = 0`. -/
theorem radon_weak_convergence_tfae {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)] :
    List.TFAE [
      ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun k => ∫ x, f x ∂(μ_seq k)) atTop (𝓝 (∫ x, f x ∂μ)),
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
          Filter.limsup (fun k => μ_seq k K) atTop ≤ μ K) ∧
        (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
          μ U ≤ Filter.liminf (fun k => μ_seq k U) atTop),
      ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → Bornology.IsBounded B →
        μ (frontier B) = 0 → Tendsto (fun k => μ_seq k B) atTop (𝓝 (μ B))
    ] := by
  tfae_have 1 → 2 := imp_1_2
  tfae_have 2 → 3 := imp_2_3
  tfae_have 3 → 1 := imp_3_1
  tfae_finish

end AnalysisBase.Lp
