/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Narrow Convergence of Probability Measures and Prokhorov's Theorem

This module provides foundational results on the space `MeasureTheory.ProbabilityMeasure X` of Borel
probability measures equipped with the topology of narrow (weak) convergence:

* `AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet`: Prokhorov's theorem on a Polish
  space — a set of Borel probability measures has compact closure for narrow convergence if and only
  if it is tight.
* `AnalysisBase.Transport.compactSpace_probabilityMeasure`: on a compact metric space, the space of
  Borel probability measures is narrowly compact.
* `AnalysisBase.Transport.lowerSemicontinuous_integral_narrow`: for a lower semicontinuous function
  `f : X → EReal` bounded below by a real constant on a metric space `X`, the extended Lebesgue
  integral functional `μ ↦ ∫ f dμ` is narrowly lower semicontinuous on `ProbabilityMeasure X`.
-/

open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Transport

/-- **Prokhorov's theorem**: on a Polish space `X`, a set `S` of Borel probability measures is
relatively compact for the topology of narrow convergence (`IsCompact (closure S)`) if and only if
the corresponding set of measures is tight (`IsTightMeasureSet`). -/
theorem isCompact_closure_iff_isTightMeasureSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set (ProbabilityMeasure X)} :
    IsCompact (closure S) ↔
      IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
  let _ := upgradeIsCompletelyMetrizable X
  exact ⟨isTightMeasureSet_of_isCompact_closure, isCompact_closure_of_isTightMeasureSet⟩

/-- On a compact metric space `X`, the space `ProbabilityMeasure X` of Borel probability measures
equipped with the topology of narrow convergence is compact. -/
theorem compactSpace_probabilityMeasure (X : Type*)
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompactSpace (ProbabilityMeasure X) :=
  inferInstance

section LowerSemicontinuousIntegral

/-- Dyadic step-function approximation from below using strict superlevel sets, so that each level
set is open whenever `g` is lower semicontinuous. -/
private noncomputable def dyadicOpenApprox {X : Type*} (g : X → ℝ≥0∞) (n : ℕ) (x : X) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ *
    ∑ k ∈ Finset.range (n * 2 ^ n),
      ({y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y}).indicator (fun _ => (1 : ℝ≥0∞)) x

private lemma dyadicOpenApprox_eq_card {X : Type*} (g : X → ℝ≥0∞) (n : ℕ) (x : X) :
    dyadicOpenApprox g n x =
      (((Finset.range (n * 2 ^ n)).filter
        (fun k => ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x)).card : ℝ≥0∞) /
        (2 : ℝ≥0∞) ^ n := by
  simp only [dyadicOpenApprox, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole,
    div_eq_mul_inv, mul_comm]

private lemma dyadicOpenApprox_le {X : Type*} (g : X → ℝ≥0∞) (n : ℕ) (x : X) :
    dyadicOpenApprox g n x ≤ g x := by
  rw [dyadicOpenApprox_eq_card]
  set A := (Finset.range (n * 2 ^ n)).filter
    (fun k => ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x)
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  · let m := A.max' hA
    have hm_mem : m ∈ A := A.max'_mem hA
    have hm_lt : ((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x := (Finset.mem_filter.mp hm_mem).2
    have hsub : A ⊆ Finset.range (m + 1) := by
      intro k hk
      exact Finset.mem_range_succ_iff.mpr (A.le_max' k hk)
    have hcard : A.card ≤ m + 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hcard_enn : (A.card : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard
    exact (ENNReal.div_le_div_right hcard_enn ((2 : ℝ≥0∞) ^ n)).trans hm_lt.le

private lemma dyadicOpenApprox_mono {X : Type*} (g : X → ℝ≥0∞) (x : X) :
    Monotone (fun n => dyadicOpenApprox g n x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [dyadicOpenApprox_eq_card]
  set A₀ := (Finset.range (n * 2 ^ n)).filter
    (fun k => ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x)
  set A₁ := (Finset.range ((n + 1) * 2 ^ (n + 1))).filter
    (fun k => ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) < g x)
  have htwo_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htwo_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hcard : 2 * A₀.card ≤ A₁.card := by
    let emb : ℕ × Bool → ℕ := fun p => 2 * p.1 + cond p.2 1 0
    have hinj : Function.Injective emb := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;>
        simp only [emb, Bool.cond_false, Bool.cond_true, Prod.mk.injEq, and_true] at h ⊢ <;> omega
    have hmaps : (A₀ ×ˢ (Finset.univ : Finset Bool)).image emb ⊆ A₁ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨⟨k, b⟩, hkb, rfl⟩
      have hk : k ∈ A₀ := (Finset.mem_product.mp hkb).1
      have hk_range : k < n * 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk_lt : ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have hb : cond b 1 0 ≤ 1 := by cases b <;> simp
        calc 2 * k + cond b 1 0
            < 2 * (n * 2 ^ n) := by omega
          _ = n * 2 ^ (n + 1) := by ring
          _ ≤ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ n)
      · have hnum : ((2 * k + cond b 1 0 + 1 : ℕ) : ℝ≥0∞) ≤ ((2 * (k + 1) : ℕ) : ℝ≥0∞) := by
          have hnat : 2 * k + cond b 1 0 + 1 ≤ 2 * (k + 1) := by
            cases b
            · simp
            · simp; omega
          exact Nat.cast_le.mpr hnat
        calc ((2 * k + cond b 1 0 + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)
            ≤ ((2 * (k + 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) :=
              ENNReal.div_le_div_right hnum _
          _ = ((2 : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)) / ((2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n) := by
              rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']
          _ = ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n :=
              ENNReal.mul_div_mul_left _ _ htwo_ne_zero htwo_ne_top
          _ < g x := hk_lt
    calc 2 * A₀.card
        = (A₀ ×ˢ (Finset.univ : Finset Bool)).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      _ = ((A₀ ×ˢ (Finset.univ : Finset Bool)).image emb).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ A₁.card := Finset.card_le_card hmaps
  calc (A₀.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n
      = ((2 : ℝ≥0∞) * (A₀.card : ℝ≥0∞)) / ((2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n) :=
          (ENNReal.mul_div_mul_left _ _ htwo_ne_zero htwo_ne_top).symm
    _ = ((2 * A₀.card : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']
    _ ≤ (A₁.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) :=
          ENNReal.div_le_div_right (by exact_mod_cast hcard) _

private lemma iSup_dyadicOpenApprox {X : Type*} (g : X → ℝ≥0∞) (x : X) :
    (⨆ n, dyadicOpenApprox g n x) = g x := by
  refine le_antisymm (iSup_le fun n => dyadicOpenApprox_le g n x) ?_
  refine le_of_forall_lt fun r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact (not_top_lt hr).elim
  lift r to ℝ≥0 using hr_top
  obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hq_sub : 0 < (q : ℝ) - (r : ℝ) := sub_pos.mpr (by exact_mod_cast hq1)
  have h_tendsto : Tendsto (fun n : ℕ => ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div_pow] using h0
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_tendsto.eventually (gt_mem_nhds hq_sub))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (q : ℝ)
  let n := max N₁ (max N₂ 1)
  have hn₁ : N₁ ≤ n := le_max_left _ _
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_ne_zero : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow_ne_top : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hstep_lt : (1 : ℝ) / (2 : ℝ) ^ n < (q : ℝ) - (r : ℝ) := hN₁ n hn₁
  let m := ⌊(q : ℝ) * (2 : ℝ) ^ n⌋₊
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := q.coe_nonneg
  have hm_le : (m : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
  have hlt_m_succ : (q : ℝ) * (2 : ℝ) ^ n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_bound : m ≤ n * 2 ^ n := by
    have : (m : ℝ) ≤ ((n * 2 ^ n : ℕ) : ℝ) := by
      calc (m : ℝ)
          ≤ (q : ℝ) * (2 : ℝ) ^ n := hm_le
        _ ≤ (N₂ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hN₂ hpow_pos.le
        _ ≤ (n : ℝ) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hn₂) hpow_pos.le
        _ = ((n * 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast this
  set A := (Finset.range (n * 2 ^ n)).filter
    (fun k => ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g x)
  have hsub : Finset.range m ⊆ A := by
    intro k hk
    have hk_lt_m : k < m := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hk_lt_m.trans_le hm_bound), ?_⟩
    have hk_le_q : ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n ≤ (q : ℝ≥0∞) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ n := by
        calc ((k + 1 : ℕ) : ℝ)
            ≤ (m : ℝ) := by exact_mod_cast hk_lt_m
          _ ≤ (q : ℝ) * (2 : ℝ) ^ n := hm_le
      rw [ENNReal.div_le_iff_le_mul (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top)]
      calc ((k + 1 : ℕ) : ℝ≥0∞)
          = ENNReal.ofReal ((k + 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast (k + 1)).symm
        _ ≤ ENNReal.ofReal ((q : ℝ) * (2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hk1_le
        _ = (q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n := by
            rw [ENNReal.ofReal_mul hq_nonneg, ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    exact hk_le_q.trans_lt hq2
  have hm_le_card : m ≤ A.card := by
    simpa using Finset.card_le_card hsub
  have hm_le_card_enn : (m : ℝ≥0∞) ≤ (A.card : ℝ≥0∞) := Nat.cast_le.mpr hm_le_card
  have hr_lt_div : (r : ℝ≥0∞) < (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
    have hr_real : (r : ℝ) < (m : ℝ) / (2 : ℝ) ^ n := by
      have : (q : ℝ) - (1 : ℝ) / (2 : ℝ) ^ n < (m : ℝ) / (2 : ℝ) ^ n := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow_pos]
        exact hlt_m_succ
      linarith
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top)]
    have hr_mul : (r : ℝ) * (2 : ℝ) ^ n < (m : ℝ) := (lt_div_iff₀ hpow_pos).mp hr_real
    have hm_pos : (0 : ℝ) < (m : ℝ) :=
      lt_of_le_of_lt (mul_nonneg r.coe_nonneg hpow_pos.le) hr_mul
    calc (r : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n
        = ENNReal.ofReal ((r : ℝ) * (2 : ℝ) ^ n) := by
            rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
      _ < ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hr_mul
      _ = (m : ℝ≥0∞) := ENNReal.ofReal_natCast m
  refine lt_iSup_iff.mpr ⟨n, ?_⟩
  rw [dyadicOpenApprox_eq_card]
  exact hr_lt_div.trans_le (ENNReal.div_le_div_right hm_le_card_enn ((2 : ℝ≥0∞) ^ n))

private lemma lowerSemicontinuous_measure_open {X : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {G : Set X} (hG : IsOpen G) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) G) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro μ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG

private lemma lowerSemicontinuous_lintegral_ennreal {X : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X => ∫⁻ x, g x ∂(μ : Measure X)) := by
  have hopen : ∀ (n k : ℕ), IsOpen {y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y} :=
    fun n k => hg.isOpen_preimage (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)
  have hmeas_ind : ∀ (n k : ℕ), Measurable
      (({y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y}).indicator
        (fun _ : X => (1 : ℝ≥0∞))) :=
    fun n k => measurable_const.indicator (hopen n k).measurableSet
  have hmeas_approx : ∀ n, Measurable (dyadicOpenApprox g n) := by
    intro n
    unfold dyadicOpenApprox
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun k _ => hmeas_ind n k
  have hlintegral_eq : ∀ μ : ProbabilityMeasure X,
      ∫⁻ x, g x ∂(μ : Measure X) = ⨆ n, ∫⁻ x, dyadicOpenApprox g n x ∂(μ : Measure X) := by
    intro μ
    rw [← lintegral_iSup hmeas_approx (fun n₁ n₂ hn x => dyadicOpenApprox_mono g x hn)]
    congr with x
    exact (iSup_dyadicOpenApprox g x).symm
  simp_rw [hlintegral_eq]
  refine lowerSemicontinuous_iSup fun n => ?_
  have hstep : ∀ μ : ProbabilityMeasure X,
      ∫⁻ x, dyadicOpenApprox g n x ∂(μ : Measure X) =
        ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ k ∈ Finset.range (n * 2 ^ n),
          (μ : Measure X) {y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y} := by
    intro μ
    unfold dyadicOpenApprox
    have hsum_meas : Measurable (fun x : X =>
        ∑ k ∈ Finset.range (n * 2 ^ n),
          ({y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y}).indicator
            (fun _ : X => (1 : ℝ≥0∞)) x) :=
      Finset.measurable_sum _ fun k _ => hmeas_ind n k
    rw [lintegral_const_mul (((2 : ℝ≥0∞) ^ n)⁻¹) hsum_meas]
    congr 1
    rw [lintegral_finsetSum (Finset.range (n * 2 ^ n)) (fun k _ => hmeas_ind n k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator (hopen n k).measurableSet, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  simp_rw [hstep]
  have hlsc_sum : LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      ∑ k ∈ Finset.range (n * 2 ^ n),
        (μ : Measure X) {y : X | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < g y}) := by
    induction (Finset.range (n * 2 ^ n)) using Finset.induction_on with
    | empty =>
      simpa using lowerSemicontinuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (lowerSemicontinuous_measure_open (hopen n a)).add ih
  exact ENNReal.continuous_const_mul (by simp) |>.comp_lowerSemicontinuous hlsc_sum
    (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le)

private lemma ereal_pos_add_const_eq {z : EReal} {C : ℝ} (hC : 0 ≤ C)
    (hz : ((-C : ℝ) : EReal) ≤ z) :
    z.toENNReal + ENNReal.ofReal C = (z + (C : EReal)).toENNReal + (-z).toENNReal := by
  induction z with
  | bot =>
    exfalso
    exact not_le_of_gt (EReal.bot_lt_coe (-C)) hz
  | top =>
    have htop_add : (⊤ : EReal) + (C : EReal) = ⊤ := EReal.top_add_coe C
    rw [EReal.toENNReal_top, htop_add, EReal.toENNReal_top, EReal.neg_top, EReal.toENNReal_bot,
      add_zero, top_add]
  | coe r =>
    have hrC : 0 ≤ r + C := by
      have : -C ≤ r := EReal.coe_le_coe_iff.mp hz
      linarith
    have h1 : ((r : EReal) + (C : EReal)) = ((r + C : ℝ) : EReal) := (EReal.coe_add r C).symm
    have h2 : -(r : EReal) = ((-r : ℝ) : EReal) := (EReal.coe_neg r).symm
    rw [h1, h2, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    rcases le_or_gt 0 r with hr | hr
    · have hneg : ENNReal.ofReal (-r) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
      rw [hneg, add_zero, ← ENNReal.ofReal_add hr hC]
    · have hpos : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos hr.le
      rw [hpos, zero_add, ← ENNReal.ofReal_add hrC (by linarith)]
      ring_nf

/-- On a metric space `X`, for any lower semicontinuous function `f : X → EReal` bounded below by
a real constant, the extended Lebesgue integral functional
`μ ↦ ∫⁻ x, (f x).toENNReal ∂μ - ∫⁻ x, (-f x).toENNReal ∂μ` taking values in `EReal` is narrowly
lower semicontinuous on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_integral_narrow {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f)
    (hbdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X =>
      ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) := by
  obtain ⟨c, hc⟩ := hbdd
  let C : ℝ := max (-c) 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hbound : ∀ x : X, ((-C : ℝ) : EReal) ≤ f x := by
    intro x
    have hle : -C ≤ c := neg_le.mpr (le_max_left (-c) 0)
    exact (EReal.coe_le_coe_iff.mpr hle).trans (hc x)
  let g : X → ℝ≥0∞ := fun x => (f x + (C : EReal)).toENNReal
  have hg_lsc : LowerSemicontinuous g := by
    intro x r hr
    have hcont : LowerSemicontinuous (fun y : X => f y + (C : EReal)) :=
      hf.add' lowerSemicontinuous_const (fun y => EReal.continuousAt_add (Or.inr (by simp))
        (Or.inr (by simp)))
    have hr_lt : (r : EReal) < f x + (C : EReal) := by
      have h0 : 0 ≤ f x + (C : EReal) := by
        have hmono : ((-C : ℝ) : EReal) + (C : EReal) ≤ f x + (C : EReal) := by
          gcongr
          exact hbound x
        have hzero : ((-C : ℝ) : EReal) + (C : EReal) = 0 := by
          rw [← EReal.coe_add]
          simp
        exact hzero ▸ hmono
      rwa [← EReal.coe_toENNReal h0, EReal.coe_ennreal_lt_coe_ennreal_iff]
    filter_upwards [hcont x (r : EReal) hr_lt] with y hy
    have hlt := EReal.toENNReal_lt_toENNReal (EReal.coe_ennreal_nonneg r) (by simpa using hy)
    rwa [EReal.toENNReal_coe] at hlt
  have hmeas_f : Measurable f := hf.measurable
  have hmeas_pos : Measurable (fun x : X => (f x).toENNReal) :=
    EReal.continuous_toENNReal.measurable.comp hmeas_f
  have hmeas_g : Measurable g := hg_lsc.measurable
  have hfun_eq : ∀ μ : ProbabilityMeasure X,
      ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) -
          ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) =
        ((∫⁻ x, g x ∂(μ : Measure X) : ℝ≥0∞) : EReal) + ((-C : ℝ) : EReal) := by
    intro μ
    have hpt : ∀ x : X, (f x).toENNReal + ENNReal.ofReal C = g x + (-f x).toENNReal :=
      fun x => ereal_pos_add_const_eq hC_nonneg (hbound x)
    have hint_eq : (∫⁻ x, (f x).toENNReal ∂(μ : Measure X)) + ENNReal.ofReal C =
        (∫⁻ x, g x ∂(μ : Measure X)) + (∫⁻ x, (-f x).toENNReal ∂(μ : Measure X)) := by
      calc (∫⁻ x, (f x).toENNReal ∂(μ : Measure X)) + ENNReal.ofReal C
          = (∫⁻ x, (f x).toENNReal ∂(μ : Measure X)) +
              (∫⁻ _ : X, ENNReal.ofReal C ∂(μ : Measure X)) := by
              rw [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ x, ((f x).toENNReal + ENNReal.ofReal C) ∂(μ : Measure X) :=
              (lintegral_add_left hmeas_pos _).symm
        _ = ∫⁻ x, (g x + (-f x).toENNReal) ∂(μ : Measure X) := by
              simp_rw [hpt]
        _ = (∫⁻ x, g x ∂(μ : Measure X)) + (∫⁻ x, (-f x).toENNReal ∂(μ : Measure X)) :=
              lintegral_add_left hmeas_g _
    have hneg_le : ∀ x : X, (-f x).toENNReal ≤ ENNReal.ofReal C := by
      intro x
      have h1 : -f x ≤ (C : EReal) := by
        have hneg := EReal.neg_le_neg_iff.mpr (hbound x)
        simpa [EReal.coe_neg] using hneg
      simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal h1
    have hneg_lt_top : ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) < ⊤ := by
      calc ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X)
          ≤ ∫⁻ _ : X, ENNReal.ofReal C ∂(μ : Measure X) := lintegral_mono hneg_le
        _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.ofReal_lt_top
    set Ipos : ℝ≥0∞ := ∫⁻ x, (f x).toENNReal ∂(μ : Measure X)
    set Ineg : ℝ≥0∞ := ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X)
    set Ig : ℝ≥0∞ := ∫⁻ x, g x ∂(μ : Measure X)
    lift Ineg to ℝ≥0 using hneg_lt_top.ne with ineg
    rcases eq_or_ne Ig ⊤ with hIg | hIg
    · have hIpos : Ipos = ⊤ := by
        by_contra hne
        have hlt : Ipos + ENNReal.ofReal C < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.ofReal_lt_top⟩
        rw [hint_eq, hIg, top_add] at hlt
        exact lt_irrefl ⊤ hlt
      rw [hIpos, hIg]
      change (⊤ : EReal) - ((ineg : ℝ) : EReal) = (⊤ : EReal) + ((-C : ℝ) : EReal)
      simp [sub_eq_add_neg]
    · lift Ig to ℝ≥0 using hIg with ig
      have hIpos_ne_top : Ipos ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hint_eq
        exact absurd hint_eq.symm
          (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩).ne
      lift Ipos to ℝ≥0 using hIpos_ne_top with ipos
      have hreal : (ipos : ℝ) + C = (ig : ℝ) + (ineg : ℝ) := by
        have h_enn : ((ipos : ℝ≥0∞) + ENNReal.ofReal C) = (ig : ℝ≥0∞) + (ineg : ℝ≥0∞) := hint_eq
        have h_nn : ipos + C.toNNReal = ig + ineg :=
          ENNReal.coe_injective (by simpa [ENNReal.ofReal] using h_enn)
        have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h_nn
        simpa [Real.coe_toNNReal C hC_nonneg] using this
      have hgoal : (ipos : ℝ) - (ineg : ℝ) = (ig : ℝ) + (-C) := by linarith
      calc ((ipos : ℝ≥0∞) : EReal) - ((ineg : ℝ≥0∞) : EReal)
          = ((ipos : ℝ) : EReal) - ((ineg : ℝ) : EReal) := by rfl
        _ = (((ipos : ℝ) - (ineg : ℝ) : ℝ) : EReal) := (EReal.coe_sub _ _).symm
        _ = (((ig : ℝ) + (-C) : ℝ) : EReal) := by rw [hgoal]
        _ = ((ig : ℝ) : EReal) + ((-C : ℝ) : EReal) := EReal.coe_add _ _
        _ = ((ig : ℝ≥0∞) : EReal) + ((-C : ℝ) : EReal) := rfl
  simp_rw [hfun_eq]
  have hlsc_Ig : LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      ((∫⁻ x, g x ∂(μ : Measure X) : ℝ≥0∞) : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_lintegral_ennreal hg_lsc)
      (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  exact hlsc_Ig.add' lowerSemicontinuous_const
    (fun _ => EReal.continuousAt_add (Or.inr (by simp)) (Or.inr (by simp)))

end LowerSemicontinuousIntegral

end AnalysisBase.Transport
