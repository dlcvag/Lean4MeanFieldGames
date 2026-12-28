/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.Isodiametric

/-!
# Equivalence of `n`-dimensional Hausdorff measure and Lebesgue measure on `ℝⁿ`

This file formalizes Theorem 2.5 (printed p. 91) of Lawrence C. Evans and Ronald F. Gariepy,
*Measure Theory and Fine Properties of Functions* (revised edition, 2015): on `ℝⁿ`, the
`n`-dimensional Hausdorff measure normalized by `α(n) / 2ⁿ` (where `α(n) = volume (B(0, 1))`)
equals `n`-dimensional Lebesgue measure.

Mathlib defines `μH[n]` without the factor `α(n) / 2ⁿ` and defines `μHE[n]` by scaling `μH[n]`
with the nonconstructive `addHaarScalarFactor volume μH[n]`. Here we identify that exact constant:
* The lower bound `volume ≤ (α(n) / 2ⁿ) • μH[n]` follows from the isodiametric inequality
  (`AnalysisBase.GeometricMeasure.isodiametric_inequality`, proved by Steiner symmetrization),
  rewritten with Mathlib's formula for the volume of the unit ball.
* The upper bound `μH[n] (B(0, 1)) ≤ 2ⁿ` follows from Vitali's covering theorem
  (`Vitali.vitaliFamily`) applied to `B(0, 1)`.
* By uniqueness of Haar measure (`isAddLeftInvariant_eq_smul`), comparing both bounds on `B(0, 1)`
  yields `(volume (ball 0 1) / 2ⁿ) • μH[n] = volume`.

## Main declarations

* `AnalysisBase.Lp.hausdorffMeasure_normalized_eq_volume`: Evans–Gariepy Theorem 2.5
  (printed p. 91).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BigOperators Pointwise

noncomputable section

namespace AnalysisBase.Lp

section Isodiametric

/-- The volume of the unit ball of `EuclideanSpace ℝ (Fin n)`, in the form that
`GeometricMeasure.isodiametric_inequality` uses. -/
private lemma volume_unit_ball_eq {n : ℕ} [NeZero n] :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  rw [EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]

/-- The isodiametric inequality with the constant `α(n) / 2ⁿ`, `α(n)` the volume of the unit ball,
as the Hausdorff-measure comparison uses it. -/
private lemma isodiametric_inequality {n : ℕ} [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n) *
        (Metric.ediam A) ^ n := by
  calc volume A
      ≤ ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *
          (Metric.ediam A / 2) ^ n := AnalysisBase.GeometricMeasure.isodiametric_inequality A
    _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n) *
          (Metric.ediam A) ^ n := by
        rw [volume_unit_ball_eq]
        simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
        ring

end Isodiametric

section VitaliUpper

private lemma iSup_nonempty_ediam_rpow {X : Type*} [PseudoEMetricSpace X]
    {n : ℕ} [NeZero n] (s : Set X) :
    (⨆ (_ : s.Nonempty), (Metric.ediam s) ^ (n : ℝ)) = (Metric.ediam s) ^ (n : ℝ) := by
  by_cases hne : s.Nonempty
  · exact ciSup_const (hι := ⟨hne⟩)
  · have hemp : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simp [ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr (NeZero.pos n))]

private lemma ediam_closedBall_le_two_mul {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Metric.ediam (Metric.closedBall c r) ≤ 2 * ENNReal.ofReal r := by
  refine Metric.ediam_le fun x hx y hy => ?_
  calc edist x y ≤ edist x c + edist c y := edist_triangle x c y
    _ = edist x c + edist y c := by rw [edist_comm c y]
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
        add_le_add
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hx))
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy))
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

private lemma hausdorffMeasure_unit_ball_le (n : ℕ) [NeZero n] :
    (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ (2 : ℝ≥0∞) ^ n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let c_haar : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure E) μH[(n : ℝ)]
  have hc_ne : c_haar ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hvol_eq : (volume : Measure E) = c_haar • (μH[(n : ℝ)] : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul volume μH[(n : ℝ)]
  have hnull : ∀ s : Set E, volume s = 0 → (μH[(n : ℝ)] : Measure E) s = 0 := by
    intro s hs
    rw [hvol_eq, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hs
    exact hs.resolve_left (ENNReal.coe_ne_zero.mpr hc_ne)
  have hdoub : ∀ x : E, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      volume (Metric.closedBall x (3 * r)) ≤ ((3 : ℝ≥0) ^ n) * volume (Metric.closedBall x r) := by
    intro x
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball_of_pos (volume : Measure E) x (by positivity : 0 < 3 * r),
      Measure.addHaar_ball_of_pos (volume : Measure E) x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hr.le,
      ENNReal.ofReal_mul zero_le_three, mul_pow, ENNReal.ofReal_ofNat]
    simp [mul_assoc]
  let vf := Vitali.vitaliFamily (volume : Measure E) ((3 : ℝ≥0) ^ n) hdoub
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ => ?_
  simp_rw [iSup_nonempty_ediam_rpow]
  have hδ_pos : 0 < δ := hδ
  let rmax : ℝ := if δ = ⊤ then 1 else δ.toReal / 2
  have hrmax_pos : 0 < rmax := by
    by_cases ht : δ = ⊤
    · simp [rmax, ht]
    · simp only [rmax, ht, ↓reduceIte]
      exact half_pos (ENNReal.toReal_pos hδ_pos.ne' ht)
  let f : E → Set (Set E) := fun x =>
    {a | ∃ r : ℝ, 0 < r ∧ r ≤ rmax ∧ a = Metric.closedBall x r ∧ Metric.closedBall x r ⊆ ball 0 1}
  have hf_sub : ∀ x ∈ ball (0 : E) 1, f x ⊆ vf.setsAt x := by
    intro x _ a ⟨r, hr, _, ha_eq, _⟩
    subst ha_eq
    refine ⟨isClosed_closedBall, (nonempty_ball.mpr hr).mono ball_subset_interior_closedBall,
      r, Subset.rfl, ?_⟩
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball_of_pos (volume : Measure E) x (by positivity : 0 < 3 * r),
      Measure.addHaar_ball_of_pos (volume : Measure E) x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hr.le,
      ENNReal.ofReal_mul zero_le_three, mul_pow, ENNReal.ofReal_ofNat]
    simp [mul_assoc]
  have hf_fine : ∀ x ∈ ball (0 : E) 1, ∀ ε > (0 : ℝ), ∃ a ∈ f x, a ⊆ closedBall x ε := by
    intro x hx ε hε
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    let r : ℝ := min (min (η / 2) rmax) (ε / 2)
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hη_pos) hrmax_pos) (half_pos hε)
    refine ⟨Metric.closedBall x r, ⟨r, hr_pos, (min_le_left _ _).trans (min_le_right _ _), rfl,
      ?_⟩, ?_⟩
    · refine (closedBall_subset_ball (by
        have h1 : r ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith)).trans hη_sub
    · exact closedBall_subset_closedBall (by linarith [min_le_right (min (η / 2) rmax) (ε / 2)])
  obtain ⟨t, ht_sub, ht_disj, ht_mem, ht_ae⟩ := vf.covering (ball (0 : E) 1) f hf_sub hf_fine
  have ht_cnt : t.Countable := by
    refine ht_disj.countable_of_nonempty_interior fun p hp => ?_
    rcases ht_mem p hp with ⟨r, hr, _, heq, _⟩
    rw [heq]
    exact (nonempty_ball.mpr hr).mono ball_subset_interior_closedBall
  let U : Set E := ⋃ p ∈ t, p.2
  let N : Set E := ball (0 : E) 1 \ U
  have hN_null : (μH[(n : ℝ)] : Measure E) N = 0 := hnull N ht_ae
  have hball_sub : ball (0 : E) 1 ⊆ U ∪ N := fun x hx => by
    by_cases hxu : x ∈ U
    · exact Or.inl hxu
    · exact Or.inr ⟨hx, hxu⟩
  have hN_le : ∀ ε' > 0, ∃ (g : ℕ → Set E), N ⊆ ⋃ i, g i ∧
      (∀ i, Metric.ediam (g i) ≤ δ) ∧ ∑' i, (Metric.ediam (g i)) ^ (n : ℝ) ≤ ε' := by
    intro ε' hε'
    have h0 : (⨅ (s : ℕ → Set E) (_ : N ⊆ ⋃ i, s i) (_ : ∀ i, Metric.ediam (s i) ≤ δ),
        ∑' i, (Metric.ediam (s i)) ^ (n : ℝ)) = 0 := by
      refine le_antisymm ?_ bot_le
      have hμN : (μH[(n : ℝ)] : Measure E) N = 0 := hN_null
      rw [Measure.hausdorffMeasure_apply] at hμN
      simp_rw [iSup_nonempty_ediam_rpow] at hμN
      calc _ ≤ ⨆ d, ⨆ (_ : 0 < d), ⨅ (s : ℕ → Set E) (_ : N ⊆ ⋃ i, s i)
              (_ : ∀ i, Metric.ediam (s i) ≤ d), ∑' i, (Metric.ediam (s i)) ^ (n : ℝ) :=
            le_iSup_of_le δ (le_iSup_of_le hδ le_rfl)
        _ = 0 := hμN
    have hlt : (⨅ (s : ℕ → Set E) (_ : N ⊆ ⋃ i, s i) (_ : ∀ i, Metric.ediam (s i) ≤ δ),
        ∑' i, (Metric.ediam (s i)) ^ (n : ℝ)) < ε' := by rw [h0]; exact hε'
    rcases iInf_lt_iff.mp hlt with ⟨g, hg⟩
    rcases iInf_lt_iff.mp hg with ⟨hcov, hg⟩
    rcases iInf_lt_iff.mp hg with ⟨hdiam, hsum⟩
    exact ⟨g, hcov, hdiam, hsum.le⟩
  have hrad : ∀ p : E × Set E, p ∈ t →
      ∃ r : ℝ, 0 < r ∧ r ≤ rmax ∧ p.2 = Metric.closedBall p.1 r ∧
        Metric.closedBall p.1 r ⊆ ball 0 1 := fun p hp => ht_mem p hp
  have hsum_t : ∑' p : t, (Metric.ediam p.1.2) ^ (n : ℝ) ≤ (2 : ℝ≥0∞) ^ n := by
    have hball_vol_pos : 0 < volume (ball (0 : E) 1) :=
      isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)
    have hball_vol_fin : volume (ball (0 : E) 1) ≠ ⊤ :=
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hvol_sum : ∑' p : t, volume p.1.2 ≤ volume (ball (0 : E) 1) := by
      have hdisj' : Pairwise fun p₁ p₂ : t => Disjoint p₁.1.2 p₂.1.2 := fun p₁ p₂ hne =>
        ht_disj p₁.2 p₂.2 (Subtype.coe_ne_coe.mpr hne)
      have hmeas' : ∀ p : t, MeasurableSet p.1.2 := fun p => by
        rcases hrad p.1 p.2 with ⟨_, _, _, heq, _⟩
        rw [heq]; exact measurableSet_closedBall
      have : Countable t := ht_cnt.to_subtype
      rw [← measure_iUnion hdisj' hmeas']
      refine measure_mono (iUnion_subset fun p => ?_)
      rcases hrad p.1 p.2 with ⟨_, _, _, heq, hsub⟩
      rw [heq]; exact hsub
    have hterm : ∀ p : t, (Metric.ediam p.1.2) ^ (n : ℝ) * volume (ball (0 : E) 1) ≤
        (2 : ℝ≥0∞) ^ n * volume p.1.2 := by
      intro p
      rcases hrad p.1 p.2 with ⟨r, hr, _, heq, _⟩
      rw [heq, Measure.addHaar_closedBall_eq_addHaar_ball,
        Measure.addHaar_ball_of_pos (volume : Measure E) p.1.1 hr, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr.le, ENNReal.rpow_natCast]
      have hed : Metric.ediam (Metric.closedBall p.1.1 r) ≤ 2 * ENNReal.ofReal r :=
        ediam_closedBall_le_two_mul p.1.1 r
      calc (Metric.ediam (Metric.closedBall p.1.1 r)) ^ n * volume (ball (0 : E) 1)
          ≤ (2 * ENNReal.ofReal r) ^ n * volume (ball (0 : E) 1) := by gcongr
        _ = (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal r ^ n * volume (ball (0 : E) 1)) := by
            rw [mul_pow, mul_assoc]
    have hmul : (∑' p : t, (Metric.ediam p.1.2) ^ (n : ℝ)) * volume (ball (0 : E) 1) ≤
        (2 : ℝ≥0∞) ^ n * volume (ball (0 : E) 1) := by
      rw [← ENNReal.tsum_mul_right]
      calc ∑' p : t, (Metric.ediam p.1.2) ^ (n : ℝ) * volume (ball (0 : E) 1)
          ≤ ∑' p : t, (2 : ℝ≥0∞) ^ n * volume p.1.2 := ENNReal.tsum_le_tsum hterm
        _ = (2 : ℝ≥0∞) ^ n * ∑' p : t, volume p.1.2 := ENNReal.tsum_mul_left
        _ ≤ (2 : ℝ≥0∞) ^ n * volume (ball (0 : E) 1) :=
            mul_le_mul_of_nonneg_left hvol_sum bot_le
    have hinv := mul_le_mul_of_nonneg_right hmul (bot_le : 0 ≤ (volume (ball (0 : E) 1))⁻¹)
    rwa [mul_assoc, ENNReal.mul_inv_cancel hball_vol_pos.ne' hball_vol_fin, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hball_vol_pos.ne' hball_vol_fin, mul_one] at hinv
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_
  obtain ⟨g, hg_cov, hg_diam, hg_sum⟩ := hN_le (ε' : ℝ≥0∞) (ENNReal.coe_pos.mpr hε')
  have : Countable t := ht_cnt.to_subtype
  obtain ⟨inj, hinj⟩ := exists_injective_nat t
  let tSeq : ℕ → Set E := fun k =>
    if hk : ∃ p : t, inj p = k then (Classical.choose hk).1.2 else ∅
  have htSeq_inj : ∀ p : t, tSeq (inj p) = p.1.2 := by
    intro p
    have hex : ∃ q : t, inj q = inj p := ⟨p, rfl⟩
    simp only [tSeq, hex, ↓reduceDIte]
    have hq : Classical.choose hex = p := hinj (Classical.choose_spec hex)
    rw [hq]
  have htSeq_empty : ∀ k : ℕ, (∀ p : t, inj p ≠ k) → tSeq k = ∅ := by
    intro k hk
    have hnot : ¬ ∃ p : t, inj p = k := fun ⟨p, hp⟩ => hk p hp
    exact dite_eq_right_iff.mpr fun h => (hnot h).elim
  let h : ℕ → Set E := fun m => if m % 2 = 0 then tSeq (m / 2) else g (m / 2)
  have hh_cov : ball (0 : E) 1 ⊆ ⋃ m, h m := by
    intro x hx
    rcases hball_sub hx with hxU | hxN
    · simp only [U, mem_iUnion] at hxU
      rcases hxU with ⟨p, hp, hxp⟩
      refine mem_iUnion.mpr ⟨2 * inj ⟨p, hp⟩, ?_⟩
      simp only [h, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ zero_lt_two,
        htSeq_inj ⟨p, hp⟩]
      exact hxp
    · rcases mem_iUnion.mp (hg_cov hxN) with ⟨k, hxk⟩
      refine mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [h, hmod, ↓reduceIte, hdiv]
      exact hxk
  have hh_diam : ∀ m, Metric.ediam (h m) ≤ δ := by
    intro m
    simp only [h]
    split_ifs
    · by_cases hex : ∃ p : t, inj p = m / 2
      · rcases hex with ⟨p, hp⟩
        rw [← hp, htSeq_inj p]
        rcases hrad p.1 p.2 with ⟨r, hr, hrm, heq, _⟩
        rw [heq]
        have hed : Metric.ediam (Metric.closedBall p.1.1 r) ≤ 2 * ENNReal.ofReal r :=
          ediam_closedBall_le_two_mul p.1.1 r
        refine hed.trans ?_
        by_cases hdt : δ = ⊤
        · simp [hdt]
        · have hle : 2 * r ≤ δ.toReal := by
            simp only [rmax, hdt, ↓reduceIte] at hrm
            linarith
          calc 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hle
            _ = δ := ENNReal.ofReal_toReal hdt
      · push Not at hex
        rw [htSeq_empty _ hex, Metric.ediam_empty]
        exact bot_le
    · exact hg_diam (m / 2)
  have htSeq_sum : ∑' k, (Metric.ediam (tSeq k)) ^ (n : ℝ) ≤ (2 : ℝ≥0∞) ^ n := by
    have hle : ∑' k, (Metric.ediam (tSeq k)) ^ (n : ℝ) ≤
        ∑' k, ∑' p : t, if inj p = k then (Metric.ediam p.1.2) ^ (n : ℝ) else 0 := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hex : ∃ p : t, inj p = k
      · rcases hex with ⟨p, rfl⟩
        rw [htSeq_inj p]
        calc (Metric.ediam p.1.2) ^ (n : ℝ)
            = (if inj p = inj p then (Metric.ediam p.1.2) ^ (n : ℝ) else 0) := by simp
          _ ≤ ∑' q : t, if inj q = inj p then (Metric.ediam q.1.2) ^ (n : ℝ) else 0 :=
              ENNReal.le_tsum (f := fun q : t =>
                if inj q = inj p then (Metric.ediam q.1.2) ^ (n : ℝ) else 0) p
      · push Not at hex
        rw [htSeq_empty k hex, Metric.ediam_empty,
          ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr (NeZero.pos n))]
        exact bot_le
    calc ∑' k, (Metric.ediam (tSeq k)) ^ (n : ℝ)
        ≤ ∑' k, ∑' p : t, if inj p = k then (Metric.ediam p.1.2) ^ (n : ℝ) else 0 := hle
      _ = ∑' p : t, ∑' k, if inj p = k then (Metric.ediam p.1.2) ^ (n : ℝ) else 0 :=
          ENNReal.tsum_comm
      _ = ∑' p : t, (Metric.ediam p.1.2) ^ (n : ℝ) := by
          refine tsum_congr fun p => ?_
          rw [tsum_ite_eq']
      _ ≤ (2 : ℝ≥0∞) ^ n := hsum_t
  have hh_sum : ∑' m, (Metric.ediam (h m)) ^ (n : ℝ) ≤ (2 : ℝ≥0∞) ^ n + ε' := by
    have hsplit : ∑' m, (Metric.ediam (h m)) ^ (n : ℝ) =
        (∑' k, (Metric.ediam (h (2 * k))) ^ (n : ℝ)) +
          ∑' k, (Metric.ediam (h (2 * k + 1))) ^ (n : ℝ) :=
      (tsum_even_add_odd (f := fun m => (Metric.ediam (h m)) ^ (n : ℝ))
        ENNReal.summable ENNReal.summable).symm
    rw [hsplit]
    have heven : (fun k => (Metric.ediam (h (2 * k))) ^ (n : ℝ)) =
        fun k => (Metric.ediam (tSeq k)) ^ (n : ℝ) := by
      ext k; simp [h]
    have hodd : (fun k => (Metric.ediam (h (2 * k + 1))) ^ (n : ℝ)) =
        fun k => (Metric.ediam (g k)) ^ (n : ℝ) := by
      ext k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [h, hdiv]
    rw [heven, hodd]
    exact add_le_add htSeq_sum hg_sum
  calc (⨅ (s : ℕ → Set E) (_ : ball (0 : E) 1 ⊆ ⋃ i, s i) (_ : ∀ i, Metric.ediam (s i) ≤ δ),
        ∑' i, (Metric.ediam (s i)) ^ (n : ℝ))
      ≤ ∑' m, (Metric.ediam (h m)) ^ (n : ℝ) :=
        iInf₂_le_of_le h hh_cov (iInf_le _ hh_diam)
    _ ≤ (2 : ℝ≥0∞) ^ n + ε' := hh_sum

end VitaliUpper

/-- **Evans–Gariepy Theorem 2.5 (printed p. 91): `n`-dimensional Hausdorff measure equals
Lebesgue measure on `ℝⁿ`.**

In Evans–Gariepy's normalization `Hⁿ(A) = (α(n) / 2ⁿ) μH[n](A)` where
`α(n) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)`, we have `Hⁿ = volume` on
`EuclideanSpace ℝ (Fin n)` for every `n : ℕ`. -/
theorem hausdorffMeasure_normalized_eq_volume (n : ℕ) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n) •
      (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = volume := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      have h := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0
      rw [Measure.euclideanHausdorffMeasure_zero] at h
      rw [← h]
      have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
        ext x; simp [Subsingleton.elim x 0]
      rw [huniv]
      simp
    rw [hball, hvol, pow_zero, div_one, one_smul]
    have h := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0
    rw [Measure.euclideanHausdorffMeasure_zero] at h
    simpa using h
  · have : NeZero n := ⟨hn⟩
    let E := EuclideanSpace ℝ (Fin n)
    let c_n : ℝ≥0∞ := volume (Metric.ball (0 : E) 1) / (2 : ℝ≥0∞) ^ n
    have hball_pos : 0 < volume (Metric.ball (0 : E) 1) :=
      isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)
    have hball_fin : volume (Metric.ball (0 : E) 1) ≠ ⊤ :=
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hvol_le : volume (Metric.ball (0 : E) 1) ≤
        c_n * (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) := by
      have hc_ne : c_n ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨hball_pos.ne', ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩
      have hc_top : c_n ≠ ⊤ := ENNReal.div_ne_top hball_fin (by positivity)
      rw [mul_comm, ← ENNReal.div_le_iff hc_ne hc_top, Measure.hausdorffMeasure_apply]
      refine le_iSup_of_le (1 : ℝ≥0∞) (le_iSup_of_le zero_lt_one ?_)
      simp_rw [iSup_nonempty_ediam_rpow]
      refine le_iInf fun s => le_iInf fun hs_cov => le_iInf fun _ => ?_
      rw [ENNReal.div_le_iff hc_ne hc_top, mul_comm, ← ENNReal.tsum_mul_left]
      calc volume (Metric.ball (0 : E) 1)
          ≤ volume (⋃ i, s i) := measure_mono hs_cov
        _ ≤ ∑' i, volume (s i) := measure_iUnion_le s
        _ ≤ ∑' i, c_n * (Metric.ediam (s i)) ^ (n : ℝ) := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            rw [ENNReal.rpow_natCast]
            exact isodiametric_inequality (s i)
    have hle_vol : c_n * (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) ≤
        volume (Metric.ball (0 : E) 1) := by
      calc c_n * (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1)
          ≤ c_n * (2 : ℝ≥0∞) ^ n := mul_le_mul_of_nonneg_left (hausdorffMeasure_unit_ball_le n)
              bot_le
        _ = volume (Metric.ball (0 : E) 1) :=
            ENNReal.div_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    have heq_ball : c_n * (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) =
        volume (Metric.ball (0 : E) 1) := le_antisymm hle_vol hvol_le
    have hhaar := Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[(n : ℝ)] : Measure E)
    have hball_eval := congrArg (fun m : Measure E => m (Metric.ball (0 : E) 1)) hhaar
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hball_eval
    have hμH_ne_zero : (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq_ball
      exact hball_pos.ne' heq_ball.symm
    have hμH_ne_top : (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ :=
      ((hausdorffMeasure_unit_ball_le n).trans_lt
        (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)).ne
    have hscalar_eq : c_n =
        (Measure.addHaarScalarFactor (volume : Measure E) (μH[(n : ℝ)] : Measure E) : ℝ≥0∞) := by
      have hmul_eq : c_n * (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) =
          (Measure.addHaarScalarFactor (volume : Measure E) (μH[(n : ℝ)] : Measure E) : ℝ≥0∞) *
            (μH[(n : ℝ)] : Measure E) (Metric.ball (0 : E) 1) :=
        heq_ball.trans hball_eval
      exact (ENNReal.mul_left_inj hμH_ne_zero hμH_ne_top).mp hmul_eq
    change c_n • (μH[(n : ℝ)] : Measure E) = volume
    rw [hscalar_eq]
    exact hhaar.symm

end AnalysisBase.Lp
