/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.SteinerSymmetrization

/-!
# The isodiametric inequality in Euclidean space

This module proves the isodiametric inequality in `ℝⁿ` via iterated coordinate Steiner
symmetrization, following Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine
Properties of Functions*, revised edition (`evansgariepy2015`), Section 2.2, Theorem 2.4, printed
pp. 89–90:

* `AnalysisBase.GeometricMeasure.isodiametric_inequality` (Theorem 2.4, p. 89): for every subset
  `A ⊆ EuclideanSpace ℝ (Fin n)`,
  `volume A ≤ ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *`
  `(Metric.ediam A / 2) ^ n`,
  where the prefactor is the volume `α(n)` of the unit Euclidean ball in `ℝⁿ`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AnalysisBase.GeometricMeasure

section Helpers

private noncomputable def coordReflect {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - (2 * x j) • EuclideanSpace.single j 1

private lemma coordReflect_apply_same {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordReflect j x j = -x j := by
  simp [coordReflect]
  ring

private lemma coordReflect_apply_ne {n : ℕ} {j k : Fin n} (hjk : k ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordReflect j x k = x k := by
  simp [coordReflect, hjk]

private lemma coordReflect_involutive {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordReflect j (coordReflect j x) = x := by
  ext k
  by_cases h : k = j
  · subst h
    simp [coordReflect_apply_same]
  · simp [coordReflect_apply_ne h]

private lemma steinerSymmetrization_coord_self_symm {n : ℕ} (k : Fin n)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ steinerSymmetrization (EuclideanSpace.single k 1) S) :
    coordReflect k x ∈ steinerSymmetrization (EuclideanSpace.single k 1) S := by
  have hinner_x : inner ℝ x (EuclideanSpace.single k 1) = x k := by
    simp [EuclideanSpace.inner_single_right]
  have hinner_rx : inner ℝ (coordReflect k x) (EuclideanSpace.single k 1) = -x k := by
    simp [EuclideanSpace.inner_single_right, coordReflect_apply_same]
  have hbase : coordReflect k x - inner ℝ (coordReflect k x) (EuclideanSpace.single k 1) •
      EuclideanSpace.single k 1 =
      x - inner ℝ x (EuclideanSpace.single k 1) • EuclideanSpace.single k 1 := by
    ext i
    by_cases h : i = k
    · subst h
      simp [hinner_x, hinner_rx, coordReflect_apply_same]
    · simp [hinner_x, hinner_rx, coordReflect_apply_ne h, h]
  refine ⟨?_, ?_⟩
  · simpa [hbase] using hx.1
  · change ENNReal.ofReal |inner ℝ (coordReflect k x) (EuclideanSpace.single k 1)| ≤
      volume {s : ℝ | (coordReflect k x - inner ℝ (coordReflect k x) (EuclideanSpace.single k 1) •
        EuclideanSpace.single k 1) + s • EuclideanSpace.single k 1 ∈ S} / 2
    rw [hbase, hinner_rx, abs_neg, ← hinner_x]
    exact hx.2

private lemma steinerSymmetrization_coord_other_symm {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ y, y ∈ S → coordReflect j y ∈ S)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ steinerSymmetrization (EuclideanSpace.single k 1) S) :
    coordReflect j x ∈ steinerSymmetrization (EuclideanSpace.single k 1) S := by
  have hinner_x : inner ℝ x (EuclideanSpace.single k 1) = x k := by
    simp [EuclideanSpace.inner_single_right]
  have hinner_rx : inner ℝ (coordReflect j x) (EuclideanSpace.single k 1) = x k := by
    simp [EuclideanSpace.inner_single_right, coordReflect_apply_ne hjk.symm]
  have hslice :
      {s : ℝ | (coordReflect j x - inner ℝ (coordReflect j x) (EuclideanSpace.single k 1) •
          EuclideanSpace.single k 1) + s • EuclideanSpace.single k 1 ∈ S} =
      {s : ℝ | (x - inner ℝ x (EuclideanSpace.single k 1) • EuclideanSpace.single k 1) +
          s • EuclideanSpace.single k 1 ∈ S} := by
    ext s
    simp only [mem_ofPred_eq]
    have hpt :
        (coordReflect j x - inner ℝ (coordReflect j x) (EuclideanSpace.single k 1) •
            EuclideanSpace.single k 1) + s • EuclideanSpace.single k 1 =
        coordReflect j ((x - inner ℝ x (EuclideanSpace.single k 1) • EuclideanSpace.single k 1) +
            s • EuclideanSpace.single k 1) := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [coordReflect_apply_same, hjk]
      · simp [coordReflect_apply_ne hij, hinner_x, hinner_rx]
    rw [hpt]
    constructor
    · intro hmem
      have := hS _ hmem
      rwa [coordReflect_involutive] at this
    · exact hS _
  refine ⟨?_, ?_⟩
  · simpa [hslice] using hx.1
  · change ENNReal.ofReal |inner ℝ (coordReflect j x) (EuclideanSpace.single k 1)| ≤
      volume {s : ℝ | (coordReflect j x - inner ℝ (coordReflect j x) (EuclideanSpace.single k 1) •
        EuclideanSpace.single k 1) + s • EuclideanSpace.single k 1 ∈ S} / 2
    rw [hslice, hinner_rx, ← hinner_x]
    exact hx.2

private noncomputable def iterSteiner {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ k : ℕ, k ≤ n → Set (EuclideanSpace ℝ (Fin n))
  | 0, _ => B
  | k + 1, hk =>
    steinerSymmetrization (EuclideanSpace.single ⟨k, hk⟩ 1) (iterSteiner B k (Nat.le_of_succ_le hk))

private lemma iterSteiner_props {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : NullMeasurableSet B volume) :
    ∀ (k : ℕ) (hk : k ≤ n),
      NullMeasurableSet (iterSteiner B k hk) volume ∧
      volume (iterSteiner B k hk) = volume B ∧
      Metric.ediam (iterSteiner B k hk) ≤ Metric.ediam B ∧
      (∀ j : Fin n, j.1 < k → ∀ x, x ∈ iterSteiner B k hk →
        coordReflect j x ∈ iterSteiner B k hk)
  | 0, _ => ⟨hB, rfl, le_rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨hnm, hvol, hdiam, hsymm⟩ := iterSteiner_props hB k (Nat.le_of_succ_le hk)
    have he : ‖(EuclideanSpace.single ⟨k, hk⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    obtain ⟨hnm', hvol'⟩ := nullMeasurableSet_and_volume_steinerSymmetrization he hnm
    have hdiam' : Metric.ediam (iterSteiner B (k + 1) hk) ≤ Metric.ediam B :=
      (ediam_steinerSymmetrization_le he _).trans hdiam
    refine ⟨hnm', hvol'.trans hvol, hdiam', fun j hj x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hjk : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      exact steinerSymmetrization_coord_other_symm hjk (hsymm j hlt) x hx
    · have hjk : j = ⟨k, hk⟩ := Fin.ext heq
      subst hjk
      exact steinerSymmetrization_coord_self_symm ⟨k, hk⟩ _ x hx

private lemma neg_mem_of_forall_coordReflect_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ j : Fin n, ∀ x, x ∈ S → coordReflect j x ∈ S) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) : -x ∈ S := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      (WithLp.toLp 2 fun i : Fin n => if i.1 < k then -x i else x i) ∈ S := by
    intro k hk
    induction k with
    | zero =>
      convert hx using 1
      ext i; simp
    | succ m ih =>
      have hm := ih (Nat.le_of_succ_le hk)
      have hnext := hS ⟨m, hk⟩ _ hm
      convert hnext using 1
      ext i
      by_cases him : i.1 = m
      · have hi : i = ⟨m, hk⟩ := Fin.ext him
        subst hi
        simp [coordReflect_apply_same]
      · have hi : i ≠ ⟨m, hk⟩ := fun h => him (congrArg Fin.val h)
        rw [coordReflect_apply_ne hi]
        have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
        simp [hiff]
  have hfull := hstep n le_rfl
  convert hfull using 1
  ext i
  simp [i.isLt]

end Helpers

/-- **Theorem 2.4 (Isodiametric inequality)** (Evans–Gariepy, `evansgariepy2015`, Section 2.2,
printed p. 89): for every subset `A ⊆ EuclideanSpace ℝ (Fin n)`,
`volume A ≤ α(n) * (Metric.ediam A / 2) ^ n`, where `α(n) = √π ^ n / Γ(n / 2 + 1)` is the volume
of the unit Euclidean ball in `ℝⁿ`.

Where Lean differs from the source: stated in `ℝ≥0∞` using `Metric.ediam A` so it holds
unconditionally for all `n : ℕ` (including `n = 0`) and all sets `A` (including empty, unbounded,
and non-measurable sets) without junk-value caveats. -/
theorem isodiametric_inequality {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A ≤
      ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *
        (Metric.ediam A / 2) ^ n := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_div, zero_add, pow_zero, Real.Gamma_one, div_one,
      ENNReal.ofReal_one, mul_one]
    calc volume A ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) :=
          measure_mono (subset_univ A)
      _ = 1 := by
        have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
            (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm ⁻¹' Set.univ := rfl
        have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
        rw [hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
        rw [volume_pi, Measure.pi_univ]
        simp
  | succ m =>
    by_cases hbdd : Bornology.IsBounded A
    · set B : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure A
      set Astar : Set (EuclideanSpace ℝ (Fin (m + 1))) := iterSteiner B (m + 1) le_rfl
      obtain ⟨_, hvol, hdiam, hsymm⟩ :=
        iterSteiner_props isClosed_closure.nullMeasurableSet (m + 1) le_rfl
      have hAstar_bdd : Bornology.IsBounded Astar := by
        rw [Metric.isBounded_iff_ediam_ne_top]
        have hlt : Metric.ediam Astar < ⊤ :=
          lt_of_le_of_lt hdiam (by
            rw [Metric.ediam_closure A]
            exact lt_top_iff_ne_top.mpr (Metric.isBounded_iff_ediam_ne_top.mp hbdd))
        exact hlt.ne
      have hsub : Astar ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
          (Metric.diam Astar / 2) := by
        intro x hx
        have hneg : -x ∈ Astar :=
          neg_mem_of_forall_coordReflect_mem (fun j => hsymm j j.isLt) hx
        have hd : dist x (-x) ≤ Metric.diam Astar :=
          Metric.dist_le_diam_of_mem hAstar_bdd hx hneg
        have h2x : dist x (-x) = 2 * ‖x‖ := by
          rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul,
            Real.norm_of_nonneg (by norm_num)]
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
          (Metric.diam Astar / 2)) =
          ENNReal.ofReal (Real.sqrt Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) *
            (Metric.ediam Astar / 2) ^ (m + 1) := by
        rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, mul_comm]
        congr 2
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
        congr 1
        exact ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hAstar_bdd)
      calc volume A ≤ volume B := measure_mono subset_closure
        _ = volume Astar := hvol.symm
        _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
            (Metric.diam Astar / 2)) := measure_mono hsub
        _ = ENNReal.ofReal (Real.sqrt Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) *
              (Metric.ediam Astar / 2) ^ (m + 1) := hball
        _ ≤ ENNReal.ofReal (Real.sqrt Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) *
              (Metric.ediam A / 2) ^ (m + 1) := by
          refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ _)
          exact ENNReal.div_le_div_right (hdiam.trans_eq (Metric.ediam_closure A)) 2
    · have htop : Metric.ediam A = ⊤ := by
        by_contra hne
        exact hbdd (Metric.isBounded_iff_ediam_ne_top.mpr hne)
      rw [htop, ENNReal.top_div_of_ne_top (by norm_num),
        ENNReal.top_pow (Nat.succ_ne_zero m)]
      have hpos : 0 < ENNReal.ofReal (Real.sqrt Real.pi ^ (m + 1) /
          Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) := by
        refine ENNReal.ofReal_pos.mpr (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) ?_)
        exact Real.Gamma_pos_of_pos (by positivity)
      rw [ENNReal.mul_top hpos.ne']
      exact le_top

end AnalysisBase.GeometricMeasure
