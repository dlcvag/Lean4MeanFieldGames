/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak compactness of locally bounded Radon measures on `ℝⁿ`

This file formalizes Theorem 1.41 (printed p. 66) of Lawrence C. Evans and Ronald F. Gariepy,
*Measure Theory and Fine Properties of Functions* (revised edition, 2015): every sequence of Radon
measures on `ℝⁿ` that is uniformly bounded on each compact set has a weakly convergent subsequence
(whose limit is a Radon measure).

The proof constructs a countable family in `C_c(ℝⁿ, ℝ)` with local uniform approximation inside
closed balls (using the separability of `C(B̄(0, m + 2), ℝ)` and continuous radial cutoffs),
extracts a diagonal subsequence along which all integrals of the countable family converge, extends
convergence by Cauchy completeness to all `f ∈ C_c(ℝⁿ, ℝ)`, and obtains the limiting Radon measure
from Mathlib's Riesz–Markov–Kakutani representation theorem (`RealRMK.rieszMeasure`).

## Main declarations

* `AnalysisBase.Lp.radon_weak_compactness`: Evans–Gariepy Theorem 1.41 (printed p. 66).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal CompactlySupported

noncomputable section

namespace AnalysisBase.Lp

section Helpers

variable {n : ℕ}

private lemma exists_radial_cutoff (m : ℕ) :
    ∃ χ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1), χ x = 1) ∧
      (∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2), χ x = 0) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨g, hg1, hg0, hg_supp, hg_Icc⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))
    isOpen_ball.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hsub)
  exact ⟨⟨g, hg_supp⟩, fun x => (hg_Icc x).1, fun x => (hg_Icc x).2,
    fun x hx => hg1 hx, fun x hx => hg0 hx⟩

private def radialProj (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
  ⟨(R / max ‖x‖ R) • x, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hmax_pos : 0 < max ‖x‖ R := lt_of_lt_of_le hR (le_max_right _ _)
    rw [abs_of_nonneg (div_nonneg hR.le hmax_pos.le)]
    calc R / max ‖x‖ R * ‖x‖
        ≤ R / max ‖x‖ R * max ‖x‖ R :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hR.le hmax_pos.le)
      _ = R := div_mul_cancel₀ R hmax_pos.ne'⟩

private lemma continuous_radialProj (R : ℝ) (hR : 0 < R) :
    Continuous (radialProj (n := n) R hR) := by
  refine Continuous.subtype_mk ?_ _
  have hden : ∀ x : EuclideanSpace ℝ (Fin n), max ‖x‖ R ≠ 0 := fun x =>
    (lt_of_lt_of_le hR (le_max_right ‖x‖ R)).ne'
  exact (continuous_const.div (continuous_norm.max continuous_const) hden).smul continuous_id

private lemma radialProj_eq_self {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    (radialProj R hR x : EuclideanSpace ℝ (Fin n)) = x := by
  rw [mem_closedBall, dist_zero_right] at hx
  simp only [radialProj, max_eq_right hx, div_self hR.ne', one_smul]

private lemma exists_countable_local_dense_cc :
    ∃ F : ℕ → CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
        ∃ m : ℕ, tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) ∧
          ∀ ε > 0, ∃ i : ℕ,
            tsupport (F i) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) ∧
            ∀ x, |F i x - f x| ≤ ε := by
  choose χ hχ0 hχ1 hχ_one hχ_zero using fun m : ℕ => exists_radial_cutoff (n := n) m
  have hD_exists : ∀ m : ℕ,
      ∃ D : ℕ → C(closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2), ℝ),
        DenseRange D := by
    intro m
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact TopologicalSpace.exists_dense_seq _
  choose D hD using hD_exists
  let E : ℕ → ℕ → CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ := fun m j =>
    let hR : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    ⟨⟨fun x => χ m x * D m j (radialProj ((m : ℝ) + 2) hR x),
      (χ m).continuous.mul ((D m j).continuous.comp (continuous_radialProj ((m : ℝ) + 2) hR))⟩,
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2)) fun x hx => by
          by_contra hnot
          have hnot_ball : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) := fun hb =>
            hnot (ball_subset_closedBall hb)
          have h0 : χ m x = 0 := hχ_zero m x hnot_ball
          exact hx (by simp [h0])⟩
  let F : ℕ → CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ := fun k =>
    E (Nat.unpair k).1 (Nat.unpair k).2
  refine ⟨F, fun f => ?_⟩
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨m, hm⟩ := exists_nat_ge R
  have htsupp_m1 : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) :=
    hR.trans (closedBall_subset_closedBall (by linarith))
  have htsupp_m2 : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) :=
    htsupp_m1.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨m, htsupp_m2, fun ε hε => ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f_res : C(K, ℝ) := ⟨fun y => f y.1, f.continuous.comp continuous_subtype_val⟩
  obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hD m f_res) ε hε
  refine ⟨Nat.pair m j, ?_, ?_⟩
  · have hEq : F (Nat.pair m j) = E m j := by simp [F, Nat.unpair_pair]
    rw [hEq]
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hnot
    have hnot_ball : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) := fun hb =>
      hnot (ball_subset_closedBall hb)
    exact hx (by simp [E, hχ_zero m x hnot_ball])
  · intro x
    have hEq : F (Nat.pair m j) = E m j := by simp [F, Nat.unpair_pair]
    rw [hEq]
    have hRpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    by_cases hx2 : x ∈ K
    · have hproj : (radialProj ((m : ℝ) + 2) hRpos x : EuclideanSpace ℝ (Fin n)) = x :=
        radialProj_eq_self hRpos hx2
      have hdist_x : |D m j ⟨x, hx2⟩ - f x| < ε := by
        have h1 : dist (D m j ⟨x, hx2⟩) (f_res ⟨x, hx2⟩) ≤ dist (D m j) f_res :=
          ContinuousMap.dist_apply_le_dist (⟨x, hx2⟩ : K)
        have h2 : dist (D m j ⟨x, hx2⟩) (f_res ⟨x, hx2⟩) < ε := by
          rw [dist_comm] at hj
          exact h1.trans_lt hj
        simpa [Real.dist_eq, f_res] using h2
      have hsub_eq : radialProj ((m : ℝ) + 2) hRpos x = ⟨x, hx2⟩ := Subtype.ext hproj
      by_cases hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)
      · simp only [E, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
          hχ_one m x hx1, one_mul, hsub_eq]
        exact hdist_x.le
      · have hfx0 : f x = 0 := by
          by_contra hne
          exact hx1 (htsupp_m1 (subset_tsupport f hne))
        simp only [E, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hsub_eq,
          hfx0, sub_zero, abs_mul, abs_of_nonneg (hχ0 m x)]
        rw [hfx0, sub_zero] at hdist_x
        calc χ m x * |D m j ⟨x, hx2⟩| ≤ 1 * |D m j ⟨x, hx2⟩| :=
              mul_le_mul_of_nonneg_right (hχ1 m x) (abs_nonneg _)
          _ ≤ ε := by linarith
    · have hnot_ball : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2) := fun hb =>
        hx2 (ball_subset_closedBall hb)
      have hfx0 : f x = 0 := by
        by_contra hne
        exact hx2 (htsupp_m2 (subset_tsupport f hne))
      simp [E, hχ_zero m x hnot_ball, hfx0, hε.le]

private lemma exists_diagonal_subseq {a : ℕ → ℕ → ℝ}
    (hbdd : ∀ i, ∃ C : ℝ, ∀ k, |a i k| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ L : ℝ, Tendsto (fun j => a i (φ j)) atTop (𝓝 L) := by
  have hstep : ∀ (i : ℕ) (s : ℕ → ℕ),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℝ, Tendsto (fun j => a i (s (ψ j))) atTop (𝓝 L) := by
    intro i s
    obtain ⟨C, hC⟩ := hbdd i
    have hmem : ∀ k, a i (s k) ∈ Icc (-C) C := fun k => abs_le.mp (hC (s k))
    obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, hψ_mono, L, hψ_lim⟩
  choose ψ hψ_mono hψ_lim using hstep
  let sub : ℕ → ℕ → ℕ := Nat.rec id (fun i prev => prev ∘ ψ i prev)
  have hsub_mono : ∀ i, StrictMono (sub i) := by
    intro i
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hψ_mono i (sub i))
  have hsub_comp : ∀ i d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ sub (i + d) = sub i ∘ τ := by
    intro i d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      rcases ih with ⟨τ, hτ_mono, hτ_eq⟩
      refine ⟨τ ∘ ψ (i + d) (sub (i + d)), hτ_mono.comp (hψ_mono (i + d) (sub (i + d))), ?_⟩
      change sub (i + d) ∘ ψ (i + d) (sub (i + d)) = sub i ∘ (τ ∘ ψ (i + d) (sub (i + d)))
      rw [hτ_eq, Function.comp_assoc]
  let φ : ℕ → ℕ := fun j => sub j j
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change sub j j < sub j (ψ j (sub j) (j + 1))
    exact hsub_mono j (lt_of_lt_of_le (Nat.lt_succ_self j) ((hψ_mono j (sub j)).id_le (j + 1)))
  refine ⟨φ, hφ_mono, fun i => ?_⟩
  obtain ⟨L, hL⟩ := hψ_lim i (sub i)
  refine ⟨L, ?_⟩
  rw [← tendsto_add_atTop_iff_nat (i + 1)]
  have hidx : ∀ d : ℕ, ∃ k ≥ d, φ (d + (i + 1)) = sub (i + 1) k := by
    intro d
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hsub_comp (i + 1) d
    refine ⟨τ (d + (i + 1)), ?_, ?_⟩
    · exact le_trans (Nat.le_add_right d (i + 1)) (hτ_mono.id_le _)
    · have hcomm : d + (i + 1) = (i + 1) + d := Nat.add_comm d (i + 1)
      change sub (d + (i + 1)) (d + (i + 1)) = sub (i + 1) (τ (d + (i + 1)))
      rw [hcomm, hτ_eq]
      rfl
  choose idx hidx_ge hidx_eq using hidx
  have hidx_tendsto : Tendsto idx atTop atTop :=
    tendsto_atTop_mono hidx_ge tendsto_id
  have hcomp : (fun d => a i (φ (d + (i + 1)))) = fun d => a i (sub (i + 1) (idx d)) := by
    ext d; rw [hidx_eq d]
  rw [hcomp]
  exact hL.comp hidx_tendsto

private lemma abs_integral_le_of_support_subset
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasureOnCompacts ν]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g ν)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {C : ℝ} (hg_bound : ∀ x, |g x| ≤ C) (hg_zero : ∀ x ∉ K, g x = 0) :
    |∫ x, g x ∂ν| ≤ C * ν.real K := by
  calc |∫ x, g x ∂ν|
      ≤ ∫ x, |g x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, K.indicator (fun _ => C) x ∂ν := by
        refine integral_mono hg_int.abs
          ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet)
          fun x => ?_
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, hg_bound x]
        · simp [indicator_of_notMem hx, hg_zero x hx]
    _ = C * ν.real K := by
        rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_comm]

end Helpers

/-- **Evans–Gariepy Theorem 1.41 (printed p. 66): Weak compactness for Radon measures on `ℝⁿ`.**

If `{μ_k}` is a sequence of Borel measures on `EuclideanSpace ℝ (Fin n)` finite on compact sets
such that `sup_k μ_k(K) < ∞` for every compact set `K ⊆ ℝⁿ`, then there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and a Radon measure `μ` (`IsFiniteMeasureOnCompacts μ`) such
that `∫ f dμ_{φ(j)} → ∫ f dμ` for every `f ∈ C_c(ℝⁿ, ℝ)` (i.e., `μ_{φ(j)} ⇀ μ` weakly in the
sense of Theorem 1.40 / Definition 1.31). -/
theorem radon_weak_compactness {n : ℕ}
    {μ_seq : ℕ → Measure (EuclideanSpace ℝ (Fin n))} [∀ k, IsFiniteMeasureOnCompacts (μ_seq k)]
    (hbound : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ⨆ k, μ_seq k K < ⊤) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun j => ∫ x, f x ∂(μ_seq (φ j))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨F, hF_approx⟩ := exists_countable_local_dense_cc (n := n)
  have ha_bdd : ∀ i : ℕ, ∃ C : ℝ, ∀ k : ℕ, |∫ x, F i x ∂(μ_seq k)| ≤ C := by
    intro i
    obtain ⟨M, hM⟩ := (F i).hasCompactSupport.exists_bound_of_continuous (F i).continuous
    let M' := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    have hK_lt : ⨆ k, μ_seq k (tsupport (F i)) < ⊤ := hbound _ (F i).hasCompactSupport
    let B : ℝ := (⨆ k, μ_seq k (tsupport (F i))).toReal
    refine ⟨M' * B, fun k => ?_⟩
    have h1 := abs_integral_le_of_support_subset (μ_seq k) (F i).integrable
      (F i).hasCompactSupport
      (fun x => (by simpa [Real.norm_eq_abs] using hM x : |F i x| ≤ M).trans (le_max_left M 0))
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    have h2 : (μ_seq k).real (tsupport (F i)) ≤ B :=
      ENNReal.toReal_mono hK_lt.ne (le_iSup (fun j => μ_seq j (tsupport (F i))) k)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM'_nn)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_diagonal_subseq ha_bdd
  have hall_lim : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ,
      ∃ L : ℝ, Tendsto (fun j => ∫ x, f x ∂(μ_seq (φ j))) atTop (𝓝 L) := by
    intro f
    suffices hC : CauchySeq (fun j => ∫ x, f x ∂(μ_seq (φ j))) from
      cauchySeq_tendsto_of_complete hC
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm_sub, hm_approx⟩ := hF_approx f
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 2)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hK_lt : ⨆ k, μ_seq k K < ⊤ := hbound K hK_comp
    let B : ℝ := (⨆ k, μ_seq k K).toReal
    have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
    let δ : ℝ := ε / (3 * (B + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨i, hi_sub, hi_diff⟩ := hm_approx δ hδ_pos
    obtain ⟨L_i, hL_i⟩ := hφ_lim i
    have hC_i : CauchySeq (fun j => ∫ x, F i x ∂(μ_seq (φ j))) := hL_i.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC_i (ε / 3) (by linarith)
    refine ⟨N, fun j hj l hl => ?_⟩
    have hdiff_bound : ∀ r : ℕ,
        |(∫ x, f x ∂(μ_seq (φ r))) - ∫ x, F i x ∂(μ_seq (φ r))| < ε / 3 := by
      intro r
      rw [← integral_sub f.integrable (F i).integrable]
      have h1 := abs_integral_le_of_support_subset (μ_seq (φ r))
        (f.integrable.sub (F i).integrable) hK_comp
        (fun x => by
          change |f x - F i x| ≤ δ
          rw [abs_sub_comm]
          exact hi_diff x)
        (fun x hx => by
          have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hm_sub h))
          have hF0 : F i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hi_sub h))
          simp [hf0, hF0])
      have h2 : (μ_seq (φ r)).real K ≤ B :=
        ENNReal.toReal_mono hK_lt.ne (le_iSup (fun k => μ_seq k K) (φ r))
      have h3 : δ * (μ_seq (φ r)).real K ≤ δ * B :=
        mul_le_mul_of_nonneg_left h2 hδ_pos.le
      have h4 : δ * B < ε / 3 := by
        have hpos : 0 < B + 1 := by linarith
        calc δ * B < δ * (B + 1) := by nlinarith
          _ = ε / 3 := by
              simp only [δ]
              field_simp [hpos.ne']
      exact lt_of_le_of_lt (h1.trans h3) h4
    have hmid := hN j hj l hl
    rw [Real.dist_eq] at hmid ⊢
    have hj_b := hdiff_bound j
    have hl_b := hdiff_bound l
    have htri : |(∫ x, f x ∂(μ_seq (φ j))) - ∫ x, f x ∂(μ_seq (φ l))| ≤
        |(∫ x, f x ∂(μ_seq (φ j))) - ∫ x, F i x ∂(μ_seq (φ j))| +
        |(∫ x, F i x ∂(μ_seq (φ j))) - ∫ x, F i x ∂(μ_seq (φ l))| +
        |(∫ x, f x ∂(μ_seq (φ l))) - ∫ x, F i x ∂(μ_seq (φ l))| := by
      have h1 := abs_sub_le (∫ x, f x ∂(μ_seq (φ j))) (∫ x, F i x ∂(μ_seq (φ j)))
        (∫ x, f x ∂(μ_seq (φ l)))
      have h2 := abs_sub_le (∫ x, F i x ∂(μ_seq (φ j))) (∫ x, F i x ∂(μ_seq (φ l)))
        (∫ x, f x ∂(μ_seq (φ l)))
      rw [abs_sub_comm (∫ x, F i x ∂(μ_seq (φ l))) (∫ x, f x ∂(μ_seq (φ l)))] at h2
      linarith
    linarith
  choose L hL using hall_lim
  let Λ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        have hsum : Tendsto (fun j => ∫ x, (f + g) x ∂(μ_seq (φ j))) atTop (𝓝 (L f + L g)) := by
          have heq : (fun j => ∫ x, (f + g) x ∂(μ_seq (φ j))) =
              fun j => (∫ x, f x ∂(μ_seq (φ j))) + ∫ x, g x ∂(μ_seq (φ j)) := by
            ext j
            exact integral_add f.integrable g.integrable
          rw [heq]
          exact (hL f).add (hL g)
        exact tendsto_nhds_unique (hL (f + g)) hsum
      map_smul' := fun c f => by
        have hsmul : Tendsto (fun j => ∫ x, (c • f) x ∂(μ_seq (φ j))) atTop (𝓝 (c * L f)) := by
          have heq : (fun j => ∫ x, (c • f) x ∂(μ_seq (φ j))) =
              fun j => c * ∫ x, f x ∂(μ_seq (φ j)) := by
            ext j
            exact integral_const_mul c f
          rw [heq]
          exact (hL f).const_mul c
        simpa using tendsto_nhds_unique (hL (c • f)) hsmul
      monotone' := fun f g hfg => by
        exact le_of_tendsto_of_tendsto (hL f) (hL g) (Eventually.of_forall fun j =>
          integral_mono f.integrable g.integrable hfg) }
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := RealRMK.rieszMeasure Λ
  refine ⟨φ, μ, hφ_mono, inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure Λ f]
  exact hL f

end AnalysisBase.Lp
