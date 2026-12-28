/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SignedRiesz
import AnalysisBase.BoundedVariation.DualOfContinuousGrid
import AnalysisBase.BoundedVariation.DualOfContinuousStieltjes

/-!
# Dual of `C[0, 1]` and Normalized Functions of Bounded Variation

This file formalizes Friedman, *Foundations of Modern Analysis* (1982), Theorem 4.14.8,
Corollary 4.14.9, and Corollary 4.14.10 (printed pp. 182–184): the dual `StrongDual ℝ C([0, 1], ℝ)`
is linearly and isometrically isomorphic to the space of normalized functions of bounded variation
on `[0, 1]` via the Riemann–Stieltjes integral, with operator norm equal to the total variation.

## Normalization note (correction to Friedman, pp. 183–184)

Friedman's printed definition of `NBV` on p. 183 requires right-continuity on `[0, 1)` (including
at `0`) and left-continuity at `1`. Those endpoint conditions fail for point evaluations
`ℓ(f) = f(0)` and `ℓ(f) = f(1)` (whose representing BV functions jump at `0` and `1` respectively).
We use the standard corrected normalization `IsNormalizedBV`: `g` has bounded variation on `[0, 1]`,
`g t = 0` for `t ≤ 0`, `g t = g 1` for `t ≥ 1`, and `g` is right-continuous on the open interval
`(0, 1)`.

## Main definitions

* `AnalysisBase.BoundedVariation.IsNormalizedBV`: normalized BV predicate on `ℝ → ℝ`.
* `AnalysisBase.BoundedVariation.HasRiemannStieltjesIntegral`: Riemann–Stieltjes integral pairing
  of `f : C(Set.Icc (0 : ℝ) 1, ℝ)` against `g : ℝ → ℝ`.

## Main results

* `AnalysisBase.BoundedVariation.hasRiemannStieltjesIntegral_unique`
* `AnalysisBase.BoundedVariation.dual_continuous_Icc_existsUnique_normalizedBV`
* `AnalysisBase.BoundedVariation.normalizedBV_existsUnique_dual_continuous_Icc`
* `AnalysisBase.BoundedVariation.dual_continuous_Icc_iso_normalizedBV`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric AnalysisBase.FunctionalAnalysis
open scoped ENNReal BigOperators

noncomputable section

namespace AnalysisBase.BoundedVariation

open AnalysisBase.BoundedVariation.DualOfContinuous


/-! ### Public definitions -/

/-- A function `g : ℝ → ℝ` is a **normalized function of bounded variation** on `[0, 1]` if it has
bounded variation on `[0, 1]`, vanishes on `(-∞, 0]`, is constant on `[1, ∞)`, and is
right-continuous on the open interval `(0, 1)`.

This is the standard `NBV[0, 1]` normalization (correcting Friedman, p. 183, whose printed
right-continuity at `0` and left-continuity at `1` exclude Dirac masses at the endpoints). -/
def IsNormalizedBV (g : ℝ → ℝ) : Prop :=
  BoundedVariationOn g (Set.Icc 0 1) ∧
  (∀ t ≤ 0, g t = 0) ∧
  (∀ t ≥ 1, g t = g 1) ∧
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt g (Set.Ici t) t)

/-- `I` is the **Riemann–Stieltjes integral** `∫₀¹ f(t) dg(t)` of `f ∈ C([0, 1], ℝ)` with respect
to `g : ℝ → ℝ`: for every `ε > 0`, there is `δ > 0` such that every tagged partition
`0 = t₀ ≤ t₁ ≤ … ≤ t_N = 1` (`N ≥ 1`) of mesh `< δ` has Riemann–Stieltjes sum within `ε` of `I`. -/
def HasRiemannStieltjesIntegral (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (_hN : 0 < N) (t : Fin (N + 1) → ℝ)
    (_ht_mono : Monotone t) (_ht0 : t 0 = 0) (_ht1 : t (Fin.last N) = 1)
    (_hmesh : ∀ i : Fin N, t i.succ - t i.castSucc < δ)
    (ξ : Fin N → Set.Icc (0 : ℝ) 1)
    (_hξ : ∀ i : Fin N, t i.castSucc ≤ (ξ i : ℝ) ∧ (ξ i : ℝ) ≤ t i.succ),
    |(∑ i : Fin N, f (ξ i) * (g (t i.succ) - g (t i.castSucc))) - I| < ε

/-! ### Uniqueness of the Riemann–Stieltjes integral -/

/-- The Riemann–Stieltjes integral of `f` with respect to `g` is unique when it exists. -/
theorem hasRiemannStieltjesIntegral_unique {f : C(Set.Icc (0 : ℝ) 1, ℝ)} {g : ℝ → ℝ}
    {I₁ I₂ : ℝ} (h₁ : HasRiemannStieltjesIntegral f g I₁)
    (h₂ : HasRiemannStieltjesIntegral f g I₂) :
    I₁ = I₂ := by
  by_contra hne
  have hε : 0 < |I₁ - I₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h₁ _ hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h₂ _ hε
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let t : Fin (N + 1) → ℝ := fun k => (k.1 : ℝ) / (N : ℝ)
  have ht_mono : Monotone t := fun a b hab =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hN_real.le
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t (Fin.last N) = 1 := by simp [t]
  have hmesh_δ : ∀ i : Fin N, t i.succ - t i.castSucc < δ := by
    intro i
    have hsub : t i.succ - t i.castSucc = 1 / (N : ℝ) := by
      dsimp [t]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hN_real.ne']
      ring
    rw [hsub, div_lt_iff₀ hN_real]
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let ξ : Fin N → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨t i.castSucc, ⟨by dsimp [t]; positivity,
      by dsimp [t]; exact (div_le_one hN_real).mpr (Nat.cast_le.mpr i.isLt.le)⟩⟩
  have hξ : ∀ i : Fin N, t i.castSucc ≤ (ξ i : ℝ) ∧ (ξ i : ℝ) ≤ t i.succ := fun i =>
    ⟨le_rfl, ht_mono (Fin.castSucc_le_succ i)⟩
  have hb₁ := hδ₁ N hN_pos t ht_mono ht0 ht1
    (fun i => lt_of_lt_of_le (hmesh_δ i) (min_le_left _ _)) ξ hξ
  have hb₂ := hδ₂ N hN_pos t ht_mono ht0 ht1
    (fun i => lt_of_lt_of_le (hmesh_δ i) (min_le_right _ _)) ξ hξ
  let S : ℝ := ∑ i : Fin N, f (ξ i) * (g (t i.succ) - g (t i.castSucc))
  have htri : |I₁ - I₂| ≤ |S - I₁| + |S - I₂| := by
    have h1 := abs_add_le (I₁ - S) (S - I₂)
    rw [abs_sub_comm I₁ S] at h1
    simpa only [sub_add_sub_cancel] using h1
  linarith


/-! ### Riemann–Stieltjes pairing and variation bound for `cdfOfSignedMeasure` -/

private lemma vectorMeasure_integral_finset_sum {ι : Type*}
    (ν : SignedMeasure I01) (S : Finset ι) (f : ι → I01 → ℝ)
    (hf : ∀ i ∈ S, ν.Integrable (f i)) :
    (∫ᵛ x, (∑ i ∈ S, f i x) ∂•ν) = ∑ i ∈ S, ∫ᵛ x, f i x ∂•ν := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : ν.Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ν.Integrable (fun x => ∑ i ∈ s, f i x) :=
      integrable_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [VectorMeasure.integral_fun_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma hasRiemannStieltjesIntegral_cdfOfSignedMeasure (ν : SignedMeasure I01)
    (f : C(I01, ℝ)) :
    HasRiemannStieltjesIntegral f (cdfOfSignedMeasure ν) (∫ᵛ x, f x ∂•ν) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← ν.totalVariation_eq_variation]; infer_instance
  let V : ℝ := ν.totalVariation.real Set.univ
  have hV_nn : 0 ≤ V := measureReal_nonneg
  intro ε hε
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / (V + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun N hN t ht_mono ht0 ht1 hmesh ξ hξ => ?_⟩
  have ht_mem : ∀ k, t k ∈ I01 := fun k =>
    ⟨ht0 ▸ ht_mono (Fin.zero_le k), ht1 ▸ ht_mono (Fin.le_last k)⟩
  -- Step function s(x) = ∑ i : Fin N, (gridCell t i).indicator (fun _ => f (ξ i)) x
  let s : I01 → ℝ := fun x => ∑ i : Fin N, (gridCell t i).indicator (fun _ => f (ξ i)) x
  have hs_int : ν.Integrable s := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    exact (integrable_const (f (ξ i))).indicator (measurableSet_gridCell t i)
  have hf_int : ν.Integrable f :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- Integral of s against ν equals the Riemann–Stieltjes sum
  have hs_eval : (∫ᵛ x, s x ∂•ν) =
      ∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
        cdfOfSignedMeasure ν (t i.castSucc)) := by
    have hsum : (∫ᵛ x, s x ∂•ν) =
        ∑ i : Fin N, ∫ᵛ x, (gridCell t i).indicator (fun _ => f (ξ i)) x ∂•ν :=
      vectorMeasure_integral_finset_sum ν Finset.univ
        (fun i x => (gridCell t i).indicator (fun _ => f (ξ i)) x)
        fun i _ => (integrable_const (f (ξ i))).indicator (measurableSet_gridCell t i)
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_indicator_const _ (measurableSet_gridCell t i),
      signedMeasure_gridCell ν ht_mono ht_mem i]
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  -- Pointwise bound |s x - f x| ≤ ε / (V + 1)
  have hpt : ∀ x : I01, ‖s x - f x‖ ≤ ε / (V + 1) := by
    intro x
    obtain ⟨i₀, hi₀⟩ := exists_mem_gridCell hN ht_mono ht0 ht1 x
    have hsx : s x = f (ξ i₀) := by
      dsimp only [s]
      rw [Finset.sum_eq_single i₀]
      · simp [Set.indicator_of_mem hi₀]
      · intro j _ hji
        have hdisj := pairwiseDisjoint_gridCell ht_mono hji
        have hnot : x ∉ gridCell t j := Set.disjoint_right.mp hdisj hi₀
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsx, Real.norm_eq_abs]
    have hdist : dist (ξ i₀) x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hx_b := gridCell_mem_bounds hi₀
      have hξ_b := hξ i₀
      rw [abs_lt]
      exact ⟨by linarith [hmesh i₀], by linarith [hmesh i₀]⟩
    have h := hδ hdist
    rw [Real.dist_eq] at h
    exact h.le
  -- Bound the integral of s - f by (ε / (V + 1)) * V < ε
  rw [← hs_eval, ← VectorMeasure.integral_sub (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    hs_int hf_int]
  have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := fun x => s x - f x) (C := ε / (V + 1))
    (Filter.Eventually.of_forall hpt)
  have hlsmul : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ = 1 := by simp
  rw [Real.norm_eq_abs, hlsmul, mul_one, ← ν.totalVariation_eq_variation] at hnorm
  have hlt : ε / (V + 1) * V < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  exact lt_of_le_of_lt hnorm hlt

private lemma eVariationOn_cdfOfSignedMeasure_le (ν : SignedMeasure I01) :
    eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1) ≤ ν.totalVariation Set.univ := by
  refine iSup_le fun ⟨N, t, ht_mono, ht_mem⟩ => ?_
  let t' : Fin (N + 1) → ℝ := fun k => t k.1
  have ht'_mono : Monotone t' := fun a b hab => ht_mono hab
  have ht'_mem : ∀ k, t' k ∈ I01 := fun k => ht_mem k.1
  have hterm : ∀ i : Fin N,
      edist (cdfOfSignedMeasure ν (t (i + 1))) (cdfOfSignedMeasure ν (t i)) ≤
        ν.totalVariation (gridCell t' i) := by
    intro i
    change edist (cdfOfSignedMeasure ν (t' i.succ)) (cdfOfSignedMeasure ν (t' i.castSucc)) ≤ _
    rw [edist_dist, Real.dist_eq, ← signedMeasure_gridCell ν ht'_mono ht'_mem i]
    have hle := abs_signedMeasure_le_totalVariation ν (measurableSet_gridCell t' i)
    have hfin : ν.totalVariation (gridCell t' i) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  calc ∑ i ∈ Finset.range N,
          edist (cdfOfSignedMeasure ν (t (i + 1))) (cdfOfSignedMeasure ν (t i))
      = ∑ i : Fin N,
          edist (cdfOfSignedMeasure ν (t (i + 1))) (cdfOfSignedMeasure ν (t i)) :=
        (Fin.sum_univ_eq_sum_range
          (fun i => edist (cdfOfSignedMeasure ν (t (i + 1))) (cdfOfSignedMeasure ν (t i))) N).symm
    _ ≤ ∑ i : Fin N, ν.totalVariation (gridCell t' i) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑' i : Fin N, ν.totalVariation (gridCell t' i) := (tsum_fintype _).symm
    _ = ν.totalVariation (⋃ i : Fin N, gridCell t' i) :=
        (measure_iUnion (pairwiseDisjoint_gridCell ht'_mono)
          (measurableSet_gridCell t')).symm
    _ ≤ ν.totalVariation Set.univ := measure_mono (Set.subset_univ _)

private lemma boundedVariationOn_cdfOfSignedMeasure (ν : SignedMeasure I01) :
    BoundedVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1) :=
  ne_top_of_le_ne_top (measure_ne_top _ _) (eVariationOn_cdfOfSignedMeasure_le ν)

private lemma continuousWithinAt_cdfOfSignedMeasure (ν : SignedMeasure I01)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (cdfOfSignedMeasure ν) (Set.Ici t) t := by
  -- Use Jordan decomposition ν = μ⁺ - μ⁻
  have hmeas_rc : ∀ (μ : Measure I01) [IsFiniteMeasure μ],
      ContinuousWithinAt (fun s => if s ≤ 0 then (0 : ℝ)
        else if s ≤ 1 then μ.real (Subtype.val ⁻¹' Set.Icc 0 s)
        else μ.real Set.univ) (Set.Ici t) t := by
    intro μ _
    let F : ℝ → ℝ := fun s => if s ≤ 0 then 0
      else if s ≤ 1 then μ.real (Subtype.val ⁻¹' Set.Icc 0 s)
      else μ.real Set.univ
    -- Show continuity from the right at t ∈ (0, 1) using continuity from above of finite measure μ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let seq : ℕ → ℝ := fun k => min 1 (t + 1 / ((k : ℝ) + 1))
    have hseq_gt : ∀ k, t < seq k := fun k =>
      lt_min ht.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have hseq_le1 : ∀ k, seq k ≤ 1 := fun k => min_le_left _ _
    have hseq_anti : Antitone (fun k => (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 (seq k)) := by
      intro a b hab x hx
      refine ⟨hx.1, hx.2.trans ?_⟩
      exact min_le_min le_rfl (by
        have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        linarith)
    have hinter : (⋂ k : ℕ, (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 (seq k)) =
        (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 t := by
      ext ⟨x, hx⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
      constructor
      · intro h
        refine ⟨hx.1, ?_⟩
        by_contra hgt
        push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - t))
        have hxk := (h k).2
        have hle_sum : seq k ≤ t + 1 / ((k : ℝ) + 1) := min_le_right _ _
        have h1 : 1 / ((k : ℝ) + 1) < x - t := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : 1 / (x - t) < (k : ℝ) + 1 :=
            lt_of_lt_of_le hk (by exact_mod_cast Nat.le_succ k)
          have h3 := (div_lt_iff₀ (sub_pos.mpr hgt)).mp h2
          linarith
        linarith
      · intro h k
        exact ⟨h.1, h.2.trans (hseq_gt k).le⟩
    have htend_m := tendsto_measure_iInter_atTop
      (fun k => (measurableSet_Icc.preimage measurable_subtype_coe).nullMeasurableSet)
      hseq_anti ⟨0, measure_ne_top μ _⟩
    rw [hinter] at htend_m
    have htend_real : Tendsto (fun k => μ.real (Subtype.val ⁻¹' Set.Icc 0 (seq k)))
        atTop (𝓝 (μ.real (Subtype.val ⁻¹' Set.Icc 0 t))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_m
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend_real ε hε)
    have hkd := hk k le_rfl
    rw [Real.dist_eq] at hkd
    refine ⟨seq k - t, sub_pos.mpr (hseq_gt k), fun s hs hdist => ?_⟩
    have hts : t ≤ s := hs
    have hs_lt : s < seq k := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le ht.1 hts
    have hs_le1 : s ≤ 1 := hs_lt.le.trans (hseq_le1 k)
    have hnt0 : ¬ t ≤ 0 := not_le.mpr ht.1
    have hns0 : ¬ s ≤ 0 := not_le.mpr hs_pos
    have hF_t : F t = μ.real (Subtype.val ⁻¹' Set.Icc 0 t) := by
      simp [F, hnt0, ht.2.le]
    have hF_s : F s = μ.real (Subtype.val ⁻¹' Set.Icc 0 s) := by
      simp [F, hns0, hs_le1]
    have hmono1 : μ.real (Subtype.val ⁻¹' Set.Icc 0 t) ≤ μ.real (Subtype.val ⁻¹' Set.Icc 0 s) :=
      measureReal_mono (Set.preimage_mono (Set.Icc_subset_Icc_right hts))
    have hmono2 : μ.real (Subtype.val ⁻¹' Set.Icc 0 s) ≤
        μ.real (Subtype.val ⁻¹' Set.Icc 0 (seq k)) :=
      measureReal_mono (Set.preimage_mono (Set.Icc_subset_Icc_right hs_lt.le))
    rw [Real.dist_eq]
    change |F s - F t| < ε
    rw [hF_s, hF_t, abs_of_nonneg (sub_nonneg.mpr hmono1)]
    have hkd_pos := (abs_lt.mp hkd).2
    linarith
  have hdecomp : ν = ν.toJordanDecomposition.posPart.toSignedMeasure -
      ν.toJordanDecomposition.negPart.toSignedMeasure :=
    ν.toSignedMeasure_toJordanDecomposition.symm
  have heq : cdfOfSignedMeasure ν = fun s =>
      (if s ≤ 0 then (0 : ℝ) else if s ≤ 1 then
        ν.toJordanDecomposition.posPart.real (Subtype.val ⁻¹' Set.Icc 0 s)
        else ν.toJordanDecomposition.posPart.real Set.univ) -
      (if s ≤ 0 then (0 : ℝ) else if s ≤ 1 then
        ν.toJordanDecomposition.negPart.real (Subtype.val ⁻¹' Set.Icc 0 s)
        else ν.toJordanDecomposition.negPart.real Set.univ) := by
    ext s
    unfold cdfOfSignedMeasure
    split_ifs with h1 h2
    · ring
    · conv_lhs => rw [hdecomp]
      have hm : MeasurableSet ((Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 s) :=
        measurableSet_Icc.preimage measurable_subtype_coe
      simp [Measure.toSignedMeasure_apply_measurable hm, Measure.real]
    · conv_lhs => rw [hdecomp]
      simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, Measure.real]
  rw [heq]
  exact (hmeas_rc ν.toJordanDecomposition.posPart).sub (hmeas_rc ν.toJordanDecomposition.negPart)

private lemma isNormalizedBV_cdfOfSignedMeasure (ν : SignedMeasure I01) :
    IsNormalizedBV (cdfOfSignedMeasure ν) :=
  ⟨boundedVariationOn_cdfOfSignedMeasure ν,
   fun _ ht => cdfOfSignedMeasure_le_zero ν ht,
   fun _ ht => cdfOfSignedMeasure_ge_one ν ht,
   fun _ ht => continuousWithinAt_cdfOfSignedMeasure ν ht⟩

private lemma norm_eq_eVariationOn_cdfOfSignedMeasure
    (ℓ : StrongDual ℝ C(I01, ℝ)) (ν : SignedMeasure I01)
    (hν : ∀ f : C(I01, ℝ), ℓ f = ∫ᵛ x, f x ∂•ν) :
    ‖ℓ‖ = (eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1)).toReal := by
  have hnorm_tv := signed_riesz_norm ℓ ν hν
  apply le_antisymm
  · -- ‖ℓ‖ ≤ (eVariationOn g [0, 1]).toReal from the Riemann–Stieltjes pairing
    refine ℓ.opNorm_le_bound ENNReal.toReal_nonneg fun f => ?_
    have hrs := hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν f
    rw [← hν f] at hrs
    have hle_eps : ∀ ε > 0,
        |ℓ f| ≤ (eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1)).toReal * ‖f‖ + ε := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hrs ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      let N : ℕ := N₀ + 1
      have hN_pos : 0 < N := Nat.succ_pos N₀
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      let t : Fin (N + 1) → ℝ := fun k => (k.1 : ℝ) / (N : ℝ)
      have ht_mono : Monotone t := fun a b hab =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hN_real.le
      have ht0 : t 0 = 0 := by simp [t]
      have ht1 : t (Fin.last N) = 1 := by simp [t]
      have ht_mem : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
        ⟨ht0 ▸ ht_mono (Fin.zero_le k), ht1 ▸ ht_mono (Fin.le_last k)⟩
      have hmesh : ∀ i : Fin N, t i.succ - t i.castSucc < δ := by
        intro i
        have hsub : t i.succ - t i.castSucc = 1 / (N : ℝ) := by
          dsimp [t]
          simp only [Nat.cast_add, Nat.cast_one]
          field_simp [hN_real.ne']
          ring
        rw [hsub, div_lt_iff₀ hN_real]
        have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
        have h2 := (div_lt_iff₀ hδ_pos).mp h1
        linarith
      let ξ : Fin N → I01 := fun i => ⟨t i.castSucc, ht_mem i.castSucc⟩
      have hξ : ∀ i : Fin N, t i.castSucc ≤ (ξ i : ℝ) ∧ (ξ i : ℝ) ≤ t i.succ := fun i =>
        ⟨le_rfl, ht_mono (Fin.castSucc_le_succ i)⟩
      have hclose := hδ N hN_pos t ht_mono ht0 ht1 hmesh ξ hξ
      have hsum_le : |∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
            cdfOfSignedMeasure ν (t i.castSucc))| ≤
          (eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1)).toReal * ‖f‖ := by
        have h1 : |∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc))| ≤
            ∑ i : Fin N, |f (ξ i)| * |cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc)| := by
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun i : Fin N => f (ξ i) *
              (cdfOfSignedMeasure ν (t i.succ) - cdfOfSignedMeasure ν (t i.castSucc))) Finset.univ
        have h2 : (∑ i : Fin N, |f (ξ i)| * |cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc)|) ≤
            (∑ i : Fin N, |cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc)|) * ‖f‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have hf_le : |f (ξ i)| ≤ ‖f‖ := by
            simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (ξ i)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
        have h3 : (∑ i : Fin N, |cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc)|) ≤
            (eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1)).toReal := by
          have hfin : eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1) ≠ ⊤ :=
            boundedVariationOn_cdfOfSignedMeasure ν
          let tNat : ℕ → ℝ := fun k => if hk : k ≤ N then t ⟨k, Nat.lt_succ_of_le hk⟩ else 1
          have htNat_mono : Monotone tNat := by
            intro a b hab
            dsimp only [tNat]
            split_ifs with ha hb
            · exact ht_mono hab
            · exact (ht_mem ⟨a, Nat.lt_succ_of_le ha⟩).2
            · omega
            · exact le_rfl
          have htNat_mem : ∀ k, tNat k ∈ Set.Icc (0 : ℝ) 1 := by
            intro k; dsimp only [tNat]
            split_ifs with hk
            · exact ht_mem ⟨k, Nat.lt_succ_of_le hk⟩
            · exact ⟨zero_le_one, le_rfl⟩
          have he : (∑ i : Fin N,
                edist (cdfOfSignedMeasure ν (t i.succ)) (cdfOfSignedMeasure ν (t i.castSucc))) ≤
              eVariationOn (cdfOfSignedMeasure ν) (Set.Icc 0 1) := by
            have he' := eVariationOn.sum_le (f := cdfOfSignedMeasure ν) (n := N)
              htNat_mono htNat_mem
            refine le_trans (le_of_eq ?_) he'
            rw [← Fin.sum_univ_eq_sum_range
              (fun i => edist (cdfOfSignedMeasure ν (tNat (i + 1)))
                (cdfOfSignedMeasure ν (tNat i)))]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi1 : i.1 + 1 ≤ N := i.isLt
            have hi0 : i.1 ≤ N := i.isLt.le
            simp [tNat, hi1, hi0]
            rfl
          have htoReal := ENNReal.toReal_mono hfin he
          rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at htoReal
          simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg f)))
      have htri : |ℓ f| ≤ |∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
            cdfOfSignedMeasure ν (t i.castSucc))| +
          |(∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
            cdfOfSignedMeasure ν (t i.castSucc))) - ℓ f| := by
        have : ℓ f = (∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc))) -
            ((∑ i : Fin N, f (ξ i) * (cdfOfSignedMeasure ν (t i.succ) -
              cdfOfSignedMeasure ν (t i.castSucc))) - ℓ f) := by ring
        conv_lhs => rw [this]
        exact abs_sub _ _
      linarith
    rw [Real.norm_eq_abs]
    by_contra hgt
    push Not at hgt
    linarith [hle_eps _ (half_pos (sub_pos.mpr hgt))]
  · -- (eVariationOn g [0, 1]).toReal ≤ ν.totalVariation.real univ = ‖ℓ‖
    rw [hnorm_tv, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (eVariationOn_cdfOfSignedMeasure_le ν)


private lemma exists_signedMeasure_of_isNormalizedBV {g : ℝ → ℝ} (hg : IsNormalizedBV g) :
    ∃ ν : SignedMeasure I01, cdfOfSignedMeasure ν = g := by
  rcases hg with ⟨hbv, hg0, hg1, hgrc⟩
  -- Jordan decomposition of g on [0, 1]: g = g₁ - g₂ with g₁, g₂ monotone, 0 at 0, r.c. on (0, 1)
  let g₁ : ℝ → ℝ := variationOnFromTo g (Set.Icc 0 1) 0
  let g₂ : ℝ → ℝ := fun t => variationOnFromTo g (Set.Icc 0 1) 0 t - g t
  have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 1) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩
  have hg₂_mono : MonotoneOn g₂ (Set.Icc 0 1) :=
    variationOnFromTo.sub_self_monotoneOn hbv.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩
  have hg₁_0 : g₁ 0 = 0 := variationOnFromTo.self g (Set.Icc 0 1) 0
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂, variationOnFromTo.self, hg0 0 le_rfl]
  have hrc_inter : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt g (Set.Icc 0 1 ∩ Set.Ici t) t :=
    fun t ht => (hgrc t ht).mono Set.inter_subset_right
  have hg₁_rc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt g₁ (Set.Ici t) t := by
    intro t ht
    have h1 := hbv.continuousWithinAt_variationOnFromTo_inter_Ici
      ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ (hrc_inter t ht)
    have hnhds : 𝓝[Set.Icc (0 : ℝ) 1 ∩ Set.Ici t] t = 𝓝[Set.Ici t] t := by
      refine nhdsWithin_eq_iff_eventuallyEqSet.mpr ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      simp [hy.1.le, hy.2.le]
    rwa [ContinuousWithinAt, hnhds] at h1
  have hg₂_rc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt g₂ (Set.Ici t) t :=
    fun t ht => (hg₁_rc t ht).sub (hgrc t ht)
  let S₁ := stieltjesOfMonotoneOnIcc hg₁_mono hg₁_0 hg₁_rc
  let S₂ := stieltjesOfMonotoneOnIcc hg₂_mono hg₂_0 hg₂_rc
  let μ₁ : Measure I01 := Measure.comap Subtype.val S₁.measure
  let μ₂ : Measure I01 := Measure.comap Subtype.val S₂.measure
  have hemb : MeasurableEmbedding (Subtype.val : I01 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hμ₁_Icc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      μ₁ (Subtype.val ⁻¹' Set.Icc 0 t) = ENNReal.ofReal (g₁ t) := by
    intro t ht
    rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _
      (measurableSet_Icc.preimage measurable_subtype_coe)]
    have himg : (Subtype.val : I01 → ℝ) '' (Subtype.val ⁻¹' Set.Icc 0 t) = Set.Icc 0 t := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_Icc, Subtype.exists]
      exact ⟨fun ⟨z, _, hz, heq⟩ => heq ▸ hz,
        fun hy => ⟨y, ⟨hy.1, hy.2.trans ht.2⟩, hy, rfl⟩⟩
    rw [himg]
    exact stieltjesOfMonotoneOnIcc_measure_Icc hg₁_mono hg₁_0 hg₁_rc ht
  have hμ₂_Icc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      μ₂ (Subtype.val ⁻¹' Set.Icc 0 t) = ENNReal.ofReal (g₂ t) := by
    intro t ht
    rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _
      (measurableSet_Icc.preimage measurable_subtype_coe)]
    have himg : (Subtype.val : I01 → ℝ) '' (Subtype.val ⁻¹' Set.Icc 0 t) = Set.Icc 0 t := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_Icc, Subtype.exists]
      exact ⟨fun ⟨z, _, hz, heq⟩ => heq ▸ hz,
        fun hy => ⟨y, ⟨hy.1, hy.2.trans ht.2⟩, hy, rfl⟩⟩
    rw [himg]
    exact stieltjesOfMonotoneOnIcc_measure_Icc hg₂_mono hg₂_0 hg₂_rc ht
  have hpre_univ : (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 1 = Set.univ := by
    ext ⟨x, hx⟩; exact ⟨fun _ => trivial, fun _ => hx⟩
  have : IsFiniteMeasure μ₁ :=
    ⟨by rw [← hpre_univ, hμ₁_Icc 1 ⟨zero_lt_one, le_rfl⟩]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ₂ :=
    ⟨by rw [← hpre_univ, hμ₂_Icc 1 ⟨zero_lt_one, le_rfl⟩]; exact ENNReal.ofReal_lt_top⟩
  let ν : SignedMeasure I01 := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  refine ⟨ν, ?_⟩
  ext t
  by_cases ht0 : t ≤ 0
  · rw [cdfOfSignedMeasure_le_zero ν ht0, hg0 t ht0]
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · have ht_mem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      have hnt0 : ¬ t ≤ 0 := not_le.mpr ht0
      have hm_t : MeasurableSet ((Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 t) :=
        measurableSet_Icc.preimage measurable_subtype_coe
      simp only [cdfOfSignedMeasure, hnt0, ht1, ↓reduceIte, ν, sub_apply,
        Measure.toSignedMeasure_apply_measurable hm_t,
        Measure.real, hμ₁_Icc t ht_mem, hμ₂_Icc t ht_mem]
      have hg₁_nn : 0 ≤ g₁ t := hg₁_0 ▸ hg₁_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1⟩ ht0.le
      have hg₂_nn : 0 ≤ g₂ t := hg₂_0 ▸ hg₂_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1⟩ ht0.le
      rw [ENNReal.toReal_ofReal hg₁_nn, ENNReal.toReal_ofReal hg₂_nn]
      dsimp [g₁, g₂]
      ring
    · push Not at ht1
      rw [cdfOfSignedMeasure_ge_one ν ht1.le, hg1 t ht1.le]
      have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      have hn10 : ¬ (1 : ℝ) ≤ 0 := by norm_num
      have hm_1 : MeasurableSet ((Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 1) :=
        measurableSet_Icc.preimage measurable_subtype_coe
      simp only [cdfOfSignedMeasure, hn10, le_refl, ↓reduceIte, ν, sub_apply,
        Measure.toSignedMeasure_apply_measurable hm_1,
        Measure.real, hμ₁_Icc 1 h1, hμ₂_Icc 1 h1]
      have hg₁_nn : 0 ≤ g₁ 1 :=
        hg₁_0 ▸ hg₁_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hg₂_nn : 0 ≤ g₂ 1 :=
        hg₂_0 ▸ hg₂_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      rw [ENNReal.toReal_ofReal hg₁_nn, ENNReal.toReal_ofReal hg₂_nn]
      dsimp [g₁, g₂]
      ring

/-! ### Signed measure induced functional -/

private def signedIntegralDual (ν : SignedMeasure I01) : StrongDual ℝ C(I01, ℝ) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← ν.totalVariation_eq_variation]; infer_instance
  exact LinearMap.mkContinuous
    { toFun := fun f => ∫ᵛ x, f x ∂•ν
      map_add' := fun f g =>
        VectorMeasure.integral_fun_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => VectorMeasure.integral_fun_smul ν _ c f }
    (ν.variation.real Set.univ)
    (fun f => by
      have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν)
        (B := ContinuousLinearMap.lsmul ℝ ℝ) (Filter.Eventually.of_forall f.norm_coe_le_norm)
      have hlsmul : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ = 1 := by simp
      rw [hlsmul, mul_one, mul_comm] at h
      exact h)

/-! ### Main theorems (Friedman Theorem 4.14.8, Corollaries 4.14.9 and 4.14.10) -/

/-- **Friedman Theorem 4.14.8 & Corollary 4.14.9 / 4.14.10** (*Foundations of Modern Analysis*,
printed pp. 182–184):
For every continuous linear functional `ℓ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)`, there exists a
unique normalized function of bounded variation `g : ℝ → ℝ` (`IsNormalizedBV g`) representing `ℓ`
via the Riemann–Stieltjes integral `HasRiemannStieltjesIntegral f g (ℓ f)` for all `f`, and
satisfying `‖ℓ‖ = (eVariationOn g (Set.Icc 0 1)).toReal`. -/
theorem dual_continuous_Icc_existsUnique_normalizedBV
    (ℓ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃! g : ℝ → ℝ, IsNormalizedBV g ∧
      (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), HasRiemannStieltjesIntegral f g (ℓ f)) ∧
      ‖ℓ‖ = (eVariationOn g (Set.Icc 0 1)).toReal := by
  obtain ⟨ν, hν, hν_uniq⟩ := signed_riesz_representation ℓ
  refine ⟨cdfOfSignedMeasure ν,
    ⟨isNormalizedBV_cdfOfSignedMeasure ν,
     fun f => by rw [hν f]; exact hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν f,
     norm_eq_eVariationOn_cdfOfSignedMeasure ℓ ν hν⟩, ?_⟩
  rintro g ⟨hg_nbv, hg_rs, _⟩
  obtain ⟨μ, rfl⟩ := exists_signedMeasure_of_isNormalizedBV hg_nbv
  have hμ_eq : μ = ν := hν_uniq μ fun f => by
    have h1 := hasRiemannStieltjesIntegral_cdfOfSignedMeasure μ f
    exact hasRiemannStieltjesIntegral_unique (hg_rs f) h1
  rw [hμ_eq]

/-- **Inverse direction of Friedman Corollary 4.14.9 / 4.14.10** (printed pp. 183–184):
Every normalized function of bounded variation `g : ℝ → ℝ` defines a unique continuous linear
functional `ℓ` on `C([0, 1], ℝ)` through the Riemann–Stieltjes integral, with operator norm equal
to the total variation `(eVariationOn g (Set.Icc 0 1)).toReal`. -/
theorem normalizedBV_existsUnique_dual_continuous_Icc
    {g : ℝ → ℝ} (hg : IsNormalizedBV g) :
    ∃! ℓ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), HasRiemannStieltjesIntegral f g (ℓ f)) ∧
      ‖ℓ‖ = (eVariationOn g (Set.Icc 0 1)).toReal := by
  obtain ⟨ν, rfl⟩ := exists_signedMeasure_of_isNormalizedBV hg
  let ℓ := signedIntegralDual ν
  refine ⟨ℓ, ⟨fun f => hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν f,
    norm_eq_eVariationOn_cdfOfSignedMeasure ℓ ν fun _ => rfl⟩, ?_⟩
  rintro ℓ' ⟨hℓ'_rs, _⟩
  ext f
  exact hasRiemannStieltjesIntegral_unique (hℓ'_rs f)
    (hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν f)

/-- **Friedman Corollary 4.14.9 / 4.14.10, linear isometric bijection** (*Foundations of Modern
Analysis*, printed pp. 183–184):
There exists a linear isometric bijection `Φ : StrongDual ℝ C([0, 1], ℝ) ≃ {g // IsNormalizedBV g}`
pairing `ℓ` with `Φ ℓ` through the Riemann–Stieltjes integral and preserving the norm
`‖ℓ‖ = (eVariationOn (Φ ℓ).1 (Set.Icc 0 1)).toReal`. -/
theorem dual_continuous_Icc_iso_normalizedBV :
    ∃ Φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ≃ {g : ℝ → ℝ // IsNormalizedBV g},
      (∀ ℓ₁ ℓ₂ t, (Φ (ℓ₁ + ℓ₂)).1 t = (Φ ℓ₁).1 t + (Φ ℓ₂).1 t) ∧
      (∀ c ℓ t, (Φ (c • ℓ)).1 t = c * (Φ ℓ).1 t) ∧
      (∀ ℓ (f : C(Set.Icc (0 : ℝ) 1, ℝ)), HasRiemannStieltjesIntegral f (Φ ℓ).1 (ℓ f)) ∧
      (∀ ℓ, ‖ℓ‖ = (eVariationOn (Φ ℓ).1 (Set.Icc 0 1)).toReal) := by
  let toFun : StrongDual ℝ C(I01, ℝ) → {g : ℝ → ℝ // IsNormalizedBV g} := fun ℓ =>
    ⟨(dual_continuous_Icc_existsUnique_normalizedBV ℓ).choose,
     (dual_continuous_Icc_existsUnique_normalizedBV ℓ).choose_spec.1.1⟩
  let invFun : {g : ℝ → ℝ // IsNormalizedBV g} → StrongDual ℝ C(I01, ℝ) := fun g =>
    (normalizedBV_existsUnique_dual_continuous_Icc g.2).choose
  have hto_spec : ∀ ℓ,
      (∀ f : C(I01, ℝ), HasRiemannStieltjesIntegral f (toFun ℓ).1 (ℓ f)) ∧
      ‖ℓ‖ = (eVariationOn (toFun ℓ).1 (Set.Icc 0 1)).toReal :=
    fun ℓ => (dual_continuous_Icc_existsUnique_normalizedBV ℓ).choose_spec.1.2
  have hinv_spec : ∀ g : {g : ℝ → ℝ // IsNormalizedBV g},
      (∀ f : C(I01, ℝ), HasRiemannStieltjesIntegral f g.1 (invFun g f)) ∧
      ‖invFun g‖ = (eVariationOn g.1 (Set.Icc 0 1)).toReal :=
    fun g => (normalizedBV_existsUnique_dual_continuous_Icc g.2).choose_spec.1
  let Φ : StrongDual ℝ C(I01, ℝ) ≃ {g : ℝ → ℝ // IsNormalizedBV g} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ℓ => by
        ext f
        exact hasRiemannStieltjesIntegral_unique ((hinv_spec (toFun ℓ)).1 f) ((hto_spec ℓ).1 f)
      right_inv := fun g => by
        apply Subtype.ext
        exact (dual_continuous_Icc_existsUnique_normalizedBV (invFun g)).unique
          ⟨(toFun (invFun g)).2, (hto_spec (invFun g)).1, (hto_spec (invFun g)).2⟩
          ⟨g.2, (hinv_spec g).1, (hinv_spec g).2⟩ }
  refine ⟨Φ, ?_, ?_, fun ℓ => (hto_spec ℓ).1, fun ℓ => (hto_spec ℓ).2⟩
  · -- Additivity: Φ (ℓ₁ + ℓ₂) = Φ ℓ₁ + Φ ℓ₂
    intro ℓ₁ ℓ₂ t
    obtain ⟨ν₁, hν₁⟩ := exists_signedMeasure_of_isNormalizedBV (Φ ℓ₁).2
    obtain ⟨ν₂, hν₂⟩ := exists_signedMeasure_of_isNormalizedBV (Φ ℓ₂).2
    have hℓ₁ : ∀ f : C(I01, ℝ), ℓ₁ f = ∫ᵛ x, f x ∂•ν₁ := fun f =>
      hasRiemannStieltjesIntegral_unique ((hto_spec ℓ₁).1 f)
        (hν₁ ▸ hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν₁ f)
    have hℓ₂ : ∀ f : C(I01, ℝ), ℓ₂ f = ∫ᵛ x, f x ∂•ν₂ := fun f =>
      hasRiemannStieltjesIntegral_unique ((hto_spec ℓ₂).1 f)
        (hν₂ ▸ hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν₂ f)
    have hadd_int : ∀ f : C(I01, ℝ), (ℓ₁ + ℓ₂) f = ∫ᵛ x, f x ∂•(ν₁ + ν₂) := by
      intro f
      have : IsFiniteMeasure ν₁.variation := by
        rw [← ν₁.totalVariation_eq_variation]; infer_instance
      have : IsFiniteMeasure ν₂.variation := by
        rw [← ν₂.totalVariation_eq_variation]; infer_instance
      have hf₁ : ν₁.Integrable f :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf₂ : ν₂.Integrable f :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [add_apply, hℓ₁ f, hℓ₂ f,
        VectorMeasure.integral_add_vectorMeasure hf₁ hf₂]
    have hΦ_eq : (Φ (ℓ₁ + ℓ₂)).1 = cdfOfSignedMeasure (ν₁ + ν₂) :=
      (dual_continuous_Icc_existsUnique_normalizedBV (ℓ₁ + ℓ₂)).unique
        ⟨(Φ (ℓ₁ + ℓ₂)).2, (hto_spec (ℓ₁ + ℓ₂)).1, (hto_spec (ℓ₁ + ℓ₂)).2⟩
        ⟨isNormalizedBV_cdfOfSignedMeasure (ν₁ + ν₂),
         fun f => by rw [hadd_int f]; exact hasRiemannStieltjesIntegral_cdfOfSignedMeasure _ f,
         norm_eq_eVariationOn_cdfOfSignedMeasure (ℓ₁ + ℓ₂) (ν₁ + ν₂) hadd_int⟩
    rw [hΦ_eq, ← hν₁, ← hν₂]
    unfold cdfOfSignedMeasure
    split_ifs <;> simp
  · -- Scalar homogeneity: Φ (c • ℓ) = c • Φ ℓ
    intro c ℓ t
    obtain ⟨ν, hν⟩ := exists_signedMeasure_of_isNormalizedBV (Φ ℓ).2
    have hℓ : ∀ f : C(I01, ℝ), ℓ f = ∫ᵛ x, f x ∂•ν := fun f =>
      hasRiemannStieltjesIntegral_unique ((hto_spec ℓ).1 f)
        (hν ▸ hasRiemannStieltjesIntegral_cdfOfSignedMeasure ν f)
    have hsmul_int : ∀ f : C(I01, ℝ), (c • ℓ) f = ∫ᵛ x, f x ∂•(c • ν) := by
      intro f
      rw [smul_apply, hℓ f, smul_eq_mul]
      simpa only [smul_eq_mul] using
        (VectorMeasure.integral_smul_vectorMeasure (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ)
          f c).symm
    have hΦ_eq : (Φ (c • ℓ)).1 = cdfOfSignedMeasure (c • ν) :=
      (dual_continuous_Icc_existsUnique_normalizedBV (c • ℓ)).unique
        ⟨(Φ (c • ℓ)).2, (hto_spec (c • ℓ)).1, (hto_spec (c • ℓ)).2⟩
        ⟨isNormalizedBV_cdfOfSignedMeasure (c • ν),
         fun f => by rw [hsmul_int f]; exact hasRiemannStieltjesIntegral_cdfOfSignedMeasure _ f,
         norm_eq_eVariationOn_cdfOfSignedMeasure (c • ℓ) (c • ν) hsmul_int⟩
    rw [hΦ_eq, ← hν]
    unfold cdfOfSignedMeasure
    split_ifs <;> simp

end AnalysisBase.BoundedVariation
