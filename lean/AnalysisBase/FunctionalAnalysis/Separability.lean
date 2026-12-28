/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Separability and metrizability of weak and weak-\* balls

This module formalizes Section 3.6 (pp. 73–76) and Exercise 3.24 (p. 85) of Brezis, *Functional
Analysis, Sobolev Spaces and Partial Differential Equations*
(`brezisFunctionalAnalysisSobolev2010`), relating separability of a normed space and its dual to
reflexivity and to the metrizability of closed unit balls in the weak-\* and weak topologies:

* `AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace`
  (**Brezis, Theorem 3.26, p. 73**): if the strong dual `StrongDual ℝ E` of a real normed space `E`
  is separable, then `E` is separable.
* `AnalysisBase.FunctionalAnalysis.reflexive_and_separableSpace_iff_strongDual`
  (**Brezis, Corollary 3.27, p. 73**): a real Banach space `E` is reflexive and separable if and
  only if its strong dual `StrongDual ℝ E` is reflexive and separable (accompanied by
  `AnalysisBase.FunctionalAnalysis.separableSpace_iff_separableSpace_strongDual_of_reflexive`).
* `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace`
  (**Brezis, Theorem 3.28, p. 74**): the closed unit ball of `StrongDual ℝ E` equipped with the
  weak-\* topology (`WeakDual ℝ E`) is metrizable if and only if `E` is separable.
* `metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual`
  (**Brezis, Theorem 3.29, p. 74; Exercise 3.24, p. 85**): the closed unit ball of `E` equipped
  with the weak topology (`WeakSpace ℝ E`) is metrizable if and only if `StrongDual ℝ E` is
  separable.
-/

open Filter Set Topology
open scoped BigOperators

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Theorem 3.26 (p. 73).** If the strong dual `StrongDual ℝ E` of a real normed space
`E` is separable, then `E` is separable. -/
theorem separableSpace_of_strongDual_separableSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E :=
  separableSpace_of_separableSpace_strongDual

/-- If a real normed space `E` is reflexive, then its strong dual `StrongDual ℝ E` is reflexive. -/
theorem reflexive_strongDual_of_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) := by
  intro Ψ
  let f : StrongDual ℝ E := Ψ.comp (NormedSpace.inclusionInDoubleDual ℝ E)
  refine ⟨f, ?_⟩
  apply ContinuousLinearMap.ext
  intro ξ
  obtain ⟨x, rfl⟩ := hE ξ
  rfl

/-- **Brezis, Corollary 3.21.** A real Banach space `E` is reflexive if and only if its strong dual
`StrongDual ℝ E` is reflexive. -/
theorem reflexive_iff_strongDual_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) := by
  refine ⟨reflexive_strongDual_of_reflexive, fun hE' ξ => ?_⟩
  let J : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDualLi ℝ
  let M : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
    LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap
  have hM_range : (M : Set (StrongDual ℝ (StrongDual ℝ E))) = Set.range J := rfl
  have hM_closed : IsClosed (M : Set (StrongDual ℝ (StrongDual ℝ E))) := by
    rw [hM_range]
    exact J.isometry.isUniformInducing.isComplete_range.isClosed
  by_contra hξ
  have hξM : ξ ∉ (M : Set (StrongDual ℝ (StrongDual ℝ E))) := hξ
  obtain ⟨Ψ, u, hΨM, hΨξ⟩ :=
    geometric_hahn_banach_closed_point M.convex hM_closed hξM
  have hu_pos : 0 < u := by simpa using hΨM 0 M.zero_mem
  have hΨ_zero : ∀ z ∈ M, Ψ z = 0 := by
    intro z hz
    by_contra hΨz
    have hmem : (u / Ψ z) • z ∈ M := M.smul_mem (u / Ψ z) hz
    have hlt := hΨM _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hΨz] at hlt
    exact lt_irrefl u hlt
  obtain ⟨f, hf⟩ := hE' Ψ
  have hf_zero : f = 0 := by
    ext x
    have hxM : NormedSpace.inclusionInDoubleDual ℝ E x ∈ M := ⟨x, rfl⟩
    have h1 : Ψ (NormedSpace.inclusionInDoubleDual ℝ E x) = 0 := hΨ_zero _ hxM
    have h2 :
        NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E) f
            (NormedSpace.inclusionInDoubleDual ℝ E x) =
          Ψ (NormedSpace.inclusionInDoubleDual ℝ E x) :=
      congr_arg (fun Φ => Φ (NormedSpace.inclusionInDoubleDual ℝ E x)) hf
    simpa [NormedSpace.inclusionInDoubleDual] using h2.trans h1
  have hΨ0 : Ψ = 0 := by
    rw [← hf, hf_zero, map_zero]
  simp only [hΨ0, zero_apply] at hΨξ
  linarith

/-- In a reflexive real normed space `E`, `E` is separable if and only if its strong dual
`StrongDual ℝ E` is separable. -/
theorem separableSpace_iff_separableSpace_strongDual_of_reflexive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    TopologicalSpace.SeparableSpace E ↔ TopologicalSpace.SeparableSpace (StrongDual ℝ E) := by
  refine ⟨fun hsep => ?_, fun _ => separableSpace_of_separableSpace_strongDual⟩
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) :=
    hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ E).continuous
  exact separableSpace_of_separableSpace_strongDual (E := StrongDual ℝ E)

/-- **Brezis, Corollary 3.27 (p. 73).** A real Banach space `E` is reflexive and separable if and
only if its strong dual `StrongDual ℝ E` is reflexive and separable. -/
theorem reflexive_and_separableSpace_iff_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
        TopologicalSpace.SeparableSpace E) ↔
      (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) ∧
        TopologicalSpace.SeparableSpace (StrongDual ℝ E)) := by
  constructor
  · rintro ⟨hE_refl, hE_sep⟩
    exact ⟨reflexive_strongDual_of_reflexive hE_refl,
      (separableSpace_iff_separableSpace_strongDual_of_reflexive hE_refl).mp hE_sep⟩
  · rintro ⟨hE'_refl, hE'_sep⟩
    exact ⟨reflexive_iff_strongDual_reflexive.mpr hE'_refl,
      separableSpace_of_separableSpace_strongDual⟩

private lemma exists_finset_ball_dist_lt_of_withSeminorms
    {X ι : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {p : SeminormFamily ℝ X ι} (hp : WithSeminorms p)
    {B : Set X} (h0 : (0 : X) ∈ B) [TopologicalSpace.MetrizableSpace B]
    (n : ℕ) :
    letI : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
    ∃ (s : Finset ι) (r : ℝ), 0 < r ∧
      ∀ (x : X) (hx : x ∈ B), (∀ i ∈ s, p i x < r) →
        dist (⟨x, hx⟩ : B) ⟨0, h0⟩ < 1 / (n + 1 : ℝ) := by
  let _ : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  have hball : Metric.ball (⟨0, h0⟩ : B) (1 / (n + 1 : ℝ)) ∈ 𝓝 (⟨0, h0⟩ : B) :=
    Metric.ball_mem_nhds _ (one_div_pos.mpr (Nat.cast_add_one_pos n))
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hball
  rcases hball with ⟨W, hW_nhds, hW_sub⟩
  rcases (hp.mem_nhds_iff 0 W).mp hW_nhds with ⟨s, r, hr_pos, hsr_sub⟩
  refine ⟨s, r, hr_pos, fun x hx hx_lt => ?_⟩
  have hx_mem : x ∈ (s.sup p).ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hr_pos hx_lt
  exact Metric.mem_ball.mp (hW_sub (hsr_sub hx_mem))

private lemma eq_of_forall_dist_lt_one_div {α : Type*} [MetricSpace α] {a b : α}
    (h : ∀ n : ℕ, dist a b < 1 / (n + 1 : ℝ)) : a = b := by
  by_contra hne
  have hpos : 0 < dist a b := dist_pos.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist a b)
  have hlt : 1 / (N + 1 : ℝ) < dist a b := by
    have hN_pos : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
    rw [div_lt_iff₀ hN_pos, mul_comm]
    refine (div_lt_iff₀ hpos).mp (hN.trans ?_)
    exact_mod_cast Nat.lt_succ_self N
  linarith [h N]

/-- **Brezis, Theorem 3.28 (p. 74).** The closed unit ball of `StrongDual ℝ E` equipped with the
weak-\* topology (`WeakDual ℝ E`) is metrizable if and only if `E` is separable. -/
theorem metrizableSpace_weakDual_closedBall_iff_separableSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.MetrizableSpace
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 :
          Set (WeakDual ℝ E)) ↔
      TopologicalSpace.SeparableSpace E := by
  let Bstar : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  refine ⟨fun hMetr => ?_, fun _ =>
    WeakDual.metrizable_of_isCompact ℝ E Bstar (WeakDual.isCompact_closedBall 0 1)⟩
  let _ : MetricSpace Bstar := TopologicalSpace.metrizableSpaceMetric Bstar
  have h0 : (0 : WeakDual ℝ E) ∈ Bstar := by simp [Bstar]
  choose s r hr_pos hsr using
    exists_finset_ball_dist_lt_of_withSeminorms (WeakDual.withSeminorms ℝ E) h0
  let D : Set E := ⋃ n : ℕ, (s n : Set E)
  have hD_count : D.Countable := Set.countable_iUnion fun n => (s n).countable_toSet
  let K : Submodule ℝ E := (Submodule.span ℝ D).topologicalClosure
  have hK_sep : TopologicalSpace.IsSeparable (K : Set E) :=
    (hD_count.isSeparable.span (R := ℝ)).closure
  have hK_top : (K : Set E) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    by_contra hyK
    obtain ⟨f, u, hfK, hfy⟩ :=
      geometric_hahn_banach_closed_point K.convex (Submodule.isClosed_topologicalClosure _) hyK
    have hu_pos : 0 < u := by simpa using hfK 0 K.zero_mem
    have hf_zero : ∀ z ∈ K, f z = 0 := by
      intro z hz
      by_contra hfz
      have hmem : (u / f z) • z ∈ K := K.smul_mem (u / f z) hz
      have hlt := hfK _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfz] at hlt
      exact lt_irrefl u hlt
    have hf_ne : ‖f‖ ≠ 0 := by
      intro hf0
      rw [norm_eq_zero] at hf0
      simp only [hf0, zero_apply] at hfy
      linarith
    let g : WeakDual ℝ E := StrongDual.toWeakDual (‖f‖⁻¹ • f)
    have hg_mem : g ∈ Bstar := by
      simp [Bstar, g, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hf_ne]
    have hg_dist : ∀ n : ℕ, dist (⟨g, hg_mem⟩ : Bstar) ⟨0, h0⟩ < 1 / (n + 1 : ℝ) := by
      intro n
      refine hsr n g hg_mem fun x hx => ?_
      have hxK : x ∈ K :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, hx⟩))
      have hgx : g x = 0 := by
        change (‖f‖⁻¹ • f) x = 0
        simp [hf_zero x hxK]
      simpa [WeakDual.seminormFamily_apply, hgx] using hr_pos n
    have hg_eq := congr_arg Subtype.val (eq_of_forall_dist_lt_one_div hg_dist)
    have hf0 : ‖f‖⁻¹ • f = 0 := StrongDual.toWeakDual.injective hg_eq
    have hfy0 : f y = 0 := by
      have hf_eq := (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero hf_ne)
      exact congr_arg (fun h : StrongDual ℝ E => h y) hf_eq
    linarith
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hK_top]
  exact hK_sep

/-- **Brezis, Theorem 3.29 (p. 74) and Exercise 3.24 (p. 85).** The closed unit ball of a real
normed space `E` equipped with the weak topology (`WeakSpace ℝ E`) is metrizable if and only if
its strong dual `StrongDual ℝ E` is separable. -/
theorem metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.MetrizableSpace
        ((toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall (0 : E) 1 :
          Set (WeakSpace ℝ E)) ↔
      TopologicalSpace.SeparableSpace (StrongDual ℝ E) := by
  classical
  let B : Set (WeakSpace ℝ E) := (toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall (0 : E) 1
  constructor
  · intro hMetr
    let _ : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
    have h0 : (0 : WeakSpace ℝ E) ∈ B := by simp [B]
    let p : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
      LinearMap.toSeminormFamily (topDualPairing ℝ E).flip
    have hp : WithSeminorms p := LinearMap.weakBilin_withSeminorms (topDualPairing ℝ E).flip
    choose s r hr_pos hsr using exists_finset_ball_dist_lt_of_withSeminorms hp h0
    let D : Set (StrongDual ℝ E) := ⋃ n : ℕ, (s n : Set (StrongDual ℝ E))
    have hD_count : D.Countable := Set.countable_iUnion fun n => (s n).countable_toSet
    let K : Submodule ℝ (StrongDual ℝ E) := (Submodule.span ℝ D).topologicalClosure
    have hK_sep : TopologicalSpace.IsSeparable (K : Set (StrongDual ℝ E)) :=
      (hD_count.isSeparable.span (R := ℝ)).closure
    have hK_top : (K : Set (StrongDual ℝ E)) = Set.univ := by
      ext g₀
      simp only [Set.mem_univ, iff_true]
      by_contra hg₀K
      obtain ⟨Φ, u, hΦK, hΦg₀⟩ :=
        geometric_hahn_banach_closed_point K.convex (Submodule.isClosed_topologicalClosure _) hg₀K
      have hu_pos : 0 < u := by simpa using hΦK 0 K.zero_mem
      have hΦ_zero : ∀ f ∈ K, Φ f = 0 := by
        intro f hf
        by_contra hΦf
        have hmem : (u / Φ f) • f ∈ K := K.smul_mem (u / Φ f) hf
        have hlt := hΦK _ hmem
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hΦf] at hlt
        exact lt_irrefl u hlt
      have hΦ_ne : ‖Φ‖ ≠ 0 := by
        intro hΦ0
        rw [norm_eq_zero] at hΦ0
        simp only [hΦ0, zero_apply] at hΦg₀
        linarith
      have hΦ_pos : 0 < ‖Φ‖ := lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm hΦ_ne)
      let ξ : StrongDual ℝ (StrongDual ℝ E) := ‖Φ‖⁻¹ • Φ
      have hξ_norm : ‖ξ‖ ≤ 1 := by
        simp [ξ, norm_smul, inv_mul_cancel₀ hΦ_ne]
      have hξg₀_pos : 0 < ξ g₀ := by
        change 0 < ‖Φ‖⁻¹ * Φ g₀
        exact mul_pos (inv_pos.mpr hΦ_pos) (hu_pos.trans hΦg₀)
      let δ : ℝ := ξ g₀ / 2
      have hδ_pos : 0 < δ := half_pos hξg₀_pos
      have h_eval_cont : Continuous (fun z : B => g₀ ((toWeakSpace ℝ E).symm z.1)) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ E).flip g₀).comp continuous_subtype_val
      have h_contAt : ContinuousAt (fun z : B => g₀ ((toWeakSpace ℝ E).symm z.1)) ⟨0, h0⟩ :=
        h_eval_cont.continuousAt
      obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp h_contAt δ hδ_pos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn_lt : 1 / (n + 1 : ℝ) < ε := by
        have hn_pos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
        rw [div_lt_iff₀ hn_pos, mul_comm]
        refine (div_lt_iff₀ hε_pos).mp (hn.trans ?_)
        exact_mod_cast Nat.lt_succ_self n
      have hη_pos : 0 < min (r n) δ := lt_min (hr_pos n) hδ_pos
      obtain ⟨x, hx_norm, hx_approx⟩ :=
        finset_goldstine ξ hξ_norm (insert g₀ (s n)) hη_pos
      let w : WeakSpace ℝ E := toWeakSpace ℝ E x
      have hw_mem : w ∈ B := by
        simp [B, w, Metric.mem_closedBall, dist_zero_right, hx_norm]
      have hw_dist : dist (⟨w, hw_mem⟩ : B) ⟨0, h0⟩ < 1 / (n + 1 : ℝ) := by
        refine hsr n w hw_mem fun f hf => ?_
        have hfK : f ∈ K :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, hf⟩))
        have hξf : ξ f = 0 := by
          change ‖Φ‖⁻¹ * Φ f = 0
          simp [hΦ_zero f hfK]
        have hlt := hx_approx f (Finset.mem_insert_of_mem hf)
        rw [hξf, sub_zero] at hlt
        have hp_apply : p f w = |f x| := Real.norm_eq_abs (f x)
        rw [hp_apply]
        exact hlt.trans_le (min_le_left (r n) δ)
      have hg₀_small : |g₀ x| < δ := by
        have hlt := hε (hw_dist.trans hn_lt)
        simpa [w, Real.dist_eq] using hlt
      have hg₀_close : |g₀ x - ξ g₀| < δ :=
        (hx_approx g₀ (Finset.mem_insert_self g₀ (s n))).trans_le (min_le_right (r n) δ)
      have h1 : g₀ x < δ := (abs_lt.mp hg₀_small).2
      have h2 : ξ g₀ - δ < g₀ x := by linarith [(abs_lt.mp hg₀_close).1]
      have h3 : ξ g₀ - δ = δ := by simp [δ]; ring
      linarith
    rw [← TopologicalSpace.isSeparable_univ_iff, ← hK_top]
    exact hK_sep
  · intro _
    let Bstar2 : Set (WeakDual ℝ (StrongDual ℝ E)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1
    have : TopologicalSpace.MetrizableSpace Bstar2 :=
      WeakDual.metrizable_of_isCompact ℝ (StrongDual ℝ E) Bstar2 (WeakDual.isCompact_closedBall 0 1)
    let J := NormedSpace.inclusionInDoubleDualWeak ℝ E
    have hJ_maps : ∀ z : B, J z.1 ∈ Bstar2 := by
      intro z
      have hz_mem : (toWeakSpace ℝ E).symm z.1 ∈ Metric.closedBall (0 : E) 1 := z.2
      have hz : ‖(toWeakSpace ℝ E).symm z.1‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem
      simp only [Bstar2, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      change ‖NormedSpace.inclusionInDoubleDual ℝ E ((toWeakSpace ℝ E).symm z.1)‖ ≤ 1
      exact (NormedSpace.double_dual_bound ℝ E _).trans hz
    let j : B → Bstar2 := fun z => ⟨J z.1, hJ_maps z⟩
    have hcomp : IsEmbedding (Subtype.val ∘ j) :=
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).comp IsEmbedding.subtypeVal
    have hj_emb : IsEmbedding j :=
      IsEmbedding.subtypeVal.of_comp_iff.mp hcomp
    exact hj_emb.metrizableSpace

end AnalysisBase.FunctionalAnalysis
