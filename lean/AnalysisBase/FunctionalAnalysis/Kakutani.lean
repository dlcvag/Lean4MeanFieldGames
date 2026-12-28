/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.Reflexive

/-!
# Kakutani's theorem and weak compactness in reflexive spaces

This module formalizes Section 3.5 of Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, printed pp. 67–71):

* `AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact` (Brezis, Corollary 3.22):
  every bounded, closed, convex subset of a reflexive real normed space is weakly compact.
* `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball` (Brezis,
  Theorem 3.17, Kakutani): a real Banach space is reflexive if and only if its closed unit ball is
  compact in the weak topology $\sigma(E, E^\star)$.
* `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive` (Brezis, Corollary 3.21): a real
  Banach space $E$ is reflexive if and only if its strong dual $E^\star$ is reflexive.
* `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists` (Brezis, Corollary 3.23): a
  proper, convex, lower semicontinuous, coercive extended-real functional on a closed convex subset
  of a reflexive real Banach space attains its minimum.
-/

open Filter Topology Set

namespace AnalysisBase.FunctionalAnalysis

/-- If `E` is reflexive, then the weak-to-weak-star canonical inclusion
`NormedSpace.inclusionInDoubleDualWeak ℝ E` is surjective. -/
private lemma inclusionInDoubleDualWeak_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) := by
  intro ψ
  obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual ψ)
  refine ⟨toWeakSpace ℝ E x, ?_⟩
  change StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E x) = ψ
  rw [hx]
  exact StrongDual.toWeakDual.apply_symm_apply ψ

/-- **Brezis, Corollary 3.22.** Let `E` be a reflexive real normed space and `K ⊆ E` a bounded,
closed, convex subset. Then `K` is compact in the weak topology `σ(E, E⋆)`. -/
theorem closed_convex_bounded_weakly_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) :
    IsCompact (toWeakSpace ℝ E '' K) := by
  have hcomp_closure : IsCompact (closure (toWeakSpace ℝ E '' K)) := by
    refine NormedSpace.isCompact_closure_of_isBounded ℝ E (toWeakSpace ℝ E '' K) ?_ ?_
    · simpa [Set.preimage_image_eq K (toWeakSpace ℝ E).injective] using hK_bdd
    · rw [(inclusionInDoubleDualWeak_surjective hE).range_eq]
      exact Set.subset_univ _
  have hclosure_eq : closure (toWeakSpace ℝ E '' K) = toWeakSpace ℝ E '' K := by
    rw [← hK_conv.toWeakSpace_closure ℝ, hK_closed.closure_eq]
  rwa [← hclosure_eq]

/-- **Brezis, Theorem 3.17 (Kakutani).** A real Banach space `E` is reflexive if and only if its
closed unit ball is compact in the weak topology `σ(E, E⋆)`. -/
theorem kakutani_reflexive_iff_weakly_compact_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1) := by
  constructor
  · intro hE
    exact closed_convex_bounded_weakly_compact hE Metric.isClosed_closedBall
      (convex_closedBall (0 : E) 1) Metric.isBounded_closedBall
  · intro hB Φ
    let B : Set E := Metric.closedBall (0 : E) 1
    let J := NormedSpace.inclusionInDoubleDualWeak ℝ E
    let K : Set (WeakDual ℝ (StrongDual ℝ E)) := J '' (toWeakSpace ℝ E '' B)
    have hK_compact : IsCompact K := hB.image J.continuous
    have hK_closed : IsClosed K := hK_compact.isClosed
    have hK_conv : Convex ℝ K :=
      ((convex_closedBall (0 : E) 1).linear_image (toWeakSpace ℝ E).toLinearMap).linear_image
        J.toLinearMap
    have hunit : ∀ ξ : StrongDual ℝ (StrongDual ℝ E), ‖ξ‖ ≤ 1 →
        StrongDual.toWeakDual ξ ∈ K := by
      intro ξ hξ
      let y₀ : WeakDual ℝ (StrongDual ℝ E) := StrongDual.toWeakDual ξ
      by_contra hy₀K
      have : LocallyConvexSpace ℝ (WeakDual ℝ (StrongDual ℝ E)) := WeakBilin.locallyConvexSpace
      obtain ⟨Λ, u, hΛK, hΛy₀⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hy₀K
      obtain ⟨g, hg⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ (StrongDual ℝ E)) Λ
      have hΛ_apply : ∀ z : WeakDual ℝ (StrongDual ℝ E), Λ z = z g := by
        intro z
        rw [← hg]
        rfl
      have h0_mem : (0 : WeakDual ℝ (StrongDual ℝ E)) ∈ K :=
        ⟨toWeakSpace ℝ E 0, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, by simp [J]⟩
      have hu_pos : 0 < u := by simpa using hΛK 0 h0_mem
      have hJB : ∀ x ∈ B, g x < u := by
        intro x hx
        have hxK : J (toWeakSpace ℝ E x) ∈ K := ⟨toWeakSpace ℝ E x, ⟨x, hx, rfl⟩, rfl⟩
        have hlt := hΛK _ hxK
        rw [hΛ_apply] at hlt
        exact hlt
      have hg_le : ‖g‖ ≤ u := by
        refine g.opNorm_le_bound hu_pos.le fun x => ?_
        by_cases hx0 : ‖x‖ = 0
        · rw [hx0, norm_eq_zero.mp hx0, map_zero, norm_zero, mul_zero]
        · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
          have hpos_mem : ‖x‖⁻¹ • x ∈ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx0]
          have hneg_mem : -(‖x‖⁻¹ • x) ∈ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx0]
          have h1 : g (‖x‖⁻¹ • x) < u := hJB _ hpos_mem
          have h2 : g (-(‖x‖⁻¹ • x)) < u := hJB _ hneg_mem
          rw [map_neg] at h2
          have habs : |g (‖x‖⁻¹ • x)| ≤ u := abs_le.mpr ⟨by linarith, h1.le⟩
          rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at habs
          rw [Real.norm_eq_abs, mul_comm u ‖x‖]
          exact (inv_mul_le_iff₀ hx_pos).mp habs
      have hξg : ξ g ≤ u := by
        calc
          ξ g ≤ |ξ g| := le_abs_self _
          _ = ‖ξ g‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ξ‖ * ‖g‖ := ξ.le_opNorm g
          _ ≤ 1 * u := mul_le_mul hξ hg_le (norm_nonneg g) zero_le_one
          _ = u := one_mul u
      have hy₀_eq : Λ y₀ = ξ g := hΛ_apply y₀
      linarith
    by_cases hΦ : Φ = 0
    · exact ⟨0, by simp [hΦ]⟩
    · have hΦ0 : ‖Φ‖ ≠ 0 := norm_ne_zero_iff.mpr hΦ
      let ξ : StrongDual ℝ (StrongDual ℝ E) := ‖Φ‖⁻¹ • Φ
      have hξ_norm : ‖ξ‖ ≤ 1 := by
        simp [ξ, norm_smul, inv_mul_cancel₀ hΦ0]
      obtain ⟨_, ⟨x, -, rfl⟩, hxξ⟩ := hunit ξ hξ_norm
      refine ⟨‖Φ‖ • x, ?_⟩
      ext f
      have hfx : f x = ξ f :=
        congr_arg (fun z : WeakDual ℝ (StrongDual ℝ E) => z f) hxξ
      change f (‖Φ‖ • x) = Φ f
      rw [map_smul, smul_eq_mul, hfx]
      simp [ξ, smul_eq_mul, mul_inv_cancel_left₀ hΦ0]

/-- Transport reflexivity across a continuous linear equivalence. -/
private lemma reflexive_of_continuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let res : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := (e : E →L[ℝ] F).precomp ℝ
  obtain ⟨y, hy⟩ := hF (Φ.comp res)
  refine ⟨e.symm y, ?_⟩
  ext f
  change f (e.symm y) = Φ f
  have hy_apply : f (e.symm y) = Φ (res (f.comp (e.symm : F →L[ℝ] E))) :=
    congr_arg (fun Ψ : StrongDual ℝ (StrongDual ℝ F) =>
      Ψ (f.comp (e.symm : F →L[ℝ] E))) hy
  have hres : res (f.comp (e.symm : F →L[ℝ] E)) = f := by
    ext x
    simp [res]
  rw [hres] at hy_apply
  exact hy_apply

/-- **Brezis, Corollary 3.21.** A real Banach space `E` is reflexive if and only if its strong dual
`StrongDual ℝ E` is reflexive. -/
theorem reflexive_iff_dual_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) := by
  constructor
  · intro hE Ψ
    let f : StrongDual ℝ E := Ψ.comp (NormedSpace.inclusionInDoubleDual ℝ E)
    refine ⟨f, ?_⟩
    ext Φ
    obtain ⟨x, rfl⟩ := hE Φ
    rfl
  · intro hDual
    have hBidual :
        Function.Surjective
          (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (StrongDual ℝ E))) := by
      intro Ψ
      let Φ : StrongDual ℝ (StrongDual ℝ E) :=
        Ψ.comp (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E))
      refine ⟨Φ, ?_⟩
      ext Ξ
      obtain ⟨f, rfl⟩ := hDual Ξ
      rfl
    let j := NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)
    let S : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) := LinearMap.range j.toLinearMap
    have hS_closed : IsClosed (S : Set (StrongDual ℝ (StrongDual ℝ E))) := by
      change IsClosed (Set.range j)
      exact j.isometry.isClosedEmbedding.isClosed_range
    have hS_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) :=
      reflexive_of_isClosed hBidual S hS_closed
    exact reflexive_of_continuousLinearEquiv j.equivRange.toContinuousLinearEquiv hS_refl

/-- **Brezis, Corollary 3.23.** Let `E` be a reflexive real Banach space and `A ⊆ E` a closed convex
subset. Let `φ : E → EReal` be an extended-real function which takes values in `(-∞, +∞]` on `A`,
is not identically `+∞` on `A`, has convex epigraph over `A`, is lower semicontinuous on `A`, and
is coercive on `A` in the sense that `φ(x) → +∞` as `‖x‖ → ∞` in `A`. Then `φ` attains its minimum
on `A`. -/
theorem convex_coercive_minimizer_exists {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : Set E} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    {φ : E → EReal}
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ A ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuousOn φ A)
    (hφ_bot : ∀ x ∈ A, φ x ≠ ⊥)
    (hφ_proper : ∃ a ∈ A, φ a ≠ ⊤)
    (hφ_coerc : Tendsto φ (Filter.principal A ⊓ Bornology.cobounded E) (𝓝 ⊤)) :
    ∃ x₀ ∈ A, IsMinOn φ A x₀ := by
  obtain ⟨a, haA, ha_top⟩ := hφ_proper
  lift φ a to ℝ using ⟨ha_top, hφ_bot a haA⟩ with r₀ hr₀
  have hsub_closed : ∀ c : ℝ, IsClosed {x ∈ A | φ x ≤ (c : EReal)} := by
    intro c
    obtain ⟨t, ht_closed, ht_eq⟩ :=
      lowerSemicontinuousOn_iff_preimage_Iic.mp hφ_lsc (c : EReal)
    have h_eq : {x ∈ A | φ x ≤ (c : EReal)} = A ∩ φ ⁻¹' Set.Iic (c : EReal) := rfl
    rw [h_eq, ht_eq]
    exact hA_closed.inter ht_closed
  have hsub_conv : ∀ c : ℝ, Convex ℝ {x ∈ A | φ x ≤ (c : EReal)} := by
    intro c x hx y hy u v hu hv huv
    refine ⟨hA_conv hx.1 hy.1 hu hv huv, ?_⟩
    have hmem := hφ_conv (x := (x, c)) hx (y := (y, c)) hy hu hv huv
    have hc : u * c + v * c = c := by linear_combination c * huv
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hc] using hmem.2
  let K : Set E := {x ∈ A | φ x ≤ (r₀ : EReal)}
  have haK : a ∈ K := ⟨haA, hr₀.symm.le⟩
  have hK_closed : IsClosed K := hsub_closed r₀
  have hK_conv : Convex ℝ K := hsub_conv r₀
  have hK_bdd : Bornology.IsBounded K := by
    have h_ev : ∀ᶠ x in Filter.principal A ⊓ Bornology.cobounded E, (r₀ : EReal) < φ x :=
      hφ_coerc (Ioi_mem_nhds (EReal.coe_lt_top r₀))
    rw [Filter.Eventually, inf_comm, Filter.mem_inf_principal] at h_ev
    change Kᶜ ∈ Bornology.cobounded E
    refine Filter.mem_of_superset h_ev fun x hx hxK => ?_
    exact (hx hxK.1).not_ge hxK.2
  let K_W : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' K
  have hKW_compact : IsCompact K_W :=
    closed_convex_bounded_weakly_compact hE hK_closed hK_conv hK_bdd
  have hKW_nonempty : K_W.Nonempty := ⟨toWeakSpace ℝ E a, a, haK, rfl⟩
  let φ_W : WeakSpace ℝ E → EReal := fun w => φ ((toWeakSpace ℝ E).symm w)
  have hφW_lsc : LowerSemicontinuousOn φ_W K_W := by
    rw [lowerSemicontinuousOn_iff_preimage_Iic]
    intro b
    let S : Set E := K ∩ φ ⁻¹' Set.Iic b
    have hS_closed_conv : IsClosed S ∧ Convex ℝ S := by
      cases b with
      | bot =>
        have hS_empty : S = ∅ := by
          ext x
          simp only [S, K, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_preimage, Set.mem_Iic,
            le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx
          exact hφ_bot x hx.1
        rw [hS_empty]
        exact ⟨isClosed_empty, convex_empty⟩
      | top =>
        have hS_eq : S = K := by
          ext x
          simp [S]
        rw [hS_eq]
        exact ⟨hK_closed, hK_conv⟩
      | coe c =>
        have hS_eq : S = {x ∈ A | φ x ≤ ((min r₀ c : ℝ) : EReal)} := by
          ext x
          simp only [S, K, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_preimage, Set.mem_Iic]
          constructor
          · rintro ⟨⟨hxA, hr⟩, hc⟩
            refine ⟨hxA, ?_⟩
            rcases min_cases r₀ c with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]
          · rintro ⟨hxA, hmin⟩
            refine ⟨⟨hxA, hmin.trans (EReal.coe_le_coe_iff.mpr (min_le_left r₀ c))⟩,
              hmin.trans (EReal.coe_le_coe_iff.mpr (min_le_right r₀ c))⟩
        rw [hS_eq]
        exact ⟨hsub_closed (min r₀ c), hsub_conv (min r₀ c)⟩
    refine ⟨toWeakSpace ℝ E '' S, ?_, ?_⟩
    · have hcl : toWeakSpace ℝ E '' S = closure (toWeakSpace ℝ E '' S) := by
        rw [← hS_closed_conv.2.toWeakSpace_closure ℝ, hS_closed_conv.1.closure_eq]
      rw [hcl]
      exact isClosed_closure
    · ext w
      constructor
      · rintro ⟨⟨x, hxK, rfl⟩, hφw⟩
        refine ⟨⟨x, hxK, rfl⟩, x, ⟨hxK, ?_⟩, rfl⟩
        change φ x ≤ b at hφw
        exact hφw
      · rintro ⟨_, x, ⟨hxK, hφx⟩, rfl⟩
        refine ⟨⟨x, hxK, rfl⟩, ?_⟩
        change φ x ≤ b
        exact hφx
  obtain ⟨w₀, ⟨x₀, hx₀K, rfl⟩, hw₀_min⟩ := hφW_lsc.exists_isMinOn hKW_nonempty hKW_compact
  refine ⟨x₀, hx₀K.1, fun x hxA => ?_⟩
  by_cases hxK : φ x ≤ (r₀ : EReal)
  · have hmem : toWeakSpace ℝ E x ∈ K_W := ⟨x, ⟨hxA, hxK⟩, rfl⟩
    have hle := hw₀_min hmem
    change φ x₀ ≤ φ x at hle
    exact hle
  · have hx_gt : (r₀ : EReal) < φ x := not_le.mp hxK
    exact hx₀K.2.trans hx_gt.le

end AnalysisBase.FunctionalAnalysis
