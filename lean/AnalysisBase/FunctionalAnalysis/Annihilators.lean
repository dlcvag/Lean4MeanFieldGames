/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Annihilators, biorthogonal closures, and closed sums of subspaces

This module formalizes the duality and orthogonality theory for subspaces of a real normed or
Banach space `E` and its continuous dual `StrongDual ℝ E` following Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations* (2011), Sections 1.3 and 2.5:

* `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot` (**Brezis, Corollary
  1.8**): a linear subspace `F` of `E` is dense if and only if its annihilator
  `F.orthogonalBilin (topDualPairing ℝ E).flip` in `StrongDual ℝ E` is trivial (`= ⊥`).
* `AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure` (**Brezis, Proposition 1.9
  and Remark 6**): for `M : Submodule ℝ E`, `(M^\perp)^\perp = M.topologicalClosure`; for
  `N : Submodule ℝ (StrongDual ℝ E)`, `(N^\perp)^\perp` contains `N.topologicalClosure` and
  coincides with the weak-* closure of `N` in `WeakDual ℝ E`.
* `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection` (**Brezis, Proposition 2.14 and
  Corollary 2.15**): for closed subspaces `G, L` of `E`, `(G^\perp ⊔ L^\perp)^\perp = G ⊓ L`,
  `(G ⊔ L)^\perp = G^\perp ⊓ L^\perp`, `G^\perp ⊔ L^\perp ≤ (G ⊓ L)^\perp`, and
  `(G^\perp ⊓ L^\perp)^\perp = (G ⊔ L).topologicalClosure`.
* `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed` (**Brezis, Theorem
  2.16**): for closed subspaces `G, L` of a Banach space `E`, `G ⊔ L` is closed in `E` if and only
  if `G^\perp ⊔ L^\perp` is closed in `StrongDual ℝ E`, if and only if
  `G ⊔ L = (G^\perp ⊓ L^\perp)^\perp`, if and only if `G^\perp ⊔ L^\perp = (G ⊓ L)^\perp`.
-/

open Filter Function Metric Set Topology
open scoped BigOperators NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- If a continuous linear functional `f` on a topological vector space is bounded above by `u` on
a submodule `S`, then `f` vanishes on `S` and `0 < u`. -/
private lemma apply_eq_zero_of_lt_on_submodule {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (S : Submodule ℝ X) (f : StrongDual ℝ X) {u : ℝ}
    (hf : ∀ x ∈ S, f x < u) : (0 < u) ∧ ∀ x ∈ S, f x = 0 := by
  have hu : 0 < u := by simpa using hf 0 S.zero_mem
  refine ⟨hu, fun x hx => ?_⟩
  by_contra hfx
  have hmem : (u / f x) • x ∈ S := S.smul_mem (u / f x) hx
  have hlt := hf _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfx] at hlt
  exact lt_irrefl u hlt

/-- If a continuous linear functional `φ` on a real normed space `W` satisfies `φ v ≤ b` on the
closed unit ball (with `0 ≤ b`), then `‖φ‖ ≤ b`. -/
private lemma opNorm_le_of_le_on_unit_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : StrongDual ℝ W) {b : ℝ} (hb : 0 ≤ b) (hφ : ∀ v : W, ‖v‖ ≤ 1 → φ v ≤ b) :
    ‖φ‖ ≤ b := by
  refine φ.opNorm_le_bound hb fun v => ?_
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm_unit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have h1 : φ (‖v‖⁻¹ • v) ≤ b := hφ (‖v‖⁻¹ • v) hnorm_unit
    have h2 : φ (-(‖v‖⁻¹ • v)) ≤ b := by
      refine hφ (-(‖v‖⁻¹ • v)) ?_
      simpa only [norm_neg] using hnorm_unit
    rw [map_neg] at h2
    have habs : |φ (‖v‖⁻¹ • v)| ≤ b := abs_le.mpr ⟨by linarith, h1⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at habs
    rw [Real.norm_eq_abs, mul_comm b ‖v‖]
    exact (inv_mul_le_iff₀ hv_pos).mp habs

/-- For any subspace `N` of `StrongDual ℝ E`, its pre-annihilator
`N.orthogonalBilin (topDualPairing ℝ E)` is closed in `E`. -/
theorem isClosed_orthogonalBilin_topDualPairing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : Submodule ℝ (StrongDual ℝ E)) :
    IsClosed (N.orthogonalBilin (topDualPairing ℝ E) : Set E) := by
  have h_eq : (N.orthogonalBilin (topDualPairing ℝ E) : Set E) = ⋂ f ∈ N, {x : E | f x = 0} := by
    ext x
    simp [Submodule.mem_orthogonalBilin]
  rw [h_eq]
  exact isClosed_biInter fun f _ => isClosed_singleton.preimage f.continuous

/-- For any subspace `M` of `E`, its annihilator
`M.orthogonalBilin (topDualPairing ℝ E).flip` is closed in `StrongDual ℝ E`. -/
theorem isClosed_orthogonalBilin_topDualPairing_flip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) :
    IsClosed
      (M.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E)) := by
  have h_eq :
      (M.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E)) =
        ⋂ x ∈ M, {f : StrongDual ℝ E | f x = 0} := by
    ext f
    simp [Submodule.mem_orthogonalBilin]
  rw [h_eq]
  exact isClosed_biInter fun x _ =>
    isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ ℝ x).continuous

/-- For any subspace `M` of `E`, its annihilator is weak-* closed when mapped to `WeakDual ℝ E`. -/
theorem isClosed_map_toWeakDual_orthogonalBilin_flip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) :
    IsClosed
      (((M.orthogonalBilin (topDualPairing ℝ E).flip).map
          StrongDual.toWeakDual.toLinearMap : Submodule ℝ (WeakDual ℝ E)) :
        Set (WeakDual ℝ E)) := by
  have h_eq :
      (((M.orthogonalBilin (topDualPairing ℝ E).flip).map
          StrongDual.toWeakDual.toLinearMap : Submodule ℝ (WeakDual ℝ E)) :
        Set (WeakDual ℝ E)) = ⋂ x ∈ M, {w : WeakDual ℝ E | w x = 0} := by
    ext w
    simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun hw => ⟨WeakDual.toStrongDual w, fun x hx => hw x hx, rfl⟩⟩
    rintro ⟨f, hf, rfl⟩ x hx
    exact hf x hx
  rw [h_eq]
  exact isClosed_biInter fun x _ => isClosed_singleton.preimage (WeakDual.eval_continuous x)

/-- **Brezis, Proposition 1.9 (primal part).** For any subspace `M` of `E`, the pre-annihilator of
its annihilator equals the norm closure `M.topologicalClosure`. -/
theorem orthogonalBilin_orthogonalBilin_eq_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) :
    (M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      M.topologicalClosure := by
  refine le_antisymm ?_ ?_
  · intro x hx
    by_contra hxM
    obtain ⟨f, u, hfM, hfx⟩ :=
      geometric_hahn_banach_closed_point M.topologicalClosure.convex
        (Submodule.isClosed_topologicalClosure M) hxM
    obtain ⟨hu, hf0⟩ := apply_eq_zero_of_lt_on_submodule M.topologicalClosure f hfM
    have hf_orth : f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip := by
      intro y hy
      exact hf0 y (M.le_topologicalClosure hy)
    have hfx0 : f x = 0 := hx f hf_orth
    linarith
  · exact M.topologicalClosure_minimal Submodule.le_orthogonalBilin_flip_orthogonalBilin
      (isClosed_orthogonalBilin_topDualPairing _)

/-- **Brezis, Corollary 1.8.** A linear subspace `F` of a real normed space `E` is dense if and
only if its annihilator in `StrongDual ℝ E` is trivial (`= ⊥`). -/
theorem dense_subspace_iff_annihilator_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Submodule ℝ E) :
    Dense (F : Set E) ↔ F.orthogonalBilin (topDualPairing ℝ E).flip = ⊥ := by
  have hdense : Dense (F : Set E) ↔ F.topologicalClosure = ⊤ := by
    rw [dense_iff_closure_eq, Set.ext_iff, SetLike.ext_iff]
    simp only [Set.mem_univ, Submodule.mem_top, iff_true]
    exact Iff.rfl
  rw [hdense, ← orthogonalBilin_orthogonalBilin_eq_topologicalClosure F]
  constructor
  · intro htop
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    ext x
    have hx : x ∈ (F.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin
        (topDualPairing ℝ E) := by
      rw [htop]
      trivial
    exact hx f hf
  · intro hbot
    rw [hbot, Submodule.orthogonalBilin_bot]

/-- Functional form of **Brezis, Corollary 1.8**: `F` is dense in `E` if and only if every
continuous linear functional vanishing on `F` vanishes identically. -/
theorem dense_subspace_iff_forall_dual_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Submodule ℝ E) :
    Dense (F : Set E) ↔ ∀ f : StrongDual ℝ E, (∀ x ∈ F, f x = 0) → f = 0 := by
  rw [dense_subspace_iff_annihilator_eq_bot, Submodule.eq_bot_iff]
  rfl

/-- **Brezis, Proposition 1.9 (dual inclusion).** For any subspace `N` of `StrongDual ℝ E`, its
norm closure is contained in the annihilator of its pre-annihilator. -/
theorem topologicalClosure_le_orthogonalBilin_orthogonalBilin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : Submodule ℝ (StrongDual ℝ E)) :
    N.topologicalClosure ≤
      (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip := by
  refine N.topologicalClosure_minimal ?_ (isClosed_orthogonalBilin_topDualPairing_flip _)
  intro f hf x hx
  exact hx f hf

/-- **Brezis, Proposition 1.9, Remark 6 (weak-* biorthogonal closure).** For any subspace `N` of
`StrongDual ℝ E`, the annihilator of its pre-annihilator equals the weak-* closure of `N`. -/
theorem orthogonalBilin_orthogonalBilin_eq_weakDual_topologicalClosure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : Submodule ℝ (StrongDual ℝ E)) :
    (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip =
      (N.map StrongDual.toWeakDual.toLinearMap).topologicalClosure.comap
        StrongDual.toWeakDual.toLinearMap := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)
  let W : Submodule ℝ (WeakDual ℝ E) := N.map StrongDual.toWeakDual.toLinearMap
  let M : Submodule ℝ E := N.orthogonalBilin (topDualPairing ℝ E)
  refine le_antisymm ?_ ?_
  · intro f₀ hf₀
    rw [Submodule.mem_comap]
    by_contra hf₀W
    obtain ⟨Φ, u, hΦW, hΦf₀⟩ :=
      geometric_hahn_banach_closed_point W.topologicalClosure.convex
        (Submodule.isClosed_topologicalClosure W) hf₀W
    obtain ⟨hu, hΦ0⟩ := apply_eq_zero_of_lt_on_submodule W.topologicalClosure Φ hΦW
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) Φ
    have hΦ_eval : ∀ w : WeakDual ℝ E, Φ w = w x := by
      intro w
      rw [← hx]
      rfl
    have hxM : x ∈ M := by
      intro g hg
      have hgW : StrongDual.toWeakDual g ∈ W.topologicalClosure :=
        W.le_topologicalClosure ⟨g, hg, rfl⟩
      have h0 := hΦ0 (StrongDual.toWeakDual g) hgW
      rwa [hΦ_eval] at h0
    have hf₀x : f₀ x = 0 := hf₀ x hxM
    have hΦf₀_zero : Φ (StrongDual.toWeakDual.toLinearMap f₀) = 0 := by
      change Φ (StrongDual.toWeakDual f₀) = 0
      rw [hΦ_eval]
      exact hf₀x
    linarith
  · intro f hf
    rw [Submodule.mem_comap] at hf
    have hsub : W ≤ (M.orthogonalBilin (topDualPairing ℝ E).flip).map
        StrongDual.toWeakDual.toLinearMap := by
      intro w hw
      rcases Submodule.mem_map.mp hw with ⟨g, hg, rfl⟩
      exact Submodule.mem_map.mpr ⟨g, fun x hx => hx g hg, rfl⟩
    have hcl : W.topologicalClosure ≤
        (M.orthogonalBilin (topDualPairing ℝ E).flip).map StrongDual.toWeakDual.toLinearMap :=
      W.topologicalClosure_minimal hsub (isClosed_map_toWeakDual_orthogonalBilin_flip M)
    rcases Submodule.mem_map.mp (hcl hf) with ⟨g, hg, hgf⟩
    have hge : g = f := StrongDual.toWeakDual.injective hgf
    rwa [← hge]

/-- **Brezis, Proposition 1.9 and Remark 6.** Combined biorthogonal closure theorem for subspaces
`M` of `E` and `N` of `StrongDual ℝ E`. -/
theorem annihilator_biorthogonal_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (N : Submodule ℝ (StrongDual ℝ E)) :
    (M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      M.topologicalClosure ∧
    N.topologicalClosure ≤
      (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip ∧
    (N.orthogonalBilin (topDualPairing ℝ E)).orthogonalBilin (topDualPairing ℝ E).flip =
      (N.map StrongDual.toWeakDual.toLinearMap).topologicalClosure.comap
        StrongDual.toWeakDual.toLinearMap :=
  ⟨orthogonalBilin_orthogonalBilin_eq_topologicalClosure M,
    topologicalClosure_le_orthogonalBilin_orthogonalBilin N,
    orthogonalBilin_orthogonalBilin_eq_weakDual_topologicalClosure N⟩

/-- **Brezis, Proposition 2.14 and Corollary 2.15.** Orthogonal expressions for sums and
intersections of closed subspaces `G` and `L` of a real normed space `E`. -/
theorem annihilator_sum_intersection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G L : Submodule ℝ E) (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    (G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      G ⊓ L ∧
    (G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip =
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip ∧
    G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip ≤
      (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip ∧
    (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      (G ⊔ L).topologicalClosure := by
  have hG_cl : G.topologicalClosure = G := hG.submodule_topologicalClosure_eq
  have hL_cl : L.topologicalClosure = L := hL.submodule_topologicalClosure_eq
  have h2 :
      (G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip =
        G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
          L.orthogonalBilin (topDualPairing ℝ E).flip :=
    Submodule.orthogonalBilin_sup G L
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [Submodule.orthogonalBilin_sup,
      orthogonalBilin_orthogonalBilin_eq_topologicalClosure G,
      orthogonalBilin_orthogonalBilin_eq_topologicalClosure L, hG_cl, hL_cl]
  · exact Submodule.orthogonalBilin_sup_orthogonalBilin_le_orthogonalBilin_inf G L
  · rw [← h2, orthogonalBilin_orthogonalBilin_eq_topologicalClosure (G ⊔ L)]

/-- **Brezis, Theorem 2.10.** If `G` and `L` are closed subspaces of a Banach space `E` whose sum
`G ⊔ L` is closed, then there exists a constant `C > 0` such that every `z ∈ G ⊔ L` decomposes as
`z = x + y` with `x ∈ G`, `y ∈ L`, `‖x‖ ≤ C * ‖z‖`, and `‖y‖ ≤ C * ‖z‖`. -/
theorem exists_add_decomposition_norm_le_of_isClosed_sup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    (hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)) :
    ∃ C > 0, ∀ z ∈ G ⊔ L, ∃ x ∈ G, ∃ y ∈ L,
      x + y = z ∧ ‖x‖ ≤ C * ‖z‖ ∧ ‖y‖ ≤ C * ‖z‖ := by
  have : CompleteSpace G := hG.completeSpace_coe
  have : CompleteSpace L := hL.completeSpace_coe
  have : CompleteSpace (G ⊔ L : Submodule ℝ E) := hGL.completeSpace_coe
  let T₀ : G × L →L[ℝ] E :=
    G.subtypeL.comp (ContinuousLinearMap.fst ℝ G L) +
      L.subtypeL.comp (ContinuousLinearMap.snd ℝ G L)
  let T : G × L →L[ℝ] (G ⊔ L : Submodule ℝ E) :=
    T₀.codRestrict (G ⊔ L) fun p => Submodule.add_mem_sup p.1.2 p.2.2
  have hsurj : Surjective T := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
    ext
    rfl
  obtain ⟨C, hC_pos, hC⟩ := T.exists_preimage_norm_le hsurj
  refine ⟨C, hC_pos, fun z hz => ?_⟩
  obtain ⟨p, hxy, hnorm⟩ := hC ⟨z, hz⟩
  have hxy_eq : p.1.1 + p.2.1 = z := congr_arg Subtype.val hxy
  have hx_le : ‖p.1.1‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
  have hy_le : ‖p.2.1‖ ≤ ‖p‖ := le_max_right ‖p.1‖ ‖p.2‖
  exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, hxy_eq, hx_le.trans hnorm, hy_le.trans hnorm⟩

/-- Implication `(a) ⇒ (d)` of **Brezis, Theorem 2.16**: if `G` and `L` are closed subspaces of a
Banach space `E` and `G ⊔ L` is closed, then `(G ⊓ L)^\perp = G^\perp ⊔ L^\perp`. -/
theorem annihilator_sup_eq_annihilator_inf_of_isClosed_sup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    (hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)) :
    G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
      L.orthogonalBilin (topDualPairing ℝ E).flip =
        (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip := by
  refine le_antisymm (Submodule.orthogonalBilin_sup_orthogonalBilin_le_orthogonalBilin_inf G L) ?_
  obtain ⟨C, hC_pos, hdecomp⟩ := exists_add_decomposition_norm_le_of_isClosed_sup G L hG hL hGL
  intro f hf
  classical
  have hwell : ∀ (x₁ x₂ : E), x₁ ∈ G → x₂ ∈ G → ∀ (y₁ y₂ : E), y₁ ∈ L → y₂ ∈ L →
      x₁ + y₁ = x₂ + y₂ → f x₁ = f x₂ := by
    intro x₁ x₂ hx₁ hx₂ y₁ y₂ hy₁ hy₂ hsum
    have hsub : x₁ - x₂ = y₂ - y₁ := by
      calc x₁ - x₂ = (x₁ + y₁) - x₂ - y₁ := by abel
        _ = (x₂ + y₂) - x₂ - y₁ := by rw [hsum]
        _ = y₂ - y₁ := by abel
    have hmem : x₁ - x₂ ∈ G ⊓ L := by
      refine ⟨G.sub_mem hx₁ hx₂, ?_⟩
      rw [hsub]
      exact L.sub_mem hy₂ hy₁
    have hf0 : f (x₁ - x₂) = 0 := hf (x₁ - x₂) hmem
    linarith [map_sub f x₁ x₂]
  let ϕ_lin : (G ⊔ L : Submodule ℝ E) →ₗ[ℝ] ℝ :=
    { toFun := fun z => f (Classical.choose (hdecomp z.1 z.2))
      map_add' := fun z₁ z₂ => by
        let x₁ := Classical.choose (hdecomp z₁.1 z₁.2)
        obtain ⟨hx₁G, y₁, hy₁L, hxy₁, -, -⟩ := Classical.choose_spec (hdecomp z₁.1 z₁.2)
        let x₂ := Classical.choose (hdecomp z₂.1 z₂.2)
        obtain ⟨hx₂G, y₂, hy₂L, hxy₂, -, -⟩ := Classical.choose_spec (hdecomp z₂.1 z₂.2)
        let x₃ := Classical.choose (hdecomp (z₁ + z₂).1 (z₁ + z₂).2)
        obtain ⟨hx₃G, y₃, hy₃L, hxy₃, -, -⟩ :=
          Classical.choose_spec (hdecomp (z₁ + z₂).1 (z₁ + z₂).2)
        have hsum : x₃ + y₃ = (x₁ + x₂) + (y₁ + y₂) := by
          calc x₃ + y₃ = z₁.1 + z₂.1 := hxy₃
            _ = (x₁ + y₁) + (x₂ + y₂) := by rw [hxy₁, hxy₂]
            _ = (x₁ + x₂) + (y₁ + y₂) := by abel
        have heq := hwell x₃ (x₁ + x₂) hx₃G (G.add_mem hx₁G hx₂G)
          y₃ (y₁ + y₂) hy₃L (L.add_mem hy₁L hy₂L) hsum
        change f x₃ = f x₁ + f x₂
        rw [heq, map_add]
      map_smul' := fun c z => by
        let x₁ := Classical.choose (hdecomp z.1 z.2)
        obtain ⟨hx₁G, y₁, hy₁L, hxy₁, -, -⟩ := Classical.choose_spec (hdecomp z.1 z.2)
        let x₂ := Classical.choose (hdecomp (c • z).1 (c • z).2)
        obtain ⟨hx₂G, y₂, hy₂L, hxy₂, -, -⟩ :=
          Classical.choose_spec (hdecomp (c • z).1 (c • z).2)
        have hsum : x₂ + y₂ = c • x₁ + c • y₁ := by
          calc x₂ + y₂ = c • z.1 := hxy₂
            _ = c • (x₁ + y₁) := by rw [hxy₁]
            _ = c • x₁ + c • y₁ := smul_add c x₁ y₁
        have heq := hwell x₂ (c • x₁) hx₂G (G.smul_mem c hx₁G)
          y₂ (c • y₁) hy₂L (L.smul_mem c hy₁L) hsum
        change f x₂ = c • f x₁
        rw [heq, map_smul] }
  have hϕ_val : ∀ (x y : E) (hx : x ∈ G) (hy : y ∈ L),
      ϕ_lin ⟨x + y, Submodule.add_mem_sup hx hy⟩ = f x := by
    intro x y hx hy
    let z : (G ⊔ L : Submodule ℝ E) := ⟨x + y, Submodule.add_mem_sup hx hy⟩
    let x₁ := Classical.choose (hdecomp z.1 z.2)
    obtain ⟨hx₁G, y₁, hy₁L, hxy₁, -, -⟩ := Classical.choose_spec (hdecomp z.1 z.2)
    exact hwell x₁ x hx₁G hx y₁ y hy₁L hy hxy₁
  let ϕ₀ : StrongDual ℝ (G ⊔ L : Submodule ℝ E) :=
    ϕ_lin.mkContinuous (‖f‖ * C) fun z => by
      let x₁ := Classical.choose (hdecomp z.1 z.2)
      obtain ⟨hx₁G, y₁, hy₁L, hxy₁, hx₁_norm, -⟩ := Classical.choose_spec (hdecomp z.1 z.2)
      change ‖f x₁‖ ≤ ‖f‖ * C * ‖z‖
      calc ‖f x₁‖ ≤ ‖f‖ * ‖x₁‖ := f.le_opNorm x₁
        _ ≤ ‖f‖ * (C * ‖z.1‖) := mul_le_mul_of_nonneg_left hx₁_norm (norm_nonneg f)
        _ = ‖f‖ * C * ‖z‖ := mul_assoc ‖f‖ C ‖z.1‖ |>.symm
  obtain ⟨ϕ, hϕ_ext, -⟩ := exists_extension_norm_eq (G ⊔ L) ϕ₀
  have h_sub_G : f - ϕ ∈ G.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro x hx
    have hϕx : ϕ x = f x := by
      have := hϕ_ext ⟨x, Submodule.mem_sup_left hx⟩
      have hval := hϕ_val x 0 hx L.zero_mem
      simp only [add_zero] at hval
      exact this.trans hval
    simp [hϕx]
  have h_ϕ_L : ϕ ∈ L.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro y hy
    have hϕy : ϕ y = f 0 := by
      have := hϕ_ext ⟨y, Submodule.mem_sup_right hy⟩
      have hval := hϕ_val 0 y G.zero_mem hy
      simp only [zero_add] at hval
      exact this.trans hval
    simpa using hϕy
  have h_decomp_f : f = (f - ϕ) + ϕ := (sub_add_cancel f ϕ).symm
  rw [h_decomp_f]
  exact Submodule.add_mem_sup h_sub_G h_ϕ_L

/-- Dual seminorm inequality when `G^\perp ⊔ L^\perp` is closed in `StrongDual ℝ E`: if every
element of `G^\perp ⊔ L^\perp` decomposes with constant `C`, then for every `f : StrongDual ℝ E`
and `z ∈ (G ⊔ L).topologicalClosure`,
`‖f z‖ ≤ (1 + C) * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) * ‖z‖`. -/
private lemma dual_apply_le_of_annihilator_decomp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G L : Submodule ℝ E) {C : ℝ} (hC : 0 < C)
    (hdecomp : ∀ g ∈ G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip,
      ∃ u ∈ G.orthogonalBilin (topDualPairing ℝ E).flip,
      ∃ v ∈ L.orthogonalBilin (topDualPairing ℝ E).flip,
        u + v = g ∧ ‖u‖ ≤ C * ‖g‖ ∧ ‖v‖ ≤ C * ‖g‖)
    (f : StrongDual ℝ E) {z : E} (hz : z ∈ (G ⊔ L).topologicalClosure) :
    ‖f z‖ ≤ (1 + C) * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) * ‖z‖ := by
  obtain ⟨hG_ext, hhG_ext, hhG_norm⟩ := exists_extension_norm_eq G (f.comp G.subtypeL)
  obtain ⟨hL_ext, hhL_ext, hhL_norm⟩ := exists_extension_norm_eq L (f.comp L.subtypeL)
  let gG : StrongDual ℝ E := f - hG_ext
  let gL : StrongDual ℝ E := f - hL_ext
  have hgG : gG ∈ G.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro x hx
    have := hhG_ext ⟨x, hx⟩
    simp [gG, this]
  have hgL : gL ∈ L.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro y hy
    have := hhL_ext ⟨y, hy⟩
    simp [gL, this]
  have hdiff_mem : gG - gL ∈ G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
      L.orthogonalBilin (topDualPairing ℝ E).flip :=
    Submodule.sub_mem_sup hgG hgL
  obtain ⟨u, huG, v, hvL, huv, hu_norm, -⟩ := hdecomp (gG - gL) hdiff_mem
  let g₀ : StrongDual ℝ E := gG - u
  have hg₀_G : g₀ ∈ G.orthogonalBilin (topDualPairing ℝ E).flip :=
    (G.orthogonalBilin (topDualPairing ℝ E).flip).sub_mem hgG huG
  have hg₀_L : g₀ ∈ L.orthogonalBilin (topDualPairing ℝ E).flip := by
    have hg₀_eq : g₀ = gL + v := by
      calc g₀ = gG - u := rfl
        _ = (gL + (gG - gL)) - u := by abel
        _ = (gL + (u + v)) - u := by rw [huv]
        _ = gL + v := by abel
    rw [hg₀_eq]
    exact (L.orthogonalBilin (topDualPairing ℝ E).flip).add_mem hgL hvL
  have hg₀_GL : g₀ ∈ (G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip := by
    rw [Submodule.orthogonalBilin_sup]
    exact ⟨hg₀_G, hg₀_L⟩
  have hg₀_z : g₀ z = 0 := by
    have hz' : z ∈ ((G ⊔ L).orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin
        (topDualPairing ℝ E) := by
      rwa [orthogonalBilin_orthogonalBilin_eq_topologicalClosure (G ⊔ L)]
    exact hz' g₀ hg₀_GL
  have hfz : f z = (hG_ext + u) z := by
    have hfg : f = g₀ + (hG_ext + u) := by
      simp [g₀, gG]
    calc f z = (g₀ + (hG_ext + u)) z := by rw [← hfg]
      _ = g₀ z + (hG_ext + u) z := rfl
      _ = (hG_ext + u) z := by rw [hg₀_z, zero_add]
  have hdiff_eq : gG - gL = hL_ext - hG_ext := by
    simp [gG, gL]
  have hdiff_norm : ‖gG - gL‖ ≤ ‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖ := by
    rw [hdiff_eq, ← hhG_norm, ← hhL_norm, add_comm]
    exact norm_sub_le hL_ext hG_ext
  have hnorm_sum :
      ‖hG_ext + u‖ ≤ (1 + C) * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) := by
    calc ‖hG_ext + u‖ ≤ ‖hG_ext‖ + ‖u‖ := norm_add_le hG_ext u
      _ ≤ ‖f.comp G.subtypeL‖ + C * ‖gG - gL‖ := by
        rw [hhG_norm]
        gcongr
      _ ≤ (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) +
            C * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hdiff_norm hC.le)
        exact le_add_of_nonneg_right (norm_nonneg _)
      _ = (1 + C) * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) := by ring
  rw [hfz]
  calc ‖(hG_ext + u) z‖ ≤ ‖hG_ext + u‖ * ‖z‖ := (hG_ext + u).le_opNorm z
    _ ≤ (1 + C) * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg z)

/-- Implication `(b) ⇒ (a)` of **Brezis, Theorem 2.16**: if `G` and `L` are closed subspaces of a
Banach space `E` and `G^\perp ⊔ L^\perp` is closed in `StrongDual ℝ E`, then `G ⊔ L` is closed in
`E`. -/
theorem isClosed_sup_of_isClosed_annihilator_sup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    (hGLp : IsClosed
      ((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)) :
          Set (StrongDual ℝ E))) :
    IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) := by
  have : CompleteSpace G := hG.completeSpace_coe
  have : CompleteSpace L := hL.completeSpace_coe
  let Gp := G.orthogonalBilin (topDualPairing ℝ E).flip
  let Lp := L.orthogonalBilin (topDualPairing ℝ E).flip
  obtain ⟨C, hC_pos, hdecomp⟩ :=
    exists_add_decomposition_norm_le_of_isClosed_sup Gp Lp
      (isClosed_orthogonalBilin_topDualPairing_flip G)
      (isClosed_orthogonalBilin_topDualPairing_flip L) hGLp
  let Y : Submodule ℝ E := (G ⊔ L).topologicalClosure
  let T₀ : G × L →L[ℝ] E :=
    G.subtypeL.comp (ContinuousLinearMap.fst ℝ G L) +
      L.subtypeL.comp (ContinuousLinearMap.snd ℝ G L)
  let T : G × L →L[ℝ] Y :=
    T₀.codRestrict Y fun p =>
      (G ⊔ L).le_topologicalClosure (Submodule.add_mem_sup p.1.2 p.2.2)
  let K : ℝ := 1 + C
  have hK_pos : 0 < K := by positivity
  let B : Set (G × L) := closedBall 0 1
  have hB_mem_closure : ∀ y : Y, ‖y‖ ≤ 1 → (1 / K) • y ∈ closure (T '' B) := by
    intro y hy
    by_contra hy_not
    have hconv : Convex ℝ (closure (T '' B)) :=
      ((convex_closedBall (0 : G × L) 1).is_linear_image T.isLinear).closure
    obtain ⟨Λ, u, hΛB, hΛy⟩ :=
      geometric_hahn_banach_closed_point hconv isClosed_closure hy_not
    have h0B : (0 : Y) ∈ closure (T '' B) :=
      subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero T⟩
    have hu_pos : 0 < u := by simpa using hΛB 0 h0B
    obtain ⟨f, hf_ext, -⟩ := exists_extension_norm_eq Y Λ
    have hf_pair : ∀ (x : G) (w : L), ‖x‖ ≤ 1 → ‖w‖ ≤ 1 →
        (f.comp G.subtypeL) x + (f.comp L.subtypeL) w ≤ u := by
      intro x w hx hw
      have hmem : (x, w) ∈ B := by
        rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        exact ⟨hx, hw⟩
      have hT : T (x, w) ∈ closure (T '' B) := subset_closure ⟨(x, w), hmem, rfl⟩
      have hlt := hΛB (T (x, w)) hT
      have heq : Λ (T (x, w)) = (f.comp G.subtypeL) x + (f.comp L.subtypeL) w := by
        rw [← hf_ext (T (x, w))]
        change f (x.1 + w.1) = f x.1 + f w.1
        exact map_add f x.1 w.1
      linarith
    have hG_bound : ∀ w : L, ‖w‖ ≤ 1 → ‖f.comp G.subtypeL‖ ≤ u - (f.comp L.subtypeL) w := by
      intro w hw
      have h0 : 0 ≤ u - (f.comp L.subtypeL) w := by
        have := hf_pair 0 w (by simp) hw
        simpa using this
      exact opNorm_le_of_le_on_unit_ball (f.comp G.subtypeL) h0 fun x hx => by
        linarith [hf_pair x w hx hw]
    have hL_bound : ‖f.comp L.subtypeL‖ ≤ u - ‖f.comp G.subtypeL‖ := by
      have h0 : 0 ≤ u - ‖f.comp G.subtypeL‖ := by
        have := hG_bound 0 (by simp)
        simpa using this
      exact opNorm_le_of_le_on_unit_ball (f.comp L.subtypeL) h0 fun w hw => by
        linarith [hG_bound w hw]
    have hsum_u : ‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖ ≤ u := by linarith
    have hfy_bound := dual_apply_le_of_annihilator_decomp G L hC_pos hdecomp f y.2
    have hΛy_eq : Λ ((1 / K) • y) = (1 / K) * f y.1 := by
      rw [map_smul, ← hf_ext y, smul_eq_mul]
    have hfy_le : (1 / K) * f y.1 ≤ u := by
      have h1 : f y.1 ≤ ‖f y.1‖ := le_abs_self (f y.1)
      have h2 : ‖f y.1‖ ≤ K * u * 1 := by
        calc ‖f y.1‖ ≤ K * (‖f.comp G.subtypeL‖ + ‖f.comp L.subtypeL‖) * ‖y.1‖ := hfy_bound
          _ ≤ K * u * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_u hK_pos.le) hy
              (norm_nonneg y.1) (mul_nonneg hK_pos.le hu_pos.le)
      have h3 : (1 / K) * f y.1 ≤ (1 / K) * (K * u) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      have h4 : (1 / K) * (K * u) = u := by field_simp [hK_pos.ne']
      rwa [h4] at h3
    linarith [hΛy, hΛy_eq, hfy_le]
  have happrox : ∀ y : Y, ∃ x : G × L, dist (T x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ K * ‖y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, by simp, by simp⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y₁ : Y := ‖y‖⁻¹ • y
      have hy₁_norm : ‖y₁‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
      have hmem := hB_mem_closure y₁ hy₁_norm
      have hε : 0 < 1 / (2 * K) := by positivity
      rcases Metric.mem_closure_iff.mp hmem (1 / (2 * K)) hε with ⟨_, ⟨p, hpB, rfl⟩, hdist⟩
      let x : G × L := (K * ‖y‖) • p
      refine ⟨x, ?_, ?_⟩
      · have hscalar : (K * ‖y‖) * (1 / K * ‖y‖⁻¹) = 1 := by
          field_simp [hK_pos.ne', hy_pos.ne']
        have hTx : T x - y = (K * ‖y‖) • (T p - (1 / K) • y₁) := by
          simp only [x, y₁, map_smul, smul_sub, smul_smul, hscalar, one_smul]
        rw [dist_eq_norm, hTx, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hdist' : ‖T p - (1 / K) • y₁‖ ≤ 1 / (2 * K) := by
          rw [← dist_eq_norm, dist_comm]
          exact hdist.le
        calc K * ‖y‖ * ‖T p - (1 / K) • y₁‖
            ≤ K * ‖y‖ * (1 / (2 * K)) :=
              mul_le_mul_of_nonneg_left hdist' (by positivity)
          _ = 1 / 2 * ‖y‖ := by
              field_simp [hK_pos.ne']
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hp_norm : ‖p‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hpB
        calc K * ‖y‖ * ‖p‖ ≤ K * ‖y‖ * 1 :=
              mul_le_mul_of_nonneg_left hp_norm (by positivity)
          _ = K * ‖y‖ := mul_one _
  choose g hg using happrox
  let h (y : Y) : Y := y - T (g y)
  have hle : ∀ y : Y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  have hsurj : ∀ y : Y, ∃ x : G × L, T x = y := by
    intro y
    have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n IH =>
        rw [iterate_succ']
        refine (hle _).trans ?_
        rw [pow_succ', mul_assoc]
        gcongr
    let u (n : ℕ) : G × L := g (h^[n] y)
    have ule : ∀ n : ℕ, ‖u n‖ ≤ (1 / 2) ^ n * (K * ‖y‖) := fun n => by
      refine (hg _).2.trans ?_
      calc K * ‖h^[n] y‖ ≤ K * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
        _ = (1 / 2) ^ n * (K * ‖y‖) := by ring
    have sNu : Summable fun n => ‖u n‖ := by
      refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
      exact Summable.mul_right _ (summable_geometric_of_lt_one (by positivity) (by norm_num))
    have su : Summable u := sNu.of_norm
    let x : G × L := tsum u
    have fsumeq : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
      intro n
      induction n with
      | zero => simp
      | succ n IH => rw [Finset.sum_range_succ, T.map_add, IH, iterate_succ_apply', sub_add]
    have hsum_tendsto : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) :=
      su.hasSum.tendsto_sum_nat
    have L₁ : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) :=
      (T.continuous.tendsto x).comp hsum_tendsto
    simp only [fsumeq] at L₁
    have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
      refine tendsto_const_nhds.sub ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
      rw [← zero_mul ‖y‖]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul
        tendsto_const_nhds
    have feq : T x = y - 0 := tendsto_nhds_unique L₁ L₂
    rw [sub_zero] at feq
    exact ⟨x, feq⟩
  have hY_eq : (G ⊔ L).topologicalClosure = G ⊔ L := by
    refine le_antisymm ?_ (G ⊔ L).le_topologicalClosure
    intro z hz
    obtain ⟨p, hp⟩ := hsurj ⟨z, hz⟩
    have hp' : p.1.1 + p.2.1 = z := congr_arg Subtype.val hp
    rw [← hp']
    exact Submodule.add_mem_sup p.1.2 p.2.2
  have h_coe : ((G ⊔ L : Submodule ℝ E) : Set E) = ((G ⊔ L).topologicalClosure : Set E) := by
    rw [hY_eq]
  rw [h_coe]
  exact Submodule.isClosed_topologicalClosure (G ⊔ L)

/-- **Brezis, Theorem 2.16.** Let `G` and `L` be closed subspaces of a Banach space `E`. Then the
following four properties are equivalent:
(a) `G ⊔ L` is closed in `E`,
(b) `G^\perp ⊔ L^\perp` is closed in `StrongDual ℝ E`,
(c) `G ⊔ L = (G^\perp ⊓ L^\perp)^\perp`,
(d) `G^\perp ⊔ L^\perp = (G ⊓ L)^\perp`. -/
theorem closed_sum_iff_annihilator_sum_closed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E)) :
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      IsClosed ((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)) :
          Set (StrongDual ℝ E))) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G ⊔ L = (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E)) ∧
    (IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip =
          (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip) := by
  have h_sum_int := annihilator_sum_intersection G L hG hL
  have h_ac : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) ↔
      G ⊔ L = (G.orthogonalBilin (topDualPairing ℝ E).flip ⊓
        L.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) := by
    rw [h_sum_int.2.2.2]
    refine ⟨fun h => h.submodule_topologicalClosure_eq.symm, fun h => ?_⟩
    have h_coe : ((G ⊔ L : Submodule ℝ E) : Set E) = ((G ⊔ L).topologicalClosure : Set E) :=
      congr_arg SetLike.coe h
    rw [h_coe]
    exact Submodule.isClosed_topologicalClosure (G ⊔ L)
  have h_ad_imp : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) →
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip =
          (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip :=
    annihilator_sup_eq_annihilator_inf_of_isClosed_sup G L hG hL
  have h_db_imp :
      G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip =
          (G ⊓ L).orthogonalBilin (topDualPairing ℝ E).flip →
      IsClosed ((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)) :
          Set (StrongDual ℝ E)) := by
    intro hd
    rw [hd]
    exact isClosed_orthogonalBilin_topDualPairing_flip (G ⊓ L)
  have h_ba_imp :
      IsClosed ((G.orthogonalBilin (topDualPairing ℝ E).flip ⊔
        L.orthogonalBilin (topDualPairing ℝ E).flip : Submodule ℝ (StrongDual ℝ E)) :
          Set (StrongDual ℝ E)) →
      IsClosed ((G ⊔ L : Submodule ℝ E) : Set E) :=
    isClosed_sup_of_isClosed_annihilator_sup G L hG hL
  exact ⟨⟨fun ha => h_db_imp (h_ad_imp ha), h_ba_imp⟩,
    h_ac,
    ⟨h_ad_imp, fun hd => h_ba_imp (h_db_imp hd)⟩⟩

end AnalysisBase.FunctionalAnalysis
