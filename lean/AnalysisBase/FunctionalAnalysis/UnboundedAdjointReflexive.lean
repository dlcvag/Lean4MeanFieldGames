/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.Annihilators
import AnalysisBase.FunctionalAnalysis.UnboundedAdjoint

/-!
# Biduality of closed unbounded operators on reflexive Banach spaces

This module proves **Brezis, Theorem 3.24** (*Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, `brezisFunctionalAnalysisSobolev2010`, Chapter 3, Section 3.5, printed
p. 72; see also Remark 15, printed p. 44): for a densely defined closed linear operator
`A : E →ₗ.[ℝ] F` between reflexive real Banach spaces, the adjoint domain `D(A*)` is norm-dense in
`F*`, and the double Banach adjoint `A**` coincides with `A` under the canonical bidual embeddings
`NormedSpace.inclusionInDoubleDual ℝ E` and `NormedSpace.inclusionInDoubleDual ℝ F`:

* `AnalysisBase.FunctionalAnalysis.banachAdjoint_domain_dense_of_reflexive` (Brezis, Remark 15,
  p. 44 / Theorem 3.24, Part 1, p. 72): if `A` is densely defined and closed and `F` is reflexive,
  then `D(A*)` is norm-dense in `StrongDual ℝ F`.
* `AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_graph_eq` (Brezis, Theorem 3.24, Part 2
  graph identity, p. 72): if `E` and `F` are reflexive and `A` is densely defined and closed, then
  `G(A**)` equals the image of `G(A)` under `J_E × J_F`.
* `AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_eq` (**Brezis, Theorem 3.24**, p. 72):
  density of `D(A*)`, domain characterization `u ∈ D(A) ↔ J_E u ∈ D(A**)`, and operator identity
  `A** (J_E u) = J_F (A u)`.
-/

open Function Set

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Section 2.6, Remark 15 (printed p. 44) and Theorem 3.24, Part 1 (printed p. 72).**
Let `A : E →ₗ.[ℝ] F` be a densely defined closed linear operator between real normed spaces such
that the codomain `F` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)`).
Then `(banachAdjoint A).domain` is norm-dense in `StrongDual ℝ F`.

Note that Part 1 of Theorem 3.24 uses reflexivity of `F` alone (matching Remark 15, p. 44), and
does not require reflexivity of `E` or explicit `CompleteSpace` instances. -/
theorem banachAdjoint_domain_dense_of_reflexive {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) := by
  rw [dense_subspace_iff_forall_dual_eq_zero]
  intro ϕ hϕ
  obtain ⟨y, rfl⟩ := hF ϕ
  have hy_mem : ((0 : E), y) ∈ A.graph := by
    have hcl : A.graph.topologicalClosure = A.graph := hA_closed.submodule_topologicalClosure_eq
    rw [← hcl, ← orthogonalBilin_orthogonalBilin_eq_topologicalClosure A.graph]
    intro ψ hψ
    let g : StrongDual ℝ E := ψ.comp (ContinuousLinearMap.inl ℝ E F)
    let v : StrongDual ℝ F := ψ.comp (ContinuousLinearMap.inr ℝ E F)
    have hv_graph : (v, -g) ∈ (banachAdjoint A).graph := by
      rw [mem_banachAdjoint_graph_iff hA_dense]
      intro u
      have hu_mem : ((u : E), A u) ∈ A.graph := A.mem_graph u
      have h0 : ψ ((u : E), A u) = 0 := hψ ((u : E), A u) hu_mem
      have hdecomp : ψ ((u : E), A u) = g (u : E) + v (A u) :=
        (ψ.comp_inl_add_comp_inr ((u : E), A u)).symm
      simp only [neg_apply, neg_neg]
      linarith
    have hv_dom : v ∈ (banachAdjoint A).domain := LinearPMap.mem_domain_of_mem_graph hv_graph
    have hvy : v y = 0 := by
      simpa [NormedSpace.inclusionInDoubleDual] using hϕ v hv_dom
    have hdecomp0 : ψ ((0 : E), y) = g 0 + v y :=
      (ψ.comp_inl_add_comp_inr ((0 : E), y)).symm
    change ψ ((0 : E), y) = 0
    rw [hdecomp0, map_zero, zero_add, hvy]
  have hy0 : y = 0 := A.graph_fst_eq_zero_snd hy_mem rfl
  simp [hy0]

/-- **Brezis, Theorem 3.24, Part 2 graph form (printed p. 72).** If `E` and `F` are reflexive real
normed spaces and `A : E →ₗ.[ℝ] F` is densely defined and closed, then the graph of the double
Banach adjoint `banachAdjoint (banachAdjoint A)` is the image of `A.graph` under the product of the
canonical bidual embeddings `J_E × J_F`. -/
theorem banachAdjoint_bidual_graph_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    (banachAdjoint (banachAdjoint A)).graph =
      A.graph.map
        (((NormedSpace.inclusionInDoubleDual ℝ E).prodMap
          (NormedSpace.inclusionInDoubleDual ℝ F)).toLinearMap) := by
  have hAstar_dense : Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) :=
    banachAdjoint_domain_dense_of_reflexive hA_dense hA_closed hF
  let JE := NormedSpace.inclusionInDoubleDual ℝ E
  let JF := NormedSpace.inclusionInDoubleDual ℝ F
  ext ⟨u'', y''⟩
  rw [Submodule.mem_map]
  constructor
  · intro hmem
    obtain ⟨u, rfl⟩ := hE u''
    obtain ⟨y, rfl⟩ := hF y''
    refine ⟨(u, y), ?_, rfl⟩
    have hcl : A.graph.topologicalClosure = A.graph := hA_closed.submodule_topologicalClosure_eq
    rw [← hcl, ← orthogonalBilin_orthogonalBilin_eq_topologicalClosure A.graph]
    intro ψ hψ
    let g : StrongDual ℝ E := ψ.comp (ContinuousLinearMap.inl ℝ E F)
    let v : StrongDual ℝ F := ψ.comp (ContinuousLinearMap.inr ℝ E F)
    have hv_graph : (v, -g) ∈ (banachAdjoint A).graph := by
      rw [mem_banachAdjoint_graph_iff hA_dense]
      intro w
      have hw_mem : ((w : E), A w) ∈ A.graph := A.mem_graph w
      have h0 : ψ ((w : E), A w) = 0 := hψ ((w : E), A w) hw_mem
      have hdecomp : ψ ((w : E), A w) = g (w : E) + v (A w) :=
        (ψ.comp_inl_add_comp_inr ((w : E), A w)).symm
      simp only [neg_apply, neg_neg]
      linarith
    rw [LinearPMap.mem_graph_iff] at hv_graph
    rcases hv_graph with ⟨v₀, hv₀_fst, hv₀_snd⟩
    dsimp only at hv₀_fst hv₀_snd
    have hbidual := (mem_banachAdjoint_graph_iff hAstar_dense (JE u) (JF y)).mp hmem v₀
    have hJF : JF y (v₀ : StrongDual ℝ F) = v y := by
      rw [hv₀_fst]
      rfl
    have hJE : JE u (banachAdjoint A v₀) = -g u := by
      change (banachAdjoint A v₀) u = -g u
      rw [hv₀_snd]
      rfl
    have hdecomp_uy : ψ (u, y) = g u + v y := (ψ.comp_inl_add_comp_inr (u, y)).symm
    change ψ (u, y) = 0
    linarith
  · rintro ⟨⟨u, y⟩, huy, hEq⟩
    have hu'' : JE u = u'' := congr_arg Prod.fst hEq
    have hy'' : JF y = y'' := congr_arg Prod.snd hEq
    subst hu'' hy''
    rw [mem_banachAdjoint_graph_iff hAstar_dense]
    rw [LinearPMap.mem_graph_iff] at huy
    rcases huy with ⟨u₀, hu₀_fst, hu₀_snd⟩
    dsimp only at hu₀_fst hu₀_snd
    subst hu₀_fst hu₀_snd
    intro v
    have happ := (banachAdjoint_apply_eq_and_unique hA_dense v).1 u₀
    change -(v : StrongDual ℝ F) (A u₀) + banachAdjoint A v (u₀ : E) = 0
    linarith

/-- **Brezis, Theorem 3.24 (printed p. 72).** Let `E` and `F` be reflexive real Banach spaces and
let `A : E →ₗ.[ℝ] F` be a densely defined closed linear operator. Then:
1. `(banachAdjoint A).domain` is norm-dense in `StrongDual ℝ F` (so the bidual adjoint
   `banachAdjoint (banachAdjoint A)` is well-defined via extension by continuity),
2. for every `u : E`, `u ∈ A.domain` if and only if
   `NormedSpace.inclusionInDoubleDual ℝ E u ∈ (banachAdjoint (banachAdjoint A)).domain`, and
3. for every `u : A.domain` and `u'' : (banachAdjoint (banachAdjoint A)).domain` representing
   `NormedSpace.inclusionInDoubleDual ℝ E u`, we have
   `banachAdjoint (banachAdjoint A) u'' = NormedSpace.inclusionInDoubleDual ℝ F (A u)`.

Brezis states "viewed as an unbounded operator from `E` into `F`, we have `A** = A`"; because
`StrongDual ℝ (StrongDual ℝ E)` and `E` are distinct types in Lean, this equality of unbounded
operators is expressed explicitly through the canonical bidual isometries
`NormedSpace.inclusionInDoubleDual ℝ E` and `NormedSpace.inclusionInDoubleDual ℝ F`. -/
theorem banachAdjoint_bidual_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →ₗ.[ℝ] F} (hA_dense : Dense (A.domain : Set E)) (hA_closed : A.IsClosed)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F)) ∧
    (∀ u : E,
      u ∈ A.domain ↔
        NormedSpace.inclusionInDoubleDual ℝ E u ∈ (banachAdjoint (banachAdjoint A)).domain) ∧
    (∀ (u : A.domain) (u'' : (banachAdjoint (banachAdjoint A)).domain),
      (u'' : StrongDual ℝ (StrongDual ℝ E)) = NormedSpace.inclusionInDoubleDual ℝ E (u : E) →
        banachAdjoint (banachAdjoint A) u'' = NormedSpace.inclusionInDoubleDual ℝ F (A u)) := by
  have hdense := banachAdjoint_domain_dense_of_reflexive hA_dense hA_closed hF
  have hgraph := banachAdjoint_bidual_graph_eq hA_dense hA_closed hE hF
  let JE := NormedSpace.inclusionInDoubleDual ℝ E
  let JF := NormedSpace.inclusionInDoubleDual ℝ F
  have hJE_inj : Function.Injective JE :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).injective
  refine ⟨hdense, fun u => ?_, fun u u'' hu'' => ?_⟩
  · constructor
    · intro hu
      let u₀ : A.domain := ⟨u, hu⟩
      have hmemA : ((u₀ : E), A u₀) ∈ A.graph := A.mem_graph u₀
      have hmem2 : (JE u, JF (A u₀)) ∈ (banachAdjoint (banachAdjoint A)).graph := by
        rw [hgraph]
        exact Submodule.mem_map.mpr ⟨((u₀ : E), A u₀), hmemA, rfl⟩
      exact LinearPMap.mem_domain_of_mem_graph hmem2
    · intro hu''
      let w : (banachAdjoint (banachAdjoint A)).domain := ⟨JE u, hu''⟩
      have hmem2 : ((w : StrongDual ℝ (StrongDual ℝ E)),
          banachAdjoint (banachAdjoint A) w) ∈ (banachAdjoint (banachAdjoint A)).graph :=
        (banachAdjoint (banachAdjoint A)).mem_graph w
      rw [hgraph] at hmem2
      rcases Submodule.mem_map.mp hmem2 with ⟨⟨x, y⟩, hxy, hEq⟩
      have hJEx : JE x = JE u := congr_arg Prod.fst hEq
      have hxu : x = u := hJE_inj hJEx
      subst hxu
      exact LinearPMap.mem_domain_of_mem_graph hxy
  · have hmemA : ((u : E), A u) ∈ A.graph := A.mem_graph u
    have hmem_rhs : (JE (u : E), JF (A u)) ∈ (banachAdjoint (banachAdjoint A)).graph := by
      rw [hgraph]
      exact Submodule.mem_map.mpr ⟨((u : E), A u), hmemA, rfl⟩
    have hmem_lhs : (JE (u : E), banachAdjoint (banachAdjoint A) u'') ∈
        (banachAdjoint (banachAdjoint A)).graph := by
      rw [← hu'']
      exact (banachAdjoint (banachAdjoint A)).mem_graph u''
    have hsub := (banachAdjoint (banachAdjoint A)).graph.sub_mem hmem_lhs hmem_rhs
    rw [Prod.mk_sub_mk, sub_self] at hsub
    exact sub_eq_zero.mp
      ((banachAdjoint (banachAdjoint A)).graph_fst_eq_zero_snd hsub rfl)

end AnalysisBase.FunctionalAnalysis
