/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Finite-Dimensional and Finite-Codimensional Subspaces

This file formalizes results from Chapter 11, Section 11.1 of Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`,
printed pp. 349–352) on finite-dimensional and finite-codimensional subspaces of normed and
Banach spaces:

* `AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff` (Proposition 11.3,
  `Finite-Dimensional-Dual-Iff`): a real normed space is finite-dimensional if and only if its
  topological dual `StrongDual ℝ E` is finite-dimensional, and
  `finrank ℝ (StrongDual ℝ E) = finrank ℝ E`.
* `AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented` (Proposition 11.4,
  `Finite-Dimensional-Subspace-Complemented`): in a real Banach space `E`, a finite-dimensional
  subspace `X` is closed and topologically complemented, its sum `M ⊔ X` with any closed subspace
  `M` is closed, and `M ⊔ X` is topologically complemented if and only if `M` is.
* `AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented` (Proposition 11.6,
  `Finite-Codimensional-Closed-Complemented`): in a real Banach space `E`, every closed subspace
  `M` of finite codimension admits a finite-dimensional topological complement `X` contained in
  any prescribed dense subspace `D`.
* `AnalysisBase.FunctionalAnalysis.finite_defect_complement_criterion` (Proposition 11.7,
  `Finite-Defect-Complement-Criterion`): in a real Banach space `E`, if `G` and `L` are closed
  subspaces and `X₁, X₂` are finite-dimensional subspaces such that `G ⊔ L ⊔ X₁ = ⊤` and
  `G ⊓ L ≤ X₂`, then both `G` and `L` are topologically complemented.
-/

namespace AnalysisBase.FunctionalAnalysis

open Set Function Submodule

/-- **Brezis, Proposition 11.3.** Let `E` be a real normed vector space with topological dual
`StrongDual ℝ E`. Then `E` is finite-dimensional if and only if `StrongDual ℝ E` is
finite-dimensional, and `finrank ℝ (StrongDual ℝ E) = finrank ℝ E`. -/
theorem finiteDimensional_dual_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (FiniteDimensional ℝ E ↔ FiniteDimensional ℝ (StrongDual ℝ E)) ∧
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
  have hiff : FiniteDimensional ℝ E ↔ FiniteDimensional ℝ (StrongDual ℝ E) := by
    constructor
    · intro _
      infer_instance
    · intro _
      have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
      exact FiniteDimensional.of_injective
        (NormedSpace.inclusionInDoubleDualLi ℝ :
          E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)).toLinearMap
        (NormedSpace.inclusionInDoubleDualLi ℝ).injective
  refine ⟨hiff, ?_⟩
  by_cases hE : FiniteDimensional ℝ E
  · exact (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).symm.finrank_eq.trans Subspace.dual_finrank_eq
  · have hE' : ¬ FiniteDimensional ℝ (StrongDual ℝ E) := mt hiff.mpr hE
    rw [Module.finrank_of_not_finite hE', Module.finrank_of_not_finite hE]

/-- Any submodule `A` contained in a finite-dimensional submodule `B` is finite-dimensional. -/
private lemma finiteDimensional_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Submodule ℝ E} (h : A ≤ B) [FiniteDimensional ℝ B] :
    FiniteDimensional ℝ A :=
  FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- If `A ≤ B` are submodules of a real vector space `E`, there exists a submodule `C ≤ B`
disjoint from `A` such that `A ⊔ C = B`. -/
private lemma exists_isCompl_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Submodule ℝ E} (h : A ≤ B) :
    ∃ C : Submodule ℝ E, C ≤ B ∧ Disjoint A C ∧ A ⊔ C = B := by
  obtain ⟨W, hAW⟩ := A.exists_isCompl
  refine ⟨B ⊓ W, inf_le_left, hAW.disjoint.mono_right inf_le_right, ?_⟩
  rw [inf_comm B W, ← sup_inf_assoc_of_le W h, hAW.codisjoint.eq_top, top_inf_eq]

/-- **Brezis, Proposition 11.4.** Let `E` be a real Banach space, `M ≤ E` a closed subspace, and
`X ≤ E` a finite-dimensional subspace. Then `X` is closed and topologically complemented,
`M ⊔ X` is closed, and `M ⊔ X` is topologically complemented if and only if `M` is. -/
theorem finiteDimensional_subspace_complemented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M X : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) [FiniteDimensional ℝ X] :
    IsClosed (X : Set E) ∧
    X.ClosedComplemented ∧
    IsClosed ((M ⊔ X : Submodule ℝ E) : Set E) ∧
    ((M ⊔ X).ClosedComplemented ↔ M.ClosedComplemented) := by
  have hX_closed : IsClosed (X : Set E) := X.closed_of_finiteDimensional
  have hX_compl : X.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional X
  have hMX_closed : IsClosed ((M ⊔ X : Submodule ℝ E) : Set E) :=
    Submodule.isClosed_sup_finiteDimensional M X hM
  refine ⟨hX_closed, hX_compl, hMX_closed, ?_⟩
  constructor
  · intro hMX_compl
    obtain ⟨W, hW_closed, hMW⟩ := hMX_compl.exists_isClosed_isCompl
    obtain ⟨X', hX'_le, hX'_disj, hX'_sup⟩ := exists_isCompl_le (inf_le_right : M ⊓ X ≤ X)
    have : FiniteDimensional ℝ X' := finiteDimensional_of_le hX'_le
    have hWX'_closed : IsClosed ((W ⊔ X' : Submodule ℝ E) : Set E) :=
      Submodule.isClosed_sup_finiteDimensional W X' hW_closed
    have hMX'_eq : M ⊔ X' = M ⊔ X := by
      calc M ⊔ X' = (M ⊔ (M ⊓ X)) ⊔ X' := by rw [sup_inf_self]
        _ = M ⊔ ((M ⊓ X) ⊔ X') := sup_assoc _ _ _
        _ = M ⊔ X := by rw [hX'_sup]
    have h_codisj : Codisjoint M (W ⊔ X') := by
      rw [codisjoint_iff, sup_comm W X', ← sup_assoc, hMX'_eq]
      exact hMW.codisjoint.eq_top
    have h_disj : Disjoint M (W ⊔ X') := by
      rw [disjoint_iff_inf_le]
      rintro z ⟨hzM, hzWX'⟩
      rcases mem_sup.mp hzWX' with ⟨w, hwW, x', hx'X', rfl⟩
      have hw_zero : w = 0 := by
        have hw_mem : w ∈ (M ⊔ X) ⊓ W := by
          refine ⟨?_, hwW⟩
          have : w = (w + x') - x' := by abel
          rw [this]
          exact sub_mem (mem_sup_left hzM) (mem_sup_right (hX'_le hx'X'))
        rwa [hMW.disjoint.eq_bot, mem_bot] at hw_mem
      rw [hw_zero, zero_add] at hzM ⊢
      have hx'_mem : x' ∈ (M ⊓ X) ⊓ X' := ⟨⟨hzM, hX'_le hx'X'⟩, hx'X'⟩
      rwa [hX'_disj.eq_bot, mem_bot] at hx'_mem
    exact Submodule.ClosedComplemented.of_isCompl_isClosed ⟨h_disj, h_codisj⟩ hM hWX'_closed
  · intro hM_compl
    obtain ⟨N, hN_closed, hMN⟩ := hM_compl.exists_isClosed_isCompl
    let Y : Submodule ℝ E := (M ⊔ X) ⊓ N
    let P : E →ₗ[ℝ] E := N.projection M hMN.symm
    have hY_le : Y ≤ X.map P := by
      intro z ⟨hzMX, hzN⟩
      rcases mem_sup.mp hzMX with ⟨m, hmM, x, hxX, rfl⟩
      have hPz : P (m + x) = m + x :=
        Submodule.projection_apply_left hMN.symm ⟨m + x, hzN⟩
      have hPm : P m = 0 :=
        Submodule.projection_apply_right hMN.symm ⟨m, hmM⟩
      rw [map_add, hPm, zero_add] at hPz
      exact ⟨x, hxX, hPz⟩
    have : FiniteDimensional ℝ Y := finiteDimensional_of_le hY_le
    obtain ⟨W, hW_closed, hYW⟩ :=
      (Submodule.ClosedComplemented.of_finiteDimensional Y).exists_isClosed_isCompl
    have hNW_closed : IsClosed ((N ⊓ W : Submodule ℝ E) : Set E) :=
      hN_closed.inter hW_closed
    have h_disj : Disjoint (M ⊔ X) (N ⊓ W) := by
      rw [disjoint_iff_inf_le, ← inf_assoc]
      exact hYW.disjoint.le_bot
    have h_codisj : Codisjoint (M ⊔ X) (N ⊓ W) := by
      rw [codisjoint_iff]
      have hMY : M ⊔ Y = M ⊔ X := by
        dsimp [Y]
        rw [inf_comm (M ⊔ X) N, ← sup_inf_assoc_of_le N (le_sup_left : M ≤ M ⊔ X),
          hMN.codisjoint.eq_top, top_inf_eq]
      have hYNW : Y ⊔ (N ⊓ W) = N := by
        rw [inf_comm N W, ← sup_inf_assoc_of_le W (inf_le_right : Y ≤ N),
          hYW.codisjoint.eq_top, top_inf_eq]
      rw [← hMY, sup_assoc, hYNW]
      exact hMN.codisjoint.eq_top
    exact Submodule.ClosedComplemented.of_isCompl_isClosed ⟨h_disj, h_codisj⟩
      hMX_closed hNW_closed

/-- Helper for Proposition 11.6 by strong induction on `finrank ℝ (E ⧸ M)`. -/
private lemma exists_isCompl_le_dense_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : Submodule ℝ E) (hD : Dense (D : Set E)) :
    ∀ n : ℕ, ∀ (M : Submodule ℝ E), IsClosed (M : Set E) →
      ∀ [FiniteDimensional ℝ (E ⧸ M)], Module.finrank ℝ (E ⧸ M) = n →
        ∃ X : Submodule ℝ E, X ≤ D ∧ FiniteDimensional ℝ X ∧ IsCompl M X := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hM _ hn
    by_cases hM_top : M = ⊤
    · refine ⟨⊥, bot_le, inferInstance, ?_⟩
      rw [hM_top]
      exact isCompl_top_bot
    · have hx_ex : ∃ x ∈ D, x ∉ M := by
        by_contra! h_sub
        have h_univ : (Set.univ : Set E) ⊆ (M : Set E) := by
          rw [← hD.closure_eq, ← hM.closure_eq]
          exact closure_mono h_sub
        apply hM_top
        rw [eq_top_iff]
        intro x _
        exact h_univ (mem_univ x)
      obtain ⟨x₁, hx₁D, hx₁M⟩ := hx_ex
      let L : Submodule ℝ E := ℝ ∙ x₁
      have hL_le : L ≤ D := (Submodule.span_singleton_le_iff_mem x₁ D).mpr hx₁D
      have hML_disj : Disjoint M L :=
        Submodule.disjoint_span_singleton_of_notMem hx₁M
      let M₁ : Submodule ℝ E := M ⊔ L
      have hM₁_closed : IsClosed (M₁ : Set E) :=
        Submodule.isClosed_sup_finiteDimensional M L hM
      have : FiniteDimensional ℝ (E ⧸ M₁) :=
        Submodule.CoFG.of_le (le_sup_left : M ≤ M₁) ‹_›
      let Q : Submodule ℝ (E ⧸ M) := M₁.map M.mkQ
      have hQ_ne_bot : Q ≠ ⊥ := by
        intro hbot
        have hmem : M.mkQ x₁ ∈ Q :=
          Submodule.mem_map_of_mem (mem_sup_right (Submodule.mem_span_singleton_self x₁))
        rw [hbot, mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
        exact hx₁M hmem
      have hQ_pos : 0 < Module.finrank ℝ Q :=
        Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hQ_ne_bot)
      have h_quot_eq :
          Module.finrank ℝ (E ⧸ M₁) = Module.finrank ℝ ((E ⧸ M) ⧸ Q) :=
        (Submodule.quotientQuotientEquivQuotient M M₁ le_sup_left).symm.finrank_eq
      have h_sum := Submodule.finrank_quotient_add_finrank Q
      have h_lt : Module.finrank ℝ (E ⧸ M₁) < n := by lia
      obtain ⟨X', hX'D, _, hM₁X'⟩ :=
        ih (Module.finrank ℝ (E ⧸ M₁)) h_lt M₁ hM₁_closed rfl
      refine ⟨L ⊔ X', sup_le hL_le hX'D, inferInstance, ?_⟩
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        rintro z ⟨hzM, hzLX'⟩
        rcases mem_sup.mp hzLX' with ⟨l, hlL, x', hx'X', rfl⟩
        have hx'_zero : x' = 0 := by
          have hx'_mem : x' ∈ M₁ ⊓ X' := by
            refine ⟨?_, hx'X'⟩
            have : x' = (l + x') - l := by abel
            rw [this]
            exact sub_mem (mem_sup_left hzM) (mem_sup_right hlL)
          rwa [hM₁X'.disjoint.eq_bot, mem_bot] at hx'_mem
        rw [hx'_zero, add_zero] at hzM ⊢
        have hl_mem : l ∈ M ⊓ L := ⟨hzM, hlL⟩
        rwa [hML_disj.eq_bot, mem_bot] at hl_mem
      · rw [codisjoint_iff, ← sup_assoc]
        exact hM₁X'.codisjoint.eq_top

/-- **Brezis, Proposition 11.6.** Let `E` be a real Banach space, `M ≤ E` a closed subspace of
finite codimension, and `D ≤ E` a dense subspace. Then there exists a finite-dimensional
subspace `X ≤ D` which is a topological complement of `M` in `E` with
`finrank ℝ X = finrank ℝ (E ⧸ M)`. -/
theorem finite_codimensional_closed_complemented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M D : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) [FiniteDimensional ℝ (E ⧸ M)]
    (hD : Dense (D : Set E)) :
    ∃ X : Submodule ℝ E,
      X ≤ D ∧ FiniteDimensional ℝ X ∧ Submodule.IsTopCompl M X ∧
      Module.finrank ℝ X = Module.finrank ℝ (E ⧸ M) := by
  obtain ⟨X, hXD, hX_fin, hMX⟩ :=
    exists_isCompl_le_dense_aux D hD (Module.finrank ℝ (E ⧸ M)) M hM rfl
  exact ⟨X, hXD, hX_fin, hMX.isTopCompl_of_isClosed_of_finiteDimensional hM,
    (M.quotientEquivOfIsCompl X hMX).symm.finrank_eq⟩

/-- Step 1 of Brezis Proposition 11.7: when `Disjoint G L` and `G ⊔ L ⊔ X₁ = ⊤` with `X₁`
finite-dimensional and `G, L` closed, `G` is topologically complemented. -/
private lemma closedComplemented_of_sup_finiteDimensional_of_disjoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G L X₁ : Submodule ℝ E) (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    [FiniteDimensional ℝ X₁] (h_sup : G ⊔ L ⊔ X₁ = ⊤) (h_disj : Disjoint G L) :
    G.ClosedComplemented := by
  obtain ⟨X', hX'_le, hX'_disj, hX'_sup⟩ :=
    exists_isCompl_le (inf_le_right : (G ⊔ L) ⊓ X₁ ≤ X₁)
  have : FiniteDimensional ℝ X' := finiteDimensional_of_le hX'_le
  have hLX'_closed : IsClosed ((L ⊔ X' : Submodule ℝ E) : Set E) :=
    Submodule.isClosed_sup_finiteDimensional L X' hL
  have hGLX'_eq : G ⊔ (L ⊔ X') = ⊤ := by
    rw [← sup_assoc]
    calc (G ⊔ L) ⊔ X' = ((G ⊔ L) ⊔ ((G ⊔ L) ⊓ X₁)) ⊔ X' := by rw [sup_inf_self]
      _ = (G ⊔ L) ⊔ (((G ⊔ L) ⊓ X₁) ⊔ X') := sup_assoc _ _ _
      _ = (G ⊔ L) ⊔ X₁ := by rw [hX'_sup]
      _ = ⊤ := h_sup
  have hG_disj : Disjoint G (L ⊔ X') := by
    rw [disjoint_iff_inf_le]
    rintro g ⟨hgG, hgLX'⟩
    rcases mem_sup.mp hgLX' with ⟨l, hlL, x', hx'X', rfl⟩
    have hx'_zero : x' = 0 := by
      have hx'_mem : x' ∈ ((G ⊔ L) ⊓ X₁) ⊓ X' := by
        refine ⟨⟨?_, hX'_le hx'X'⟩, hx'X'⟩
        have : x' = (l + x') - l := by abel
        rw [this]
        exact sub_mem (mem_sup_left hgG) (mem_sup_right hlL)
      rwa [hX'_disj.eq_bot, mem_bot] at hx'_mem
    rw [hx'_zero, add_zero] at hgG ⊢
    have hl_mem : l ∈ G ⊓ L := ⟨hgG, hlL⟩
    rwa [h_disj.eq_bot, mem_bot] at hl_mem
  exact Submodule.ClosedComplemented.of_isCompl_isClosed
    ⟨hG_disj, codisjoint_iff.mpr hGLX'_eq⟩ hG hLX'_closed

/-- General asymmetric form of Brezis Proposition 11.7: if `G, L` are closed subspaces and
`X₁, X₂` are finite-dimensional subspaces with `G ⊔ L ⊔ X₁ = ⊤` and `G ⊓ L ≤ X₂`, then `G`
is topologically complemented. -/
private lemma closedComplemented_of_finite_defect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L X₁ X₂ : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    (h_sup : G ⊔ L ⊔ X₁ = ⊤) (h_inf : G ⊓ L ≤ X₂) :
    G.ClosedComplemented := by
  let K : Submodule ℝ E := G ⊓ L
  have : FiniteDimensional ℝ K := finiteDimensional_of_le h_inf
  obtain ⟨N, hN_closed, hKN⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional K).exists_isClosed_isCompl
  let L' : Submodule ℝ E := L ⊓ N
  have hL'_closed : IsClosed (L' : Set E) := hL.inter hN_closed
  have hKL' : K ⊔ L' = L := by
    dsimp [L']
    rw [inf_comm L N, ← sup_inf_assoc_of_le N (inf_le_right : K ≤ L),
      hKN.codisjoint.eq_top, top_inf_eq]
  have hGL' : G ⊔ L' = G ⊔ L := by
    calc G ⊔ L' = (G ⊔ K) ⊔ L' := by rw [sup_eq_left.mpr (inf_le_left : K ≤ G)]
      _ = G ⊔ (K ⊔ L') := sup_assoc _ _ _
      _ = G ⊔ L := by rw [hKL']
  have hGL'_sup : G ⊔ L' ⊔ X₁ = ⊤ := by rwa [hGL']
  have hGL'_disj : Disjoint G L' := by
    rw [disjoint_iff_inf_le]
    dsimp [L']
    rw [← inf_assoc]
    exact hKN.disjoint.le_bot
  exact closedComplemented_of_sup_finiteDimensional_of_disjoint G L' X₁ hG hL'_closed
    hGL'_sup hGL'_disj

/-- **Brezis, Proposition 11.7.** Let `E` be a real Banach space and `G, L ≤ E` closed subspaces.
If there exist finite-dimensional subspaces `X₁, X₂ ≤ E` such that `G ⊔ L ⊔ X₁ = ⊤` and
`G ⊓ L ≤ X₂`, then both `G` and `L` are topologically complemented in `E`. -/
theorem finite_defect_complement_criterion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L X₁ X₂ : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    (h_sup : G ⊔ L ⊔ X₁ = ⊤) (h_inf : G ⊓ L ≤ X₂) :
    G.ClosedComplemented ∧ L.ClosedComplemented := by
  refine ⟨closedComplemented_of_finite_defect G L X₁ X₂ hG hL h_sup h_inf, ?_⟩
  have h_sup' : L ⊔ G ⊔ X₁ = ⊤ := by rwa [sup_comm L G]
  have h_inf' : L ⊓ G ≤ X₂ := by rwa [inf_comm L G]
  exact closedComplemented_of_finite_defect L G X₁ X₂ hL hG h_sup' h_inf'

end AnalysisBase.FunctionalAnalysis
