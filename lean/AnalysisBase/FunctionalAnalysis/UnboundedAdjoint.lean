/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.UnboundedAdjoint

/-!
# Unbounded operators: Banach-space adjoints and the closability criterion

This module formalizes the Banach-space adjoint of a densely defined unbounded linear operator,
its closedness and graph-annihilator characterization (Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations*, `brezisFunctionalAnalysisSobolev2010`, Section 2.6,
printed pp. 43–45), together with Friedman's sequential criterion for closability of a linear
operator (Friedman, *Foundations of Modern Analysis*, `friedmanFoundationsModernAnalysis1982`,
Section 4.7, Definition 4.7.2 and Theorem 4.7.1, printed p. 145):

* `AnalysisBase.FunctionalAnalysis.banachAdjoint`: the Banach-space adjoint
  `A* : D(A*) ⊆ F* → E*` (`StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E`) of `A : E →ₗ.[ℝ] F`
  (Brezis, §2.6, pp. 43–44; new definition requiring owner approval).
* `AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_domain_iff`: domain characterization
  `v ∈ D(A*) ↔ ∃ c ≥ 0, ∀ u ∈ D(A), |v (A u)| ≤ c * ‖u‖` (Brezis, §2.6, p. 43).
* `AnalysisBase.FunctionalAnalysis.banachAdjoint_apply_eq_and_unique`: the fundamental duality
  identity `(A* v) u = v (A u)` on `D(A)` and uniqueness of `A* v` when `D(A)` is dense
  (Brezis, §2.6, p. 44).
* `AnalysisBase.FunctionalAnalysis.toPMap_banachAdjoint_eq_precomp`: compatibility with the
  bounded Banach transpose `T.precomp ℝ` and norm equality `‖T.precomp ℝ‖ = ‖T‖`
  (Brezis, §2.6, Remark 16, pp. 44–45).
* `AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_graph_iff` and
  `AnalysisBase.FunctionalAnalysis.banachAdjoint_graph_skewSwap_eq_orthogonalBilin`: pointwise and
  submodule graph-annihilator relations `I[G(A*)] = G(A)^⊥` (Brezis, §2.6, p. 45).
* `AnalysisBase.FunctionalAnalysis.banachAdjoint_isClosed` (**Brezis, Proposition 2.17**, p. 45):
  if `D(A)` is dense in `E`, then `banachAdjoint A` is a closed operator.
* `AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension` and
  `AnalysisBase.FunctionalAnalysis.isClosable_iff_tendsto_eq_zero` (**Friedman, Definition 4.7.2
  and Theorem 4.7.1**, p. 145): `T` is closable (equivalently, admits a smallest closed linear
  extension) if and only if `u_n ∈ D(T)`, `u_n → 0`, and `T u_n → y` imply `y = 0`.
-/

open Filter Function Set Topology

namespace AnalysisBase.FunctionalAnalysis

private lemma strongDual_eq_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : Dense (S : Set E)) {f g : StrongDual ℝ E}
    (hfg : ∀ u : S, f (u : E) = g (u : E)) : f = g := by
  ext x
  have hclosed : IsClosed {z : E | f z = g z} := isClosed_eq f.continuous g.continuous
  have hsub : (S : Set E) ⊆ {z : E | f z = g z} := fun z hz => hfg ⟨z, hz⟩
  have huniv : closure (S : Set E) ⊆ {z : E | f z = g z} := hclosed.closure_subset_iff.mpr hsub
  exact huniv (by simp [hS.closure_eq])

private lemma banachAdjointExtend_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : StrongDual ℝ F)
    (hv : Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)) (u : A.domain) :
    ((⟨(v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv⟩ : StrongDual ℝ A.domain).extend
      (Submodule.subtypeL A.domain)) (u : E) = v (A u) :=
  ContinuousLinearMap.extend_eq
    (⟨(v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv⟩ : StrongDual ℝ A.domain)
    hA.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing u

/-- **Brezis, Section 2.6, Definition of `D(A*)` (printed p. 43).** A continuous linear functional
`v ∈ F*` belongs to the domain of `banachAdjoint A` if and only if there exists a constant `c ≥ 0`
such that `|v (A u)| ≤ c * ‖u‖` for all `u ∈ D(A)`.

Brezis states Section 2.6 for Banach spaces `E` and `F`; completeness is not used in the equivalence
between continuity and boundedness of a linear functional on `D(A)`. -/
theorem mem_banachAdjoint_domain_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) (v : StrongDual ℝ F) :
    v ∈ (banachAdjoint A).domain ↔ ∃ c ≥ 0, ∀ u : A.domain, |v (A u)| ≤ c * ‖(u : E)‖ := by
  change Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun) ↔ _
  constructor
  · intro hv
    let G : StrongDual ℝ A.domain := ⟨(v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv⟩
    refine ⟨‖G‖, norm_nonneg G, fun u => ?_⟩
    simpa [G, Real.norm_eq_abs] using G.le_opNorm u
  · rintro ⟨c, -, hc⟩
    exact (((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun).mkContinuous c fun u => by
      simpa [Real.norm_eq_abs] using hc u).continuous

/-- **Brezis, Section 2.6, Fundamental duality relation and uniqueness (printed p. 44).** If `D(A)`
is dense in `E`, then `(A* v) u = v (A u)` for every `u ∈ D(A)` and `v ∈ D(A*)`, and `A* v` is the
unique continuous linear functional on `E` satisfying this identity on `D(A)`.

Completeness of `E` and `F` is omitted because extension by uniform continuity on `D(A)` uses only
completeness of the scalar field `ℝ` (Brezis, Remark 14, p. 44). -/
theorem banachAdjoint_apply_eq_and_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : (banachAdjoint A).domain) :
    (∀ u : A.domain, banachAdjoint A v (u : E) = (v : StrongDual ℝ F) (A u)) ∧
      ∀ f : StrongDual ℝ E,
        (∀ u : A.domain, f (u : E) = (v : StrongDual ℝ F) (A u)) →
          f = banachAdjoint A v := by
  have happ : ∀ u : A.domain, banachAdjoint A v (u : E) = (v : StrongDual ℝ F) (A u) := by
    intro u
    classical
    unfold banachAdjoint at v ⊢
    simp only [LinearPMap.mk_apply, hA, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    exact banachAdjointExtend_apply hA v.1 v.2 u
  refine ⟨happ, fun f hf => ?_⟩
  exact strongDual_eq_of_dense hA fun u => (hf u).trans (happ u).symm

/-- **Brezis, Section 2.6, Remark 16 (printed pp. 44–45).** Restricting a bounded linear operator
`T : E →L[ℝ] F` to a dense submodule `p ≤ E` (in particular `p = ⊤`) yields a `LinearPMap` whose
Banach adjoint coincides globally with `T.precomp ℝ` on `StrongDual ℝ F`, and
`‖T.precomp ℝ‖ = ‖T‖`. -/
theorem toPMap_banachAdjoint_eq_precomp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {p : Submodule ℝ E}
    (hp : Dense (p : Set E)) :
    banachAdjoint (T.toLinearMap.toPMap p) =
      (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).toLinearMap.toPMap ⊤ ∧
      ‖(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)‖ = ‖T‖ := by
  refine ⟨?_, ?_⟩
  · refine LinearPMap.ext ?_ fun v hv htop => ?_
    · ext v
      simp only [LinearMap.toPMap_domain, Submodule.mem_top, iff_true]
      change Continuous
        ((v : F →L[ℝ] ℝ).toLinearMap.comp (T.toLinearMap.toPMap p).toFun)
      have hcomp :
          (((v : F →L[ℝ] ℝ).toLinearMap.comp (T.toLinearMap.toPMap p).toFun) : p → ℝ) =
            (v.comp (T.comp p.subtypeL) : p → ℝ) := rfl
      rw [hcomp]
      exact (v.comp (T.comp p.subtypeL)).continuous
    · symm
      have hp' : Dense ((T.toLinearMap.toPMap p).domain : Set E) := hp
      refine (banachAdjoint_apply_eq_and_unique hp' ⟨v, hv⟩).2
        ((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v) fun u => ?_
      rfl
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg T) (norm_nonneg v)) fun u => ?_
      calc ‖((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v) u‖
          = ‖v (T u)‖ := rfl
        _ ≤ ‖v‖ * ‖T u‖ := v.le_opNorm (T u)
        _ ≤ ‖v‖ * (‖T‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg v)
        _ = ‖T‖ * ‖v‖ * ‖u‖ := by ring
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)) fun u => ?_
      by_cases hTu : T u = 0
      · rw [hTu, norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg u)
      · obtain ⟨v, hv_norm, hv_apply⟩ := exists_dual_vector ℝ (T u) (norm_ne_zero_iff.mpr hTu)
        have hval : ‖T u‖ = ((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v) u := by
          change ‖T u‖ = v (T u)
          simpa using hv_apply.symm
        calc ‖T u‖
            = |((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v) u| := by
                rw [← hval, abs_of_nonneg (norm_nonneg _)]
          _ = ‖((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v) u‖ :=
                (Real.norm_eq_abs _).symm
          _ ≤ ‖(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v‖ * ‖u‖ :=
                ((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v).le_opNorm u
          _ ≤ (‖(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)‖ * ‖v‖) * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  ((T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).le_opNorm v)
                  (norm_nonneg u)
          _ = ‖(T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)‖ * ‖u‖ := by
                rw [hv_norm, mul_one]

/-- **Brezis, Section 2.6, Pointwise graph orthogonality relation (printed p. 45).** Let
`A : E →ₗ.[ℝ] F` have dense domain in `E`. A pair `(v, f) ∈ F* × E*` lies in the graph of
`banachAdjoint A` if and only if `-f u + v (A u) = 0` for all `u ∈ D(A)`. -/
theorem mem_banachAdjoint_graph_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) (v : StrongDual ℝ F) (f : StrongDual ℝ E) :
    (v, f) ∈ (banachAdjoint A).graph ↔ ∀ u : A.domain, -f (u : E) + v (A u) = 0 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩ u
    have happ := (banachAdjoint_apply_eq_and_unique hA w).1 u
    linarith
  · intro h
    have hf_eq : ∀ u : A.domain, v (A u) = f (u : E) := fun u => by linarith [h u]
    have hv : v ∈ (banachAdjoint A).domain := by
      change Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)
      have hcomp :
          (((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun) : A.domain → ℝ) =
            (f.comp (Submodule.subtypeL A.domain) : A.domain → ℝ) := by
        ext u
        exact hf_eq u
      rw [hcomp]
      exact (f.comp (Submodule.subtypeL A.domain)).continuous
    refine ⟨⟨v, hv⟩, rfl, ?_⟩
    exact ((banachAdjoint_apply_eq_and_unique hA ⟨v, hv⟩).2 f fun u => (hf_eq u).symm).symm

/-- **Brezis, Section 2.6, Graph annihilator identity `I[G(A*)] = G(A)^⊥` (printed p. 45).** Let
`A : E →ₗ.[ℝ] F` have dense domain in `E`. Under the linear isomorphism
`F* × E* ≃ₗ[ℝ] E* × F* ≃ₗ[ℝ] (E × F)*` sending `(v, f)` to `(-f).coprod v` (i.e.
`(u, y) ↦ -f u + v y`, representing Brezis's `I([v, f]) = [-f, v]` under the canonical
identification `E* × F* ≃ (E × F)*`), the image of the graph `G(A*)` equals the annihilator
`G(A)^⊥` of `G(A)` in `StrongDual ℝ (E × F)`.

Brezis identifies `(E × F)*` implicitly with `E* × F*`; in Lean these are distinct types related by
`ContinuousLinearMap.coprodEquiv`, and `I` is `LinearEquiv.skewSwap`. Completeness of `E` and `F`
is not needed. -/
theorem banachAdjoint_graph_skewSwap_eq_orthogonalBilin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →ₗ.[ℝ] F} (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).graph.map
        (((LinearEquiv.skewSwap ℝ (StrongDual ℝ F) (StrongDual ℝ E)).trans
          ContinuousLinearMap.coprodEquiv).toLinearMap) =
      A.graph.orthogonalBilin (topDualPairing ℝ (E × F)).flip := by
  ext ψ
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    Prod.exists, LinearEquiv.skewSwap_apply, ContinuousLinearMap.coprodEquiv_apply,
    Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply]
  constructor
  · rintro ⟨v, f, hvf, rfl⟩ ⟨u, y⟩ huy
    rw [LinearPMap.mem_graph_iff] at huy
    rcases huy with ⟨u₀, rfl, rfl⟩
    change -f (u₀ : E) + v (A u₀) = 0
    exact (mem_banachAdjoint_graph_iff hA v f).mp hvf u₀
  · intro hψ
    let g : StrongDual ℝ E := ψ.comp (ContinuousLinearMap.inl ℝ E F)
    let v : StrongDual ℝ F := ψ.comp (ContinuousLinearMap.inr ℝ E F)
    refine ⟨v, -g, ?_, ?_⟩
    · rw [mem_banachAdjoint_graph_iff hA]
      intro u
      have hu_mem : ((u : E), A u) ∈ A.graph := A.mem_graph u
      have h0 := hψ ((u : E), A u) hu_mem
      have hdecomp : ψ ((u : E), A u) = g (u : E) + v (A u) :=
        (ψ.comp_inl_add_comp_inr ((u : E), A u)).symm
      simp only [neg_apply, neg_neg]
      linarith
    · apply ContinuousLinearMap.ext
      intro p
      simp only [ContinuousLinearMap.coprod_apply, neg_neg]
      exact ψ.comp_inl_add_comp_inr p

/-- **Brezis, Proposition 2.17 (printed p. 45).** If `A : E →ₗ.[ℝ] F` is densely defined, then its
Banach-space adjoint `banachAdjoint A` is a closed operator (`G(A*)` is closed in `F* × E*`).

Brezis states Proposition 2.17 for Banach spaces `E` and `F`; neither `banachAdjoint` nor its
closedness uses completeness of `E` or `F`. -/
theorem banachAdjoint_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E)) :
    (banachAdjoint A).IsClosed := by
  rw [LinearPMap.IsClosed]
  have heq :
      ((banachAdjoint A).graph : Set (StrongDual ℝ F × StrongDual ℝ E)) =
        ⋂ u : A.domain, {p : StrongDual ℝ F × StrongDual ℝ E | -p.2 (u : E) + p.1 (A u) = 0} := by
    ext ⟨v, f⟩
    simp [mem_banachAdjoint_graph_iff hA]
  rw [heq]
  refine isClosed_iInter fun u => isClosed_eq ?_ continuous_const
  exact ((ContinuousLinearMap.apply ℝ ℝ (u : E)).continuous.comp continuous_snd).neg.add
    ((ContinuousLinearMap.apply ℝ ℝ (A u)).continuous.comp continuous_fst)

/-- **Friedman, Definition 4.7.2 (printed p. 145).** Equivalence between Mathlib's
`LinearPMap.IsClosable` (the closure of the graph of `T` in `E × F` is the graph of a partial
linear operator) and Friedman's definition that `T` admits a closure `S`—a closed linear extension
of `T` contained in every closed linear extension `S'` of `T`. -/
theorem isClosable_iff_exists_least_closed_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ.[ℝ] F) :
    T.IsClosable ↔
      ∃ S : E →ₗ.[ℝ] F, S.IsClosed ∧ T ≤ S ∧
        ∀ S' : E →ₗ.[ℝ] F, S'.IsClosed → T ≤ S' → S ≤ S' := by
  constructor
  · intro hT
    refine ⟨T.closure, hT.closure_isClosed, T.le_closure, fun S' hS' hTS' => ?_⟩
    refine LinearPMap.le_of_le_graph ?_
    rw [← hT.graph_closure_eq_closure_graph]
    exact T.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hTS') hS'
  · rintro ⟨S, hS_closed, hTS, -⟩
    exact LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨S, hS_closed, hTS⟩

/-- **Friedman, Theorem 4.7.1 (printed p. 145).** Let `T : E →ₗ.[ℝ] F` be a partially defined
linear operator between real normed spaces. Then `T` is closable (`T.IsClosable`, equivalently has
a smallest closed linear extension by `isClosable_iff_exists_least_closed_extension`) if and only
if for every sequence `u : ℕ → T.domain` and every `y : F`, `(u n : E) → 0` in `E` and
`T (u n) → y` in `F` imply `y = 0`.

Friedman states Theorem 4.7.1 for Banach spaces `X` and `Y` and writes `x_n ∈ D_T`; here elements
of `D_T` are typed as `u : ℕ → T.domain` so `T (u n)` applies directly without subtype wrapping,
and completeness of `E` and `F` is omitted because neither direction uses completeness (only
metrizability of the product norm topology on `E × F`). -/
theorem isClosable_iff_tendsto_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ.[ℝ] F) :
    T.IsClosable ↔
      ∀ (u : ℕ → T.domain) (y : F),
        Tendsto (fun n => (u n : E)) atTop (𝓝 0) →
        Tendsto (fun n => T (u n)) atTop (𝓝 y) → y = 0 := by
  constructor
  · rintro ⟨T', hT'⟩ u y hu hy
    have hlim : Tendsto (fun n => ((u n : E), T (u n))) atTop (𝓝 ((0 : E), y)) :=
      hu.prodMk_nhds hy
    have hmem_cl : ((0 : E), y) ∈ closure (T.graph : Set (E × F)) :=
      mem_closure_of_tendsto hlim <| Filter.Eventually.of_forall fun n => T.mem_graph (u n)
    have hmem_T' : ((0 : E), y) ∈ T'.graph := by
      rw [← hT']
      exact hmem_cl
    exact T'.graph_fst_eq_zero_snd hmem_T' rfl
  · intro hseq
    refine ⟨T.graph.topologicalClosure.toLinearPMap, ?_⟩
    symm
    refine Submodule.toLinearPMap_graph_eq T.graph.topologicalClosure ?_
    rintro ⟨x₀, y⟩ hmem hx₀
    dsimp only at hx₀
    subst hx₀
    have hmem_cl : ((0 : E), y) ∈ closure (T.graph : Set (E × F)) := hmem
    obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    have hgraph : ∀ n, ∃ u : T.domain, (u : E) = (z n).1 ∧ T u = (z n).2 := fun n => by
      have hzn : z n ∈ T.graph := hz_mem n
      rw [LinearPMap.mem_graph_iff] at hzn
      rcases hzn with ⟨u, hu₁, hu₂⟩
      exact ⟨u, hu₁, hu₂⟩
    choose u hu_fst hu_snd using hgraph
    have hu_lim : Tendsto (fun n => (u n : E)) atTop (𝓝 0) := by
      simp_rw [hu_fst]
      exact (continuous_fst.tendsto ((0 : E), y)).comp hz_lim
    have hTu_lim : Tendsto (fun n => T (u n)) atTop (𝓝 y) := by
      simp_rw [hu_snd]
      exact (continuous_snd.tendsto ((0 : E), y)).comp hz_lim
    exact hseq u y hu_lim hTu_lim

end AnalysisBase.FunctionalAnalysis
