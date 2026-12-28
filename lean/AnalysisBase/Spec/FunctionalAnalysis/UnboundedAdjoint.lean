/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the Banach-space adjoint of an unbounded operator

Definitions only, with the private lemmas the definition needs in order to elaborate. This file
is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.FunctionalAnalysis.banachAdjoint`: the adjoint `A* : D(A*) ⊆ F* → E*` of a
  partially defined linear operator `A : E →ₗ.[ℝ] F` (Brezis 2011, Section 2.6, pp. 43–44).
-/

open Filter Function Set Topology

namespace AnalysisBase.FunctionalAnalysis

private lemma banachAdjointDomain_zero_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) :
    Continuous (((0 : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun) := by
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp]
  exact continuous_zero

private lemma banachAdjointDomain_add_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F)
    {v₁ v₂ : StrongDual ℝ F}
    (hv₁ : Continuous ((v₁ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun))
    (hv₂ : Continuous ((v₂ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)) :
    Continuous (((v₁ + v₂ : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun) := by
  have hcomp :
      (((v₁ + v₂ : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun : A.domain → ℝ) =
        fun u => v₁ (A u) + v₂ (A u) := rfl
  rw [hcomp]
  exact hv₁.add hv₂

private lemma banachAdjointDomain_smul_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F)
    (c : ℝ) {v : StrongDual ℝ F}
    (hv : Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)) :
    Continuous (((c • v : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun) := by
  have hcomp :
      (((c • v : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun : A.domain → ℝ) =
        fun u => c * v (A u) := rfl
  rw [hcomp]
  exact continuous_const.mul hv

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

private lemma banachAdjointExtend_map_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E))
    {v₁ v₂ : StrongDual ℝ F}
    (hv₁ : Continuous ((v₁ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun))
    (hv₂ : Continuous ((v₂ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)) :
    ((⟨((v₁ + v₂ : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun,
        banachAdjointDomain_add_mem A hv₁ hv₂⟩ : StrongDual ℝ A.domain).extend
      (Submodule.subtypeL A.domain)) =
      ((⟨(v₁ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv₁⟩ : StrongDual ℝ A.domain).extend
        (Submodule.subtypeL A.domain)) +
      ((⟨(v₂ : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv₂⟩ : StrongDual ℝ A.domain).extend
        (Submodule.subtypeL A.domain)) :=
  strongDual_eq_of_dense hA fun u => by
    rw [add_apply,
      banachAdjointExtend_apply hA (v₁ + v₂) (banachAdjointDomain_add_mem A hv₁ hv₂) u,
      banachAdjointExtend_apply hA v₁ hv₁ u,
      banachAdjointExtend_apply hA v₂ hv₂ u,
      add_apply]

private lemma banachAdjointExtend_map_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ.[ℝ] F}
    (hA : Dense (A.domain : Set E))
    (c : ℝ) {v : StrongDual ℝ F}
    (hv : Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)) :
    ((⟨((c • v : StrongDual ℝ F) : F →L[ℝ] ℝ).toLinearMap.comp A.toFun,
        banachAdjointDomain_smul_mem A c hv⟩ : StrongDual ℝ A.domain).extend
      (Submodule.subtypeL A.domain)) =
      c • ((⟨(v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, hv⟩ : StrongDual ℝ A.domain).extend
        (Submodule.subtypeL A.domain)) :=
  strongDual_eq_of_dense hA fun u => by
    rw [smul_apply,
      banachAdjointExtend_apply hA (c • v) (banachAdjointDomain_smul_mem A c hv) u,
      banachAdjointExtend_apply hA v hv u,
      smul_apply]

/-- The Banach-space adjoint `A* : D(A*) ⊆ F* → E*` of a partially defined linear operator
`A : E →ₗ.[ℝ] F`, realized as a `LinearPMap` `StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E`
(Brezis, `brezisFunctionalAnalysisSobolev2010`, Section 2.6, printed pp. 43–44).

Its domain consists of all `v ∈ StrongDual ℝ F` for which `u ↦ v (A u)` is continuous on
`A.domain` (equivalently bounded by `c * ‖u‖`, see `mem_banachAdjoint_domain_iff`). When
`A.domain` is dense in `E`, `banachAdjoint A v` is the unique continuous linear extension of
`u ↦ v (A u)` to `E` (Brezis, Remark 14, p. 44, via completeness of `ℝ`, requiring completeness of
neither `E` nor `F`). Following Mathlib's `LinearPMap.adjoint` convention, `toFun` takes the junk
value `0` when `A.domain` is not dense in `E`; every theorem about `banachAdjoint` explicitly
assumes `Dense (A.domain : Set E)`. -/
noncomputable def banachAdjoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) :
    StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E where
  domain :=
    { carrier := {v : StrongDual ℝ F | Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)}
      zero_mem' := banachAdjointDomain_zero_mem A
      add_mem' := fun hv₁ hv₂ => banachAdjointDomain_add_mem A hv₁ hv₂
      smul_mem' := fun c _ hv => banachAdjointDomain_smul_mem A c hv }
  toFun := open Classical in
    if hA : Dense (A.domain : Set E) then
      { toFun := fun v =>
          (⟨(v.1 : F →L[ℝ] ℝ).toLinearMap.comp A.toFun, v.2⟩ : StrongDual ℝ A.domain).extend
            (Submodule.subtypeL A.domain)
        map_add' := fun v₁ v₂ => banachAdjointExtend_map_add hA v₁.2 v₂.2
        map_smul' := fun c v => banachAdjointExtend_map_smul hA c v.2 }
    else 0

end AnalysisBase.FunctionalAnalysis
