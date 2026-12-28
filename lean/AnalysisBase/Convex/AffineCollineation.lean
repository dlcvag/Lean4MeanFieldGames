/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Fundamental Theorem of Affine Geometry on `ℝᵐ`

This file formalizes Lemma C.9 (`appendix-L-characterization.tex`, lines 301–308) from
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: for `m ≥ 2`, an injective map
`G : ℝᵐ → ℝᵐ` that maps every straight line onto a straight line is affine, `G(x) = G(0) + B x`,
with `B` an invertible `m × m` matrix.

## Proof outline

The book states Lemma C.9 without proof. We give the classical proof (following Berger,
*Geometry I*, Theorem 2.6.3, and Artin, *Geometric Algebra*, Chapter II, §10):

1. Shift to `F(x) = G(x) - G(0)` so `F(0) = 0`, `F` is injective, and `F '' line[ℝ, x, y] =
   line[ℝ, F x, F y]` for all `x ≠ y`.
2. Show that `F` sends every finite-dimensional subspace `W ⊔ span{v}` onto `F '' W ⊔ span{F v}`,
   preserving linear independence of pairs.
3. For linearly independent `x, y`, the parallelogram lines `line[ℝ, 0, x]` and `line[ℝ, y, x + y]`
   are disjoint inside `span{x, y}`, so their images are disjoint inside `span{F x, F y}`; this
   forces `F (x + y) = F x + F y`.
4. Extend additivity to all pairs using `2 ≤ Module.finrank ℝ V` to pick an auxiliary independent
   vector `z`.
5. Deduce `F (t • x) = σ(t) • F x` for a single ring endomorphism `σ : ℝ →+* ℝ`, apply
   `Real.ringHom_apply` to get `σ = id`, and upgrade the injective linear endomorphism `F` of a
   finite-dimensional space to a `LinearEquiv` and `AffineEquiv`.

## Main results

* `exists_affineEquiv_of_injective_image_line`: general finite-dimensional real vector space
  version (`2 ≤ Module.finrank ℝ V`).
* `exists_affineEquiv_euclidean_of_injective_image_line`: `AffineEquiv` form on
  `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`).
* `exists_isUnit_matrix_of_injective_image_line`: matrix form `G x = G 0 + B x` with
  `IsUnit B.det` on `EuclideanSpace ℝ (Fin m)` (`2 ≤ m`).
-/

open Set
open scoped Affine

namespace AnalysisBase.Convex

section Helpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma mem_line_iff (p q z : V) :
    z ∈ line[ℝ, p, q] ↔ ∃ r : ℝ, (1 - r) • p + r • q = z := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply_module]

private lemma line_zero_eq_span (v : V) :
    (line[ℝ, (0 : V), v] : Set V) = (Submodule.span ℝ ({v} : Set V) : Set V) := by
  ext z
  simp only [SetLike.mem_coe, mem_line_iff, smul_zero, zero_add, Submodule.mem_span_singleton]

private lemma image_line_eq_line_image {G : V → V} (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : V, x ≠ y → ∃ a b : V, a ≠ b ∧
      G '' (line[ℝ, x, y] : Set V) = (line[ℝ, a, b] : Set V))
    {x y : V} (hxy : x ≠ y) :
    G '' (line[ℝ, x, y] : Set V) = (line[ℝ, G x, G y] : Set V) := by
  obtain ⟨a, b, _, heq⟩ := hG_line x y hxy
  have hGx : G x ∈ line[ℝ, a, b] := by
    have : G x ∈ G '' (line[ℝ, x, y] : Set V) := ⟨x, left_mem_affineSpan_pair ℝ x y, rfl⟩
    rwa [heq] at this
  have hGy : G y ∈ line[ℝ, a, b] := by
    have : G y ∈ G '' (line[ℝ, x, y] : Set V) := ⟨y, right_mem_affineSpan_pair ℝ x y, rfl⟩
    rwa [heq] at this
  have hGne : G x ≠ G y := fun h => hxy (hG_inj h)
  rw [heq, affineSpan_pair_eq_of_mem_of_mem_of_ne hGx hGy hGne]

private lemma line_subset_submodule {W : Submodule ℝ V} {p q : V} (hp : p ∈ W) (hq : q ∈ W) :
    (line[ℝ, p, q] : Set V) ⊆ (W : Set V) := by
  intro z hz
  obtain ⟨r, rfl⟩ := (mem_line_iff p q z).mp hz
  exact W.add_mem (W.smul_mem (1 - r) hp) (W.smul_mem r hq)

private lemma image_sup_span_singleton {F : V → V}
    (hF0 : F 0 = 0) (hF_inj : Function.Injective F)
    (hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V))
    {W W' : Submodule ℝ V} (hW : F '' (W : Set V) = (W' : Set V))
    {v : V} (hv : v ∉ W) :
    F v ∉ W' ∧
      F '' ((W ⊔ Submodule.span ℝ ({v} : Set V) : Submodule ℝ V) : Set V) =
        ((W' ⊔ Submodule.span ℝ ({F v} : Set V) : Submodule ℝ V) : Set V) := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hFv_not_mem : F v ∉ W' := by
    intro hmem
    have : F v ∈ F '' (W : Set V) := by rwa [hW]
    obtain ⟨w, hw, heq⟩ := this
    exact hv (hF_inj heq ▸ hw)
  refine ⟨hFv_not_mem, ?_⟩
  have hF_span_v : F '' (Submodule.span ℝ ({v} : Set V) : Set V) =
      (Submodule.span ℝ ({F v} : Set V) : Set V) := by
    rw [← line_zero_eq_span v, ← line_zero_eq_span (F v)]
    have h := hF_line 0 v hv0.symm
    rwa [hF0] at h
  ext z'
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hz ⊢
    obtain ⟨w, hw, u, hu, rfl⟩ := hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_smul, add_zero]
      have hFw : F w ∈ W' := by rw [← SetLike.mem_coe, ← hW]; exact ⟨w, hw, rfl⟩
      exact ⟨F w, hFw, 0, Submodule.zero_mem _, add_zero _⟩
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [one_smul]
        let p : V := (2 : ℝ) • w
        let q : V := (2 : ℝ) • v
        have hp : p ∈ W := W.smul_mem 2 hw
        have hq_not_W : q ∉ W := by
          intro hq
          have : (2 : ℝ)⁻¹ • q ∈ W := W.smul_mem 2⁻¹ hq
          have hv' : (2 : ℝ)⁻¹ • q = v := by simp [q, smul_smul]
          exact hv (hv' ▸ this)
        have hpq : p ≠ q := fun h => hq_not_W (h ▸ hp)
        have hmem_line : w + v ∈ line[ℝ, p, q] := by
          rw [mem_line_iff]
          refine ⟨(1 / 2 : ℝ), ?_⟩
          simp only [p, q, smul_smul]
          norm_num
        have hFmem : F (w + v) ∈ line[ℝ, F p, F q] := by
          rw [← SetLike.mem_coe, ← hF_line p q hpq]
          exact ⟨w + v, hmem_line, rfl⟩
        have hFp : F p ∈ W' ⊔ Submodule.span ℝ ({F v} : Set V) := by
          have : F p ∈ W' := by rw [← SetLike.mem_coe, ← hW]; exact ⟨p, hp, rfl⟩
          exact Submodule.mem_sup_left this
        have hFq : F q ∈ W' ⊔ Submodule.span ℝ ({F v} : Set V) := by
          have hq_span : q ∈ Submodule.span ℝ ({v} : Set V) :=
            Submodule.mem_span_singleton.mpr ⟨2, rfl⟩
          have : F q ∈ Submodule.span ℝ ({F v} : Set V) := by
            rw [← SetLike.mem_coe, ← hF_span_v]
            exact ⟨q, hq_span, rfl⟩
          exact Submodule.mem_sup_right this
        exact Submodule.mem_sup.mp (line_subset_submodule hFp hFq hFmem)
      · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        let p : V := (1 - t)⁻¹ • w
        have hp : p ∈ W := W.smul_mem (1 - t)⁻¹ hw
        have hpv : p ≠ v := fun h => hv (h ▸ hp)
        have hmem_line : w + t • v ∈ line[ℝ, p, v] := by
          rw [mem_line_iff]
          refine ⟨t, ?_⟩
          simp only [p, smul_smul, mul_inv_cancel₀ h1t, one_smul]
        have hFmem : F (w + t • v) ∈ line[ℝ, F p, F v] := by
          rw [← SetLike.mem_coe, ← hF_line p v hpv]
          exact ⟨w + t • v, hmem_line, rfl⟩
        have hFp : F p ∈ W' ⊔ Submodule.span ℝ ({F v} : Set V) := by
          have : F p ∈ W' := by rw [← SetLike.mem_coe, ← hW]; exact ⟨p, hp, rfl⟩
          exact Submodule.mem_sup_left this
        have hFv : F v ∈ W' ⊔ Submodule.span ℝ ({F v} : Set V) :=
          Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        exact Submodule.mem_sup.mp (line_subset_submodule hFp hFv hFmem)
  · intro hz'
    rw [SetLike.mem_coe, Submodule.mem_sup] at hz'
    obtain ⟨w', hw', u', hu', rfl⟩ := hz'
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_smul, add_zero]
      have : w' ∈ F '' (W : Set V) := by rwa [hW]
      obtain ⟨w, hw, rfl⟩ := this
      exact ⟨w, Submodule.mem_sup_left hw, rfl⟩
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [one_smul]
        have h2w' : (2 : ℝ) • w' ∈ F '' (W : Set V) := by
          rw [hW]; exact W'.smul_mem 2 hw'
        obtain ⟨p, hp, hFp⟩ := h2w'
        have h2Fv : (2 : ℝ) • F v ∈ F '' (Submodule.span ℝ ({v} : Set V) : Set V) := by
          rw [hF_span_v]; exact Submodule.mem_span_singleton.mpr ⟨2, rfl⟩
        obtain ⟨q, hq_span, hFq⟩ := h2Fv
        have hpq : p ≠ q := by
          intro h
          have h2eq : (2 : ℝ) • F v = (2 : ℝ) • w' := by rw [← hFq, ← hFp, h]
          have hFv_eq : F v = w' := by
            have := congr_arg ((2 : ℝ)⁻¹ • ·) h2eq
            simpa [smul_smul] using this
          exact hFv_not_mem (hFv_eq ▸ hw')
        have hmem_line : w' + F v ∈ line[ℝ, F p, F q] := by
          rw [mem_line_iff]
          refine ⟨(1 / 2 : ℝ), ?_⟩
          rw [hFp, hFq, smul_smul, smul_smul]
          norm_num
        rw [← SetLike.mem_coe, ← hF_line p q hpq] at hmem_line
        obtain ⟨z, hz_line, hFz⟩ := hmem_line
        have hz_mem : z ∈ W ⊔ Submodule.span ℝ ({v} : Set V) :=
          line_subset_submodule (Submodule.mem_sup_left hp)
            (Submodule.mem_sup_right hq_span) hz_line
        exact ⟨z, hz_mem, hFz⟩
      · have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
        have hp'_mem : (1 - s)⁻¹ • w' ∈ F '' (W : Set V) := by
          rw [hW]; exact W'.smul_mem (1 - s)⁻¹ hw'
        obtain ⟨p, hp, hFp⟩ := hp'_mem
        have hpv : p ≠ v := fun h => hv (h ▸ hp)
        have hmem_line : w' + s • F v ∈ line[ℝ, F p, F v] := by
          rw [mem_line_iff]
          refine ⟨s, ?_⟩
          rw [hFp, smul_smul, mul_inv_cancel₀ h1s, one_smul]
        rw [← SetLike.mem_coe, ← hF_line p v hpv] at hmem_line
        obtain ⟨z, hz_line, hFz⟩ := hmem_line
        have hz_mem : z ∈ W ⊔ Submodule.span ℝ ({v} : Set V) :=
          line_subset_submodule (Submodule.mem_sup_left hp)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) hz_line
        exact ⟨z, hz_mem, hFz⟩

private lemma image_span_pair {F : V → V}
    (hF0 : F 0 = 0) (hF_inj : Function.Injective F)
    (hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V))
    {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ ({x} : Set V)) :
    F x ≠ 0 ∧ F y ∉ Submodule.span ℝ ({F x} : Set V) ∧
      F '' ((Submodule.span ℝ ({x} : Set V) ⊔ Submodule.span ℝ ({y} : Set V) :
        Submodule ℝ V) : Set V) =
        ((Submodule.span ℝ ({F x} : Set V) ⊔ Submodule.span ℝ ({F y} : Set V) :
          Submodule ℝ V) : Set V) := by
  have hFx : F x ≠ 0 := fun h => hx (hF_inj (h.trans hF0.symm))
  have hspan_x : F '' (Submodule.span ℝ ({x} : Set V) : Set V) =
      (Submodule.span ℝ ({F x} : Set V) : Set V) := by
    rw [← line_zero_eq_span x, ← line_zero_eq_span (F x)]
    have h := hF_line 0 x hx.symm
    rwa [hF0] at h
  obtain ⟨hFy, hsup⟩ := image_sup_span_singleton hF0 hF_inj hF_line hspan_x hy
  exact ⟨hFx, hFy, hsup⟩

private lemma map_add_of_not_mem_span {F : V → V}
    (hF0 : F 0 = 0) (hF_inj : Function.Injective F)
    (hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V))
    {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ ({x} : Set V)) :
    F (x + y) = F x + F y := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
  obtain ⟨hFx, hFy, hsup⟩ := image_span_pair hF0 hF_inj hF_line hx hy
  have hxy_in : x + y ∈ Submodule.span ℝ ({x} : Set V) ⊔ Submodule.span ℝ ({y} : Set V) :=
    Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _))
      (Submodule.subset_span (Set.mem_singleton _))
  have hFxy_in : F (x + y) ∈
      Submodule.span ℝ ({F x} : Set V) ⊔ Submodule.span ℝ ({F y} : Set V) := by
    rw [← SetLike.mem_coe, ← hsup]
    exact ⟨x + y, hxy_in, rfl⟩
  obtain ⟨u, hu, v, hv, hdecomp⟩ := Submodule.mem_sup.mp hFxy_in
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  -- Show b = 1 using disjointness of line[ℝ, 0, x] and line[ℝ, y, x + y]
  have hb : b = 1 := by
    by_contra hb1
    have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
    let r : ℝ := (1 - b)⁻¹
    let w' : V := (1 - r) • F y + r • F (x + y)
    have hw'_line1 : w' ∈ line[ℝ, F y, F (x + y)] := (mem_line_iff _ _ _).mpr ⟨r, rfl⟩
    have hw'_eq : w' = (r * a) • F x := by
      dsimp only [w']
      rw [← hdecomp, smul_add, smul_smul, smul_smul]
      have hcoef : (1 - r) + r * b = 0 := by
        dsimp only [r]
        field_simp [h1b]
        ring
      calc (1 - r) • F y + ((r * a) • F x + (r * b) • F y)
          = (r * a) • F x + ((1 - r) + r * b) • F y := by rw [add_smul]; abel
        _ = (r * a) • F x := by rw [hcoef, zero_smul, add_zero]
    have hw'_line2 : w' ∈ line[ℝ, (0 : V), F x] := by
      rw [← SetLike.mem_coe, line_zero_eq_span]
      exact Submodule.mem_span_singleton.mpr ⟨r * a, hw'_eq.symm⟩
    have hy_ne_xy : y ≠ x + y := fun h => hx (by
      have : x + y - y = y - y := congr_arg (· - y) h.symm
      simpa using this)
    rw [← SetLike.mem_coe, ← hF_line y (x + y) hy_ne_xy] at hw'_line1
    rw [← SetLike.mem_coe, ← hF0, ← hF_line 0 x hx.symm] at hw'_line2
    obtain ⟨p₁, hp₁, hFp₁⟩ := hw'_line1
    obtain ⟨p₂, hp₂, hFp₂⟩ := hw'_line2
    have hp_eq : p₁ = p₂ := hF_inj (hFp₁.trans hFp₂.symm)
    obtain ⟨t₁, ht₁⟩ := (mem_line_iff y (x + y) p₁).mp hp₁
    obtain ⟨t₂, ht₂⟩ := (mem_line_iff 0 x p₂).mp hp₂
    have hyt : y = (t₂ - t₁) • x := by
      have h1 : (1 - t₁) • y + t₁ • (x + y) = t₂ • x := by
        rw [ht₁, hp_eq, ← ht₂, smul_zero, zero_add]
      have h2 : y + t₁ • x = t₂ • x := by
        calc y + t₁ • x = ((1 - t₁) + t₁) • y + t₁ • x := by simp
          _ = (1 - t₁) • y + t₁ • (x + y) := by rw [add_smul, smul_add]; abel
          _ = t₂ • x := h1
      have h3 : y = t₂ • x - t₁ • x := eq_sub_of_add_eq h2
      rwa [← sub_smul] at h3
    exact hy (Submodule.mem_span_singleton.mpr ⟨t₂ - t₁, hyt.symm⟩)
  -- Show a = 1 symmetrically using disjointness of line[ℝ, 0, y] and line[ℝ, x, x + y]
  have ha : a = 1 := by
    by_contra ha1
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    let r : ℝ := (1 - a)⁻¹
    let w' : V := (1 - r) • F x + r • F (x + y)
    have hw'_line1 : w' ∈ line[ℝ, F x, F (x + y)] := (mem_line_iff _ _ _).mpr ⟨r, rfl⟩
    have hw'_eq : w' = (r * b) • F y := by
      dsimp only [w']
      rw [← hdecomp, smul_add, smul_smul, smul_smul]
      have hcoef : (1 - r) + r * a = 0 := by
        dsimp only [r]
        field_simp [h1a]
        ring
      calc (1 - r) • F x + ((r * a) • F x + (r * b) • F y)
          = ((1 - r) + r * a) • F x + (r * b) • F y := by rw [add_smul]; abel
        _ = (r * b) • F y := by rw [hcoef, zero_smul, zero_add]
    have hw'_line2 : w' ∈ line[ℝ, (0 : V), F y] := by
      rw [← SetLike.mem_coe, line_zero_eq_span]
      exact Submodule.mem_span_singleton.mpr ⟨r * b, hw'_eq.symm⟩
    have hx_ne_xy : x ≠ x + y := fun h => hy0 (by
      have : x + y - x = x - x := congr_arg (· - x) h.symm
      simpa using this)
    rw [← SetLike.mem_coe, ← hF_line x (x + y) hx_ne_xy] at hw'_line1
    rw [← SetLike.mem_coe, ← hF0, ← hF_line 0 y hy0.symm] at hw'_line2
    obtain ⟨p₁, hp₁, hFp₁⟩ := hw'_line1
    obtain ⟨p₂, hp₂, hFp₂⟩ := hw'_line2
    have hp_eq : p₁ = p₂ := hF_inj (hFp₁.trans hFp₂.symm)
    obtain ⟨t₁, ht₁⟩ := (mem_line_iff x (x + y) p₁).mp hp₁
    obtain ⟨t₂, ht₂⟩ := (mem_line_iff 0 y p₂).mp hp₂
    have hxt : x = (t₂ - t₁) • y := by
      have h1 : (1 - t₁) • x + t₁ • (x + y) = t₂ • y := by
        rw [ht₁, hp_eq, ← ht₂, smul_zero, zero_add]
      have h2 : x + t₁ • y = t₂ • y := by
        calc x + t₁ • y = ((1 - t₁) + t₁) • x + t₁ • y := by simp
          _ = (1 - t₁) • x + t₁ • (x + y) := by rw [add_smul, smul_add]; abel
          _ = t₂ • y := h1
      have h3 : x = t₂ • y - t₁ • y := eq_sub_of_add_eq h2
      rwa [← sub_smul] at h3
    have hcoef0 : t₂ - t₁ ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxt
      exact hx hxt
    have hyx : y = (t₂ - t₁)⁻¹ • x := by
      rw [hxt, smul_smul, inv_mul_cancel₀ hcoef0, one_smul]
    exact hy (Submodule.mem_span_singleton.mpr ⟨(t₂ - t₁)⁻¹, hyx.symm⟩)
  rw [← hdecomp, ha, hb, one_smul, one_smul]

private lemma exists_not_mem_span_singleton [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V) (x : V) :
    ∃ z : V, z ∉ Submodule.span ℝ ({x} : Set V) := by
  have hlt : Module.finrank ℝ (Submodule.span ℝ ({x} : Set V)) < Module.finrank ℝ V := by
    have hle : Module.finrank ℝ (Submodule.span ℝ ({x} : Set V)) ≤ 1 := by
      simpa using finrank_span_le_card ({x} : Set V)
    omega
  have hne : Submodule.span ℝ ({x} : Set V) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  by_contra hall
  push Not at hall
  apply hne
  ext z
  simp [hall z]

private lemma map_add_all [FiniteDimensional ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    {F : V → V} (hF0 : F 0 = 0) (hF_inj : Function.Injective F)
    (hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V))
    (x y : V) :
    F (x + y) = F x + F y := by
  by_cases hx : x = 0
  · subst hx; simp [hF0]
  by_cases hy : y = 0
  · subst hy; simp [hF0]
  by_cases hdep : y ∈ Submodule.span ℝ ({x} : Set V)
  · obtain ⟨z, hz⟩ := exists_not_mem_span_singleton hdim x
    have hFxz : F (x + z) = F x + F z := map_add_of_not_mem_span hF0 hF_inj hF_line hx hz
    have hxz_not_y : x + z ∉ Submodule.span ℝ ({y} : Set V) := by
      intro hmem
      have hsub : Submodule.span ℝ ({y} : Set V) ≤ Submodule.span ℝ ({x} : Set V) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hdep)
      have hxz_in : x + z ∈ Submodule.span ℝ ({x} : Set V) := hsub hmem
      have hz_in : z ∈ Submodule.span ℝ ({x} : Set V) := by
        have := Submodule.sub_mem _ hxz_in (Submodule.subset_span (Set.mem_singleton x))
        simpa using this
      exact hz hz_in
    have hF_y_xz : F (y + (x + z)) = F y + F (x + z) :=
      map_add_of_not_mem_span hF0 hF_inj hF_line hy hxz_not_y
    have hsum_eq : y + (x + z) = (x + y) + z := by abel
    rw [hsum_eq, hFxz] at hF_y_xz
    by_cases hxy0 : x + y = 0
    · rw [hxy0, zero_add] at hF_y_xz
      rw [hxy0, hF0]
      have : F y + F x + F z = 0 + F z := by
        calc F y + F x + F z = F y + (F x + F z) := by abel
          _ = F z := hF_y_xz.symm
          _ = 0 + F z := by rw [zero_add]
      have h0 : F y + F x = 0 := add_right_cancel this
      rw [add_comm] at h0
      exact h0.symm
    · have hz_not_xy : z ∉ Submodule.span ℝ ({x + y} : Set V) := by
        intro hmem
        have hxy_in : x + y ∈ Submodule.span ℝ ({x} : Set V) :=
          Submodule.add_mem _ (Submodule.subset_span (Set.mem_singleton x)) hdep
        have hsub : Submodule.span ℝ ({x + y} : Set V) ≤ Submodule.span ℝ ({x} : Set V) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxy_in)
        exact hz (hsub hmem)
      have hF_xy_z : F ((x + y) + z) = F (x + y) + F z :=
        map_add_of_not_mem_span hF0 hF_inj hF_line hxy0 hz_not_xy
      have : F (x + y) + F z = (F x + F y) + F z := by
        calc F (x + y) + F z = F ((x + y) + z) := hF_xy_z.symm
          _ = F y + (F x + F z) := hF_y_xz
          _ = (F x + F y) + F z := by abel
      exact add_right_cancel this
  · exact map_add_of_not_mem_span hF0 hF_inj hF_line hx hdep

private lemma map_smul_all [FiniteDimensional ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    {F : V → V} (hF0 : F 0 = 0) (hF_inj : Function.Injective F)
    (hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V))
    (hadd : ∀ x y : V, F (x + y) = F x + F y) :
    ∀ (t : ℝ) (x : V), F (t • x) = t • F x := by
  have hex_scalar : ∀ (x : V), x ≠ 0 → ∀ t : ℝ, ∃ c : ℝ, F (t • x) = c • F x := by
    intro x hx t
    have hmem : F (t • x) ∈ Submodule.span ℝ ({F x} : Set V) := by
      have hline : F '' (line[ℝ, (0 : V), x] : Set V) = (line[ℝ, (0 : V), F x] : Set V) := by
        have h := hF_line 0 x hx.symm
        rwa [hF0] at h
      rw [← SetLike.mem_coe, ← line_zero_eq_span (F x), ← hline]
      refine ⟨t • x, ?_, rfl⟩
      rw [line_zero_eq_span]
      exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  -- Pick a nonzero reference vector e₀
  obtain ⟨e₀, he₀_not⟩ := exists_not_mem_span_singleton hdim (0 : V)
  have he₀ : e₀ ≠ 0 := fun h => he₀_not (by rw [h]; exact Submodule.zero_mem _)
  have hFe₀ : F e₀ ≠ 0 := fun h => he₀ (hF_inj (h.trans hF0.symm))
  -- Define σ(t) via F(t • e₀) = σ(t) • F(e₀)
  choose σ hσ using hex_scalar e₀ he₀
  -- Show F(t • x) = σ(t) • F(x) for x ∉ span{e₀}
  have hsmul_indep : ∀ {x y : V}, x ≠ 0 → y ∉ Submodule.span ℝ ({x} : Set V) →
      ∀ (t c₁ c₂ : ℝ), F (t • x) = c₁ • F x → F (t • y) = c₂ • F y → c₁ = c₂ := by
    intro x y hx hy t c₁ c₂ h₁ h₂
    have hxy0 : x + y ≠ 0 := fun h => hy (by
      have hyx : y = (-1 : ℝ) • x := by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h
      exact Submodule.mem_span_singleton.mpr ⟨-1, hyx.symm⟩)
    obtain ⟨c₃, h₃⟩ := hex_scalar (x + y) hxy0 t
    have heq : (c₁ - c₃) • F x + (c₂ - c₃) • F y = 0 := by
      have hstep : c₁ • F x + c₂ • F y = c₃ • F x + c₃ • F y := by
        calc c₁ • F x + c₂ • F y = F (t • x) + F (t • y) := by rw [h₁, h₂]
          _ = F (t • x + t • y) := (hadd _ _).symm
          _ = F (t • (x + y)) := by rw [smul_add]
          _ = c₃ • F (x + y) := h₃
          _ = c₃ • (F x + F y) := by rw [hadd]
          _ = c₃ • F x + c₃ • F y := smul_add _ _ _
      calc (c₁ - c₃) • F x + (c₂ - c₃) • F y
          = (c₁ • F x + c₂ • F y) - (c₃ • F x + c₃ • F y) := by rw [sub_smul, sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hstep
    obtain ⟨hFx, hFy, _⟩ := image_span_pair hF0 hF_inj hF_line hx hy
    have hc₂ : c₂ - c₃ = 0 := by
      by_contra hne
      have hFy_in : F y ∈ Submodule.span ℝ ({F x} : Set V) := by
        refine Submodule.mem_span_singleton.mpr ⟨-((c₂ - c₃)⁻¹ * (c₁ - c₃)), ?_⟩
        have hsub : (c₂ - c₃) • F y = -((c₁ - c₃) • F x) := eq_neg_of_add_eq_zero_right heq
        have hmul := congr_arg ((c₂ - c₃)⁻¹ • ·) hsub
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at hmul
        rw [neg_smul]
        exact hmul.symm
      exact hFy hFy_in
    have hc₁ : c₁ - c₃ = 0 := by
      rw [hc₂, zero_smul, add_zero] at heq
      exact (smul_eq_zero.mp heq).resolve_right hFx
    linarith
  have hsmul_all : ∀ (t : ℝ) (x : V), F (t • x) = σ t • F x := by
    intro t x
    by_cases hx0 : x = 0
    · subst hx0; simp [hF0]
    by_cases hx_dep : x ∈ Submodule.span ℝ ({e₀} : Set V)
    · obtain ⟨z, hz⟩ := exists_not_mem_span_singleton hdim e₀
      obtain ⟨cz, hcz⟩ := hex_scalar z (fun h => hz (h ▸ Submodule.zero_mem _)) t
      have hσ_cz : σ t = cz := hsmul_indep he₀ hz t (σ t) cz (hσ t) hcz
      have hz_not_x : z ∉ Submodule.span ℝ ({x} : Set V) := by
        intro hmem
        have hsub : Submodule.span ℝ ({x} : Set V) ≤ Submodule.span ℝ ({e₀} : Set V) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_dep)
        exact hz (hsub hmem)
      obtain ⟨cx, hcx⟩ := hex_scalar x hx0 t
      have hcx_cz : cx = cz := hsmul_indep hx0 hz_not_x t cx cz hcx hcz
      rw [hcx, hcx_cz, hσ_cz]
    · obtain ⟨cx, hcx⟩ := hex_scalar x hx0 t
      have hσ_cx : σ t = cx := hsmul_indep he₀ hx_dep t (σ t) cx (hσ t) hcx
      rw [hcx, hσ_cx]
  -- σ is a ring endomorphism of ℝ, hence σ = id by Real.ringHom_apply
  have hcancel : ∀ a b : ℝ, a • F e₀ = b • F e₀ → a = b := fun a b h =>
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hFe₀)
  let σHom : ℝ →+* ℝ :=
    { toFun := σ
      map_one' := hcancel _ _ (by rw [← hσ 1, one_smul, one_smul])
      map_mul' := fun s t => hcancel _ _ (by
        rw [← hσ (s * t), mul_smul, hsmul_all s (t • e₀), hσ t, smul_smul])
      map_zero' := hcancel _ _ (by rw [← hσ 0, zero_smul, hF0, zero_smul])
      map_add' := fun s t => hcancel _ _ (by
        rw [← hσ (s + t), add_smul, hadd, hσ s, hσ t, add_smul]) }
  intro t x
  rw [hsmul_all t x]
  have hσt : σ t = t := Real.ringHom_apply σHom t
  rw [hσt]

end Helpers

/-- **Fundamental Theorem of Affine Geometry** (general finite-dimensional real vector space form
of Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma C.9,
`appendix-L-characterization.tex`, lines 301–308):

Let `V` be a finite-dimensional real vector space with `2 ≤ Module.finrank ℝ V`. If `G : V → V` is
injective and maps every straight line onto a straight line, then `G` agrees with an affine
equivalence `A : V ≃ᵃ[ℝ] V`. -/
theorem exists_affineEquiv_of_injective_image_line
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V)
    {G : V → V} (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : V, x ≠ y → ∃ a b : V, a ≠ b ∧
      G '' (line[ℝ, x, y] : Set V) = (line[ℝ, a, b] : Set V)) :
    ∃ A : V ≃ᵃ[ℝ] V, ∀ x : V, G x = A x := by
  let F : V → V := fun x => G x - G 0
  have hF0 : F 0 = 0 := sub_self (G 0)
  have hF_inj : Function.Injective F := fun x y h => hG_inj (sub_left_inj.mp h)
  have hF_line : ∀ x y : V, x ≠ y → F '' (line[ℝ, x, y] : Set V) = (line[ℝ, F x, F y] : Set V) := by
    intro x y hxy
    have hGxy := image_line_eq_line_image hG_inj hG_line hxy
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hGz : G z ∈ line[ℝ, G x, G y] := by
        rw [← SetLike.mem_coe, ← hGxy]
        exact ⟨z, hz, rfl⟩
      obtain ⟨r, hr⟩ := (mem_line_iff (G x) (G y) (G z)).mp hGz
      rw [SetLike.mem_coe, mem_line_iff]
      refine ⟨r, ?_⟩
      dsimp only [F]
      calc (1 - r) • (G x - G 0) + r • (G y - G 0)
          = ((1 - r) • G x + r • G y) - ((1 - r) + r) • G 0 := by
            rw [smul_sub, smul_sub, add_smul]; abel
        _ = G z - G 0 := by rw [hr]; simp
    · intro hz'
      obtain ⟨r, hr⟩ := (mem_line_iff (F x) (F y) z').mp hz'
      have hmem : z' + G 0 ∈ line[ℝ, G x, G y] := by
        rw [mem_line_iff]
        refine ⟨r, ?_⟩
        rw [← hr]
        dsimp only [F]
        calc (1 - r) • G x + r • G y
            = ((1 - r) • (G x - G 0) + r • (G y - G 0)) + ((1 - r) + r) • G 0 := by
              rw [smul_sub, smul_sub, add_smul]; abel
          _ = ((1 - r) • (G x - G 0) + r • (G y - G 0)) + G 0 := by simp
      rw [← SetLike.mem_coe, ← hGxy] at hmem
      obtain ⟨z, hz, hGz⟩ := hmem
      refine ⟨z, hz, ?_⟩
      dsimp only [F]
      rw [hGz, add_sub_cancel_right]
  have hadd := map_add_all hdim hF0 hF_inj hF_line
  have hsmul := map_smul_all hdim hF0 hF_inj hF_line hadd
  let L : V →ₗ[ℝ] V :=
    { toFun := F
      map_add' := hadd
      map_smul' := hsmul }
  have hL_bij : Function.Bijective L :=
    ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective L hL_bij
  refine ⟨e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V (G 0)), fun x => ?_⟩
  change G x = G 0 + F x
  dsimp only [F]
  abel

/-- **Lemma C.9** (`AffineEquiv` form; Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 301–308):

For `m ≥ 2`, an injective map `G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` that maps
every straight line onto a straight line agrees with an `AffineEquiv`. -/
theorem exists_affineEquiv_euclidean_of_injective_image_line
    {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : EuclideanSpace ℝ (Fin m), x ≠ y →
      ∃ a b : EuclideanSpace ℝ (Fin m), a ≠ b ∧
        G '' (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin m))) =
          (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ A : EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x, G x = A x := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  exact exists_affineEquiv_of_injective_image_line hdim hG_inj hG_line

/-- **Lemma C.9** (matrix form; Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 301–308):

For `m ≥ 2`, an injective map `G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` that maps
every straight line onto a straight line has the form `G(x) = G(0) + B x` for an invertible
`m × m` real matrix `B` (`IsUnit B.det`). -/
theorem exists_isUnit_matrix_of_injective_image_line
    {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG_inj : Function.Injective G)
    (hG_line : ∀ x y : EuclideanSpace ℝ (Fin m), x ≠ y →
      ∃ a b : EuclideanSpace ℝ (Fin m), a ≠ b ∧
        G '' (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin m))) =
          (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, IsUnit B.det ∧
      ∀ x : EuclideanSpace ℝ (Fin m),
        G x = G 0 + (EuclideanSpace.equiv (Fin m) ℝ).symm
          (B.mulVec (EuclideanSpace.equiv (Fin m) ℝ x)) := by
  obtain ⟨A, hA⟩ := exists_affineEquiv_euclidean_of_injective_image_line hm hG_inj hG_line
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    e.toLinearEquiv.symm.trans (A.linear.trans e.toLinearEquiv)
  let B : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  let Binv : Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toMatrix' (L.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  have hmul : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).comp
        (L.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdet : IsUnit B.det := by
    refine isUnit_iff_exists_inv.mpr ⟨Binv.det, ?_⟩
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  refine ⟨B, hdet, fun x => ?_⟩
  have hAx : A x = A 0 + A.linear x := by
    have := A.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using this
  have hL : B.mulVec (e x) = e (A.linear x) := by
    dsimp only [B]
    rw [LinearMap.toMatrix'_mulVec]
    simp [L, e]
  rw [hA x, hA 0, hAx, hL, e.symm_apply_apply]

end AnalysisBase.Convex
