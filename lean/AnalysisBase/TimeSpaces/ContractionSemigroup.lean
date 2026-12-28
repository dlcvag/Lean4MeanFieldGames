/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.TimeSpaces.Semigroup

/-!
# Contraction semigroups and differential properties of their generators

This module defines strongly continuous (`C₀`) semigroups, contraction semigroups, and their
infinitesimal generators on real normed spaces, and proves the fundamental differential properties
of contraction semigroups following Lawrence C. Evans, *Partial Differential Equations*, 2nd ed.
(`evansPartialDifferentialEquations2010`), Section 7.4.1, printed pp. 434–436:

* `AnalysisBase.TimeSpaces.IsC0Semigroup`: a family `S : ℝ → X →L[ℝ] X` satisfying `S 0 = id`,
  `S (t + s) = (S t).comp (S s)` for `t, s ≥ 0`, and continuity of `t ↦ S t u` on `[0, ∞)` for
  every `u : X` (§7.4.1, Definition (i) and (4)–(6), pp. 434–435).
* `AnalysisBase.TimeSpaces.IsContractionSemigroup`: a `C₀` semigroup satisfying `‖S t‖ ≤ 1` for
  all `t ≥ 0` (§7.4.1, Definition (ii) and (7), p. 435).
* `AnalysisBase.TimeSpaces.semigroupGenerator`: the infinitesimal generator `A : X →ₗ.[ℝ] X` as a
  Mathlib `LinearPMap` with domain `{u | ∃ v, Tendsto (fun t => t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 v)}`
  (§7.4.1, Definitions (8)–(9), p. 435), characterized via its graph in
  `AnalysisBase.TimeSpaces.mem_semigroupGenerator_graph_iff`.
* `AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties`: **Section 7.4, Theorem 1**
  (printed p. 435): for `u ∈ D(A)`, `S t u ∈ D(A)` and `A (S t u) = S t (A u)` for every `t ≥ 0`,
  and `s ↦ S s u` is two-sided differentiable at every `t > 0` with derivative `A (S t u)`.
-/

open Filter Set Topology

namespace AnalysisBase.TimeSpaces

/-- Graph characterization of `semigroupGenerator` (Evans, `evansPartialDifferentialEquations2010`,
§7.4.1, Definitions (8)–(9), printed p. 435): a pair `(u, v) ∈ X × X` belongs to the graph of
`semigroupGenerator S` (that is, `u ∈ D(A)` and `A u = v`) if and only if
`t⁻¹ • (S t u - u) → v` as `t → 0⁺`. -/
theorem mem_semigroupGenerator_graph_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ → X →L[ℝ] X) (u v : X) :
    (u, v) ∈ (semigroupGenerator S).graph ↔
      Tendsto (fun t : ℝ => t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 v) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, rfl⟩
    exact y.2.choose_spec
  · intro hv
    have hu : u ∈ (semigroupGenerator S).domain := ⟨v, hv⟩
    exact ⟨⟨u, hu⟩, rfl, tendsto_nhds_unique hu.choose_spec hv⟩

section Helpers

private lemma semigroup_comm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : ℝ → X →L[ℝ] X} (hS : IsC0Semigroup S) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (u : X) :
    S t (S s u) = S s (S t u) := by
  have h1 := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add ht hs)
  have h2 := congr_arg (fun T : X →L[ℝ] X => T u) (hS.map_add hs ht)
  dsimp at h1 h2
  rw [← h1, add_comm, h2]

private lemma norm_apply_le_of_contraction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : ℝ → X →L[ℝ] X} (hS : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) (u : X) :
    ‖S t u‖ ≤ ‖u‖ :=
  ((S t).le_opNorm u).trans <|
    (mul_le_mul_of_nonneg_right (hS.norm_le_one ht) (norm_nonneg u)).trans (one_mul ‖u‖).le

end Helpers

/-- **Differential properties of contraction semigroups** (Evans,
`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 1, printed p. 435). Let `S` be a
contraction semigroup on `X` with generator `A = semigroupGenerator S`, and let `u ∈ D(A)`. Then:
1. For every `t ≥ 0`, `S t u ∈ D(A)` and `A (S t u) = S t (A u)` (assertions (i) and (ii)).
2. For every `t > 0`, `s ↦ S s u` is two-sided differentiable at `t` with derivative `A (S t u)`
   (assertions (iii) and (iv)).

Where Lean differs from the source: assertions (iii) and (iv) are combined using Mathlib's
`HasDerivAt (fun s => S s u) (A ⟨S t u, ht⟩) t`, which asserts both differentiability at `t > 0`
and the value of the derivative without relying on `deriv`'s junk value `0`. Completeness of `X` is
not used in the proof and is omitted, strictly generalizing the Banach-space statement. -/
theorem contractionSemigroup_differential_properties {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : ℝ → X →L[ℝ] X} (hS : IsContractionSemigroup S)
    (u : (semigroupGenerator S).domain) :
    (∀ t : ℝ, 0 ≤ t →
      ∃ ht : S t (u : X) ∈ (semigroupGenerator S).domain,
        semigroupGenerator S ⟨S t (u : X), ht⟩ = S t (semigroupGenerator S u)) ∧
    (∀ t : ℝ, 0 < t →
      ∃ ht : S t (u : X) ∈ (semigroupGenerator S).domain,
        HasDerivAt (fun s => S s (u : X)) (semigroupGenerator S ⟨S t (u : X), ht⟩) t) := by
  have hu : Tendsto (fun h : ℝ => h⁻¹ • (S h (u : X) - (u : X))) (𝓝[>] 0)
      (𝓝 (semigroupGenerator S u)) :=
    (mem_semigroupGenerator_graph_iff S (u : X) (semigroupGenerator S u)).mp
      ((semigroupGenerator S).mem_graph u)
  have hpart1 : ∀ t : ℝ, 0 ≤ t →
      ∃ ht : S t (u : X) ∈ (semigroupGenerator S).domain,
        semigroupGenerator S ⟨S t (u : X), ht⟩ = S t (semigroupGenerator S u) := by
    intro t ht
    have hlim : Tendsto (fun h : ℝ => h⁻¹ • (S h (S t (u : X)) - S t (u : X))) (𝓝[>] 0)
        (𝓝 (S t (semigroupGenerator S u))) := by
      refine (((S t).continuous.tendsto (semigroupGenerator S u)).comp hu).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp
      rw [map_smul, map_sub, semigroup_comm_apply hS.toIsC0Semigroup ht hh.le (u : X)]
    have hgr := (mem_semigroupGenerator_graph_iff S (S t (u : X))
      (S t (semigroupGenerator S u))).mpr hlim
    rcases (LinearPMap.mem_graph_iff (semigroupGenerator S)).mp hgr with ⟨y, hy1, hy2⟩
    dsimp at hy1 hy2
    refine ⟨hy1 ▸ y.2, ?_⟩
    have hy_eq : (⟨S t (u : X), hy1 ▸ y.2⟩ : (semigroupGenerator S).domain) = y :=
      Subtype.ext hy1.symm
    rwa [hy_eq]
  refine ⟨hpart1, ?_⟩
  intro t ht
  obtain ⟨ht_dom, hA_eq⟩ := hpart1 t ht.le
  refine ⟨ht_dom, ?_⟩
  rw [hA_eq, hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · -- Left-hand derivative at `t > 0`
    have hcont_sub : Continuous (fun s : ℝ => t - s) := by fun_prop
    have hsub_zero : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 0) := by
      simpa [sub_self] using (hcont_sub.tendsto t).mono_left nhdsWithin_le_nhds
    have hsub_pos : ∀ᶠ s in 𝓝[<] t, (fun s : ℝ => t - s) s ∈ Ioi (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun s (hs : s < t) => sub_pos.mpr hs
    have hsub_tendsto : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_zero, hsub_pos⟩
    have hdiff_tendsto :
        Tendsto (fun s : ℝ =>
            (t - s)⁻¹ • (S (t - s) (u : X) - (u : X)) - semigroupGenerator S u)
          (𝓝[<] t) (𝓝 0) := by
      simpa using (hu.comp hsub_tendsto).sub_const (semigroupGenerator S u)
    have hcont_Au : Tendsto (fun s : ℝ => S s (semigroupGenerator S u) -
        S t (semigroupGenerator S u)) (𝓝[<] t) (𝓝 0) := by
      have h_at : ContinuousAt (fun s : ℝ => S s (semigroupGenerator S u)) t :=
        (hS.strong_continuous (semigroupGenerator S u)).continuousAt (Ici_mem_nhds ht)
      simpa using (h_at.tendsto.mono_left nhdsWithin_le_nhds).sub_const
        (S t (semigroupGenerator S u))
    have hnorm_zero :
        Tendsto (fun s : ℝ =>
            ‖slope (fun τ => S τ (u : X)) t s - S t (semigroupGenerator S u)‖)
          (𝓝[<] t) (𝓝 0) := by
      have h_mem : Ioo 0 t ∈ 𝓝[<] t := by
        rw [← Ioi_inter_Iio, inter_comm]
        exact inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds ht)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (((tendsto_norm_zero.comp hdiff_tendsto).add
          (tendsto_norm_zero.comp hcont_Au)).trans (by simp))
      filter_upwards [h_mem] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hts0 : 0 ≤ t - s := (sub_pos.mpr hs.2).le
      have hSt : S t (u : X) = S s (S (t - s) (u : X)) := by
        have hadd := congr_arg (fun T : X →L[ℝ] X => T (u : X)) (hS.map_add hs0 hts0)
        dsimp at hadd
        rwa [add_sub_cancel] at hadd
      have hslope_eq : slope (fun τ => S τ (u : X)) t s =
          S s ((t - s)⁻¹ • (S (t - s) (u : X) - (u : X))) := by
        rw [slope_def_module, hSt]
        have hneg : (s - t)⁻¹ • (S s (u : X) - S s (S (t - s) (u : X))) =
            (t - s)⁻¹ • (S s (S (t - s) (u : X)) - S s (u : X)) := by
          rw [← neg_sub t s, inv_neg, neg_smul, ← smul_neg, neg_sub]
        rw [hneg, map_smul, map_sub]
      rw [hslope_eq]
      have hdecomp :
          S s ((t - s)⁻¹ • (S (t - s) (u : X) - (u : X))) - S t (semigroupGenerator S u) =
            S s ((t - s)⁻¹ • (S (t - s) (u : X) - (u : X)) - semigroupGenerator S u) +
              (S s (semigroupGenerator S u) - S t (semigroupGenerator S u)) := by
        rw [map_sub, sub_add_sub_cancel]
      rw [hdecomp]
      exact (norm_add_le _ _).trans <| add_le_add
        (norm_apply_le_of_contraction hS hs0 _) le_rfl
    have hzero := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
    simpa using hzero.add_const (S t (semigroupGenerator S u))
  · -- Right-hand derivative at `t > 0`
    have hcont_sub : Continuous (fun s : ℝ => s - t) := by fun_prop
    have hsub_zero : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝 0) := by
      simpa [sub_self] using (hcont_sub.tendsto t).mono_left nhdsWithin_le_nhds
    have hsub_pos : ∀ᶠ s in 𝓝[>] t, (fun s : ℝ => s - t) s ∈ Ioi (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun s (hs : t < s) => sub_pos.mpr hs
    have hsub_tendsto : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_zero, hsub_pos⟩
    refine (((S t).continuous.tendsto (semigroupGenerator S u)).comp
      (hu.comp hsub_tendsto)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    dsimp [slope_def_module]
    have hts0 : 0 ≤ s - t := (sub_pos.mpr hs).le
    have hSs : S s (u : X) = S t (S (s - t) (u : X)) := by
      have hadd := congr_arg (fun T : X →L[ℝ] X => T (u : X)) (hS.map_add ht.le hts0)
      dsimp at hadd
      rwa [add_sub_cancel] at hadd
    rw [hSs, map_smul, map_sub]

end AnalysisBase.TimeSpaces
