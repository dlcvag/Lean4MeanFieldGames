/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FixedPoints.Schauder

/-!
# Schaefer's Fixed Point Theorem

This module proves Schaefer's fixed-point theorem and its closed-convex-subset companion from
Evans, *Partial Differential Equations* (2nd ed., 2010), Section 9.2.2, Theorem 4 (printed
pp. 539–540):

* `AnalysisBase.FixedPoints.isCompact_closure_image_of_isBounded_iff_subseq`: on any normed space
  `X`, sending bounded sets to sets with compact closure in `X` is equivalent to Evans's sequential
  definition of a compact nonlinear map (every bounded sequence has a subsequence whose image under
  `A` converges in `X`).
* `AnalysisBase.FixedPoints.schaefer_fixed_point_convex` (`Schaefer-Fixed-Point-Convex`, printed
  p. 540): Schaefer's fixed-point theorem on a closed convex subset `K ⊆ X` containing `0`.
* `AnalysisBase.FixedPoints.schaefer_fixed_point` (`Schaefer-Fixed-Point`, Theorem 4, printed
  p. 539): Schaefer's fixed-point theorem on a real Banach space `X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Metric Topology

namespace AnalysisBase.FixedPoints

/-- Equivalence between topological and sequential compactness for a (possibly nonlinear) map
`A : X → X` on a normed space `X` (Evans, *Partial Differential Equations*, 2nd ed., Section 9.2.2,
Definition, p. 539): every bounded set has relatively compact image in `X` if and only if for every
bounded sequence `u : ℕ → X`, `A ∘ u` admits a convergent subsequence in `X`. -/
theorem isCompact_closure_image_of_isBounded_iff_subseq {X : Type*}
    [NormedAddCommGroup X] {A : X → X} :
    (∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s))) ↔
      ∀ u : ℕ → X, Bornology.IsBounded (Set.range u) →
        ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun k => A (u (φ k))) Filter.atTop (nhds x) := by
  constructor
  · intro hA u hu
    have hcpt : IsCompact (closure (A '' Set.range u)) := hA (Set.range u) hu
    have hmem : ∀ k : ℕ, A (u k) ∈ closure (A '' Set.range u) :=
      fun k => subset_closure ⟨u k, ⟨k, rfl⟩, rfl⟩
    obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ := hcpt.isSeqCompact hmem
    exact ⟨x, φ, hφ_mono, hφ_lim⟩
  · intro hseq s hs
    rw [isCompact_iff_isSeqCompact]
    intro y hy
    have hex_approx : ∀ k : ℕ, ∃ v ∈ s, ‖y k - A v‖ < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨w, ⟨v, hvs, rfl⟩, hyw⟩ := Metric.mem_closure_iff.mp (hy k) (1 / ((k : ℝ) + 1)) hpos
      exact ⟨v, hvs, by simpa [dist_eq_norm] using hyw⟩
    choose u hu_mem hu_dist using hex_approx
    have hu_bdd : Bornology.IsBounded (Set.range u) :=
      hs.subset (by rintro _ ⟨k, rfl⟩; exact hu_mem k)
    obtain ⟨x, φ, hφ_mono, hφ_lim⟩ := hseq u hu_bdd
    have h_inv_tendsto :
        Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      have h_nat : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_nat
    have hdiff_lim : Tendsto (fun k => y (φ k) - A (u (φ k))) atTop (𝓝 (0 : X)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h_inv_tendsto
      simpa using (hu_dist (φ k)).le
    have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 x) := by
      have hsum : Tendsto (fun k => (y (φ k) - A (u (φ k))) + A (u (φ k))) atTop (𝓝 (0 + x)) :=
        hdiff_lim.add hφ_lim
      simpa [Function.comp_def] using hsum
    have hx_mem : x ∈ closure (A '' s) :=
      isClosed_closure.mem_of_tendsto hy_lim (Filter.Eventually.of_forall (fun k => hy (φ k)))
    exact ⟨x, hx_mem, φ, hφ_mono, hy_lim⟩

/-- **Schaefer's Fixed Point Theorem on Closed Convex Sets** (`Schaefer-Fixed-Point-Convex`, Evans,
*Partial Differential Equations*, 2nd ed., Section 9.2.2, "A fixed point theorem for convex sets",
p. 540): let `X` be a real Banach space and `K ⊆ X` be a closed convex subset with `0 ∈ K`. If
`A : X → X` is continuous on `K`, maps `K` into `K`, maps bounded subsets of `K` to relatively
compact subsets of `X`, and has bounded homotopy set `{u ∈ K | ∃ t ∈ [0, 1], u = t • A u}`, then
`A` has a fixed point in `K`.

Where this differs from the source's wording:
1. `(hK_closed : IsClosed K)` is stated explicitly: when compactness of `A` means precompactness in
   `X` (Definition, p. 539), `K` must be closed in `X` (`K = [0, 1) ⊆ ℝ` with `A u = (u + 1) / 2`
   satisfies all other hypotheses and has no fixed point in `K`).
2. Compactness of `A` on `K` is written
   `∀ s : Set X, s ⊆ K → Bornology.IsBounded s → IsCompact (closure (A '' s))`
   using Mathlib's `Bornology.IsBounded` and `IsCompact` without introducing a custom predicate. -/
theorem schaefer_fixed_point_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_zero : (0 : X) ∈ K) {A : X → X} (hA_cont : ContinuousOn A K)
    (hA_maps : Set.MapsTo A K K)
    (hA_compact : ∀ s : Set X, s ⊆ K → Bornology.IsBounded s → IsCompact (closure (A '' s)))
    (h_bdd : Bornology.IsBounded {u ∈ K | ∃ t ∈ Set.Icc (0 : ℝ) 1, u = t • A u}) :
    ∃ u ∈ K, A u = u := by
  obtain ⟨R, hR⟩ := h_bdd.exists_norm_le
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have h_strict : ∀ u ∈ K, (∃ t ∈ Set.Icc (0 : ℝ) 1, u = t • A u) → ‖u‖ < M := by
    intro u huK hhom
    have hu_le : ‖u‖ ≤ R := hR u ⟨huK, hhom⟩
    have hR_le : R ≤ max R 0 := le_max_left R 0
    dsimp [M]
    linarith
  let clamp : X → X := fun y => (M / max M ‖y‖) • y
  have hmax_pos : ∀ y : X, 0 < max M ‖y‖ :=
    fun y => lt_of_lt_of_le hM_pos (le_max_left M ‖y‖)
  have hclamp_cont : Continuous clamp := by
    have hden : Continuous (fun y : X => max M ‖y‖) := continuous_const.max continuous_norm
    have hcoef : Continuous (fun y : X => M / max M ‖y‖) :=
      show Continuous ((fun _ : X => M) / (fun y => max M ‖y‖)) from
        continuous_const.div hden (fun y => ne_of_gt (hmax_pos y))
    exact hcoef.smul continuous_id
  have hclamp_norm : ∀ y : X, ‖clamp y‖ ≤ M := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM_pos.le (hmax_pos y).le),
      div_mul_eq_mul_div, div_le_iff₀ (hmax_pos y)]
    exact mul_le_mul_of_nonneg_left (le_max_right M ‖y‖) hM_pos.le
  have hclamp_mem_K : ∀ y ∈ K, clamp y ∈ K := by
    intro y hy
    let θ : ℝ := M / max M ‖y‖
    have hθ0 : 0 ≤ θ := div_nonneg hM_pos.le (hmax_pos y).le
    have hθ1 : θ ≤ 1 := (div_le_one (hmax_pos y)).mpr (le_max_left M ‖y‖)
    simpa [clamp, θ] using hK_convex hy hK_zero hθ0 (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
  let Atilde : X → X := fun u => clamp (A u)
  have hAtilde_cont : ContinuousOn Atilde K := hclamp_cont.comp_continuousOn hA_cont
  let B : Set X := K ∩ Metric.closedBall (0 : X) M
  have h0B : (0 : X) ∈ B := ⟨hK_zero, Metric.mem_closedBall_self hM_pos.le⟩
  have hB_bdd : Bornology.IsBounded B :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  let S : Set X := Atilde '' B
  have hS_sub_img : S ⊆ clamp '' closure (A '' B) := by
    rintro _ ⟨u, huB, rfl⟩
    exact ⟨A u, subset_closure ⟨u, huB, rfl⟩, rfl⟩
  have hS_tb : TotallyBounded S :=
    (((hA_compact B Set.inter_subset_left hB_bdd).image hclamp_cont).totallyBounded).subset
      hS_sub_img
  let Ktilde : Set X := closure (convexHull ℝ S)
  have hKt_ne : Ktilde.Nonempty :=
    ⟨Atilde 0, subset_closure (subset_convexHull ℝ S ⟨0, h0B, rfl⟩)⟩
  have hKt_compact : IsCompact Ktilde :=
    hS_tb.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hKt_convex : Convex ℝ Ktilde := (convex_convexHull ℝ S).closure
  have hS_sub_B : S ⊆ B := by
    rintro _ ⟨u, huB, rfl⟩
    exact ⟨hclamp_mem_K (A u) (hA_maps huB.1),
      mem_closedBall_zero_iff.mpr (hclamp_norm (A u))⟩
  have hKt_sub_B : Ktilde ⊆ B :=
    closure_minimal (convexHull_min hS_sub_B (hK_convex.inter (convex_closedBall (0 : X) M)))
      (hK_closed.inter Metric.isClosed_closedBall)
  have hAtilde_maps : Set.MapsTo Atilde Ktilde Ktilde := fun u hu =>
    subset_closure (subset_convexHull ℝ S ⟨u, hKt_sub_B hu, rfl⟩)
  have hAtilde_cont_Kt : ContinuousOn Atilde Ktilde :=
    hAtilde_cont.mono (hKt_sub_B.trans Set.inter_subset_left)
  obtain ⟨u, hu_Kt, hu_fix⟩ :=
    schauder_fixed_point hKt_ne hKt_compact hKt_convex hAtilde_cont_Kt hAtilde_maps
  have hu_K : u ∈ K := (hKt_sub_B hu_Kt).1
  have hAu_le : ‖A u‖ ≤ M := by
    by_contra hgt
    push Not at hgt
    have hAu_pos : 0 < ‖A u‖ := hM_pos.trans hgt
    have hmax_eq : max M ‖A u‖ = ‖A u‖ := max_eq_right hgt.le
    let t : ℝ := M / ‖A u‖
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hM_pos.le hAu_pos.le, (div_le_one hAu_pos).mpr hgt.le⟩
    have hu_hom : u = t • A u := by
      simpa [Atilde, clamp, hmax_eq, t] using hu_fix.symm
    have hu_lt : ‖u‖ < M := h_strict u hu_K ⟨t, ht_mem, hu_hom⟩
    have hu_eq_M : ‖u‖ = M := by
      rw [hu_hom, norm_smul, Real.norm_of_nonneg ht_mem.1]
      exact div_mul_cancel₀ M (ne_of_gt hAu_pos)
    linarith
  have hmax_eq : max M ‖A u‖ = M := max_eq_left hAu_le
  have hAtilde_eq : Atilde u = A u := by
    simp [Atilde, clamp, hmax_eq, div_self (ne_of_gt hM_pos)]
  exact ⟨u, hu_K, hAtilde_eq ▸ hu_fix⟩

/-- **Schaefer's Fixed Point Theorem** (`Schaefer-Fixed-Point`, Evans, *Partial Differential
Equations*, 2nd ed., Section 9.2, Theorem 4, p. 539): let `X` be a real Banach space and
`A : X → X` be a continuous map sending bounded subsets of `X` to subsets with compact closure in
`X`. If `{u : X | ∃ t ∈ [0, 1], u = t • A u}` is bounded, then `A` has a fixed point.

Where this differs from the source's wording:
* Nonlinear compactness (Definition, p. 539) is expressed as
  `∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s))`, which is proved equivalent to
  Evans's sequential precompactness condition in `isCompact_closure_image_of_isBounded_iff_subseq`
  (whereas Mathlib's `IsCompactOperator` only inspects a neighborhood of `0` and applies only to
  linear maps). -/
theorem schaefer_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X → X} (hA_cont : Continuous A)
    (hA_compact : ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s)))
    (h_bdd : Bornology.IsBounded {u : X | ∃ t ∈ Set.Icc (0 : ℝ) 1, u = t • A u}) :
    ∃ u : X, A u = u := by
  obtain ⟨u, _, hu⟩ := schaefer_fixed_point_convex isClosed_univ convex_univ (Set.mem_univ 0)
    hA_cont.continuousOn (Set.mapsTo_univ A _) (fun s _ hs => hA_compact s hs)
    (by simpa using h_bdd)
  exact ⟨u, hu⟩

end AnalysisBase.FixedPoints
