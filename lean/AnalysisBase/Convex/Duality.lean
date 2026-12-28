/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Subgradients at Continuity Points and Fenchel–Moreau Biconjugation

This module establishes two foundational results in convex duality on real normed spaces:
1. A convex function on an open convex set is subdifferentiable at every point of continuity
   (`AnalysisBase.Convex.exists_subgradient_of_continuousAt`).
2. Every proper function with closed convex epigraph is the pointwise supremum of its continuous
   affine minorants (`AnalysisBase.Convex.eq_iSup_affine_minorants`).

## Main results

* `AnalysisBase.Convex.exists_subgradient_of_continuousAt`: existence of a continuous linear
  subgradient at a point of continuity of a convex function on an open set.
* `AnalysisBase.Convex.eq_iSup_affine_minorants`: Fenchel–Moreau representation of a function
  with closed convex epigraph and no `⊥` values as the supremum of its continuous affine minorants.
-/

open Filter Topology Set

namespace AnalysisBase.Convex

/-- **Subgradients at points of continuity.** A convex function on an open convex set, continuous at
a point, has a continuous linear subgradient there. -/
theorem exists_subgradient_of_continuousAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f) {x : X} (hx : x ∈ U)
    (hcont : ContinuousAt f x) :
    ∃ φ : StrongDual ℝ X, ∀ y ∈ U, f x + φ (y - x) ≤ f y := by
  let E : Set (X × ℝ) := {p : X × ℝ | p.1 ∈ U ∧ f p.1 ≤ p.2}
  have hE_conv : Convex ℝ E := by
    intro p hp q hq a b ha hb hab
    refine ⟨hf.1 hp.1 hq.1 ha hb hab, ?_⟩
    calc
      f (a • p.1 + b • q.1) ≤ a • f p.1 + b • f q.1 := hf.2 hp.1 hq.1 ha hb hab
      _ = a * f p.1 + b * f q.1 := by simp [smul_eq_mul]
      _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
  have h_int_one : (x, f x + 1) ∈ interior E := by
    rw [mem_interior_iff_mem_nhds]
    have hs : {y : X | y ∈ U ∧ f y ≤ f x + 1 / 2} ∈ 𝓝 x :=
      Filter.inter_mem (hU.mem_nhds hx) (hcont.eventually (eventually_le_nhds (by linarith)))
    have ht : Set.Ici (f x + 1 / 2) ∈ 𝓝 (f x + 1) := Ici_mem_nhds (by linarith)
    refine Filter.mem_of_superset (prod_mem_nhds hs ht) ?_
    rintro ⟨y, t⟩ ⟨⟨hyU, hyf⟩, htf⟩
    exact ⟨hyU, hyf.trans htf⟩
  have h_not_int : (x, f x) ∉ interior E := by
    intro h_mem
    rw [mem_interior_iff_mem_nhds] at h_mem
    have h_pull : {t : ℝ | (x, t) ∈ E} ∈ 𝓝 (f x) :=
      (continuous_const.prodMk continuous_id).continuousAt h_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h_pull
    have h_in : f x - ε / 2 ∈ Metric.ball (f x) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : f x - ε / 2 - f x = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have h_le : f x ≤ f x - ε / 2 := (hball h_in).2
    linarith
  obtain ⟨L, hL⟩ :=
    geometric_hahn_banach_point_open hE_conv.interior isOpen_interior h_not_int
  let ψ : StrongDual ℝ X := L.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let α : ℝ := L (0, 1)
  have hL_decomp : ∀ (y : X) (t : ℝ), L (y, t) = ψ y + α * t := by
    intro y t
    have h_eq : ((y, t) : X × ℝ) = (y, 0) + t • (0, 1) := by ext <;> simp
    rw [h_eq, map_add, map_smul, smul_eq_mul]
    change ψ y + t * α = ψ y + α * t
    ring
  have hα : 0 < α := by
    have h1 := hL (x, f x + 1) h_int_one
    rw [hL_decomp x (f x), hL_decomp x (f x + 1)] at h1
    linarith
  have hL_le : ∀ y ∈ U, L (x, f x) ≤ L (y, f y) := by
    intro y hy
    by_contra! h_lt
    set d : ℝ := L (x, f x) - L (y, f y)
    have hd : 0 < d := sub_pos.mpr h_lt
    have h_denom : 0 < d + 2 * α := by linarith
    let a : ℝ := d / (d + 2 * α)
    let b : ℝ := 2 * α / (d + 2 * α)
    have ha : 0 < a := div_pos hd h_denom
    have hb : 0 ≤ b := div_nonneg (by linarith) h_denom.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self h_denom.ne']
    have h_comb : a • (x, f x + 1) + b • (y, f y) ∈ interior E :=
      hE_conv.combo_interior_self_mem_interior h_int_one ⟨hy, le_rfl⟩ ha hb hab
    have h_sep := hL _ h_comb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h_sep
    have h_diff1 : L (x, f x + 1) = L (x, f x) + α := by
      rw [hL_decomp x (f x + 1), hL_decomp x (f x)]
      ring
    have h_diff2 : L (y, f y) = L (x, f x) - d := by
      dsimp [d]
      ring
    have h_bd : b * d = 2 * (a * α) := by
      dsimp [a, b]
      ring
    have h_rhs :
        a * L (x, f x + 1) + b * L (y, f y) = L (x, f x) + a * α - b * d := by
      rw [h_diff1, h_diff2]
      calc
        a * (L (x, f x) + α) + b * (L (x, f x) - d) =
            (a + b) * L (x, f x) + a * α - b * d := by ring
        _ = L (x, f x) + a * α - b * d := by rw [hab, one_mul]
    rw [h_rhs, h_bd] at h_sep
    have haα : 0 < a * α := mul_pos ha hα
    linarith
  refine ⟨(-α⁻¹) • ψ, ?_⟩
  intro y hy
  have h_ineq := hL_le y hy
  rw [hL_decomp x (f x), hL_decomp y (f y)] at h_ineq
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have h_mul := mul_le_mul_of_nonneg_left h_ineq hα_inv.le
  have h_cancel : α⁻¹ * (ψ x + α * f x) = α⁻¹ * ψ x + f x := by
    calc
      α⁻¹ * (ψ x + α * f x) = α⁻¹ * ψ x + (α⁻¹ * α) * f x := by ring
      _ = α⁻¹ * ψ x + f x := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  have h_cancel_y : α⁻¹ * (ψ y + α * f y) = α⁻¹ * ψ y + f y := by
    calc
      α⁻¹ * (ψ y + α * f y) = α⁻¹ * ψ y + (α⁻¹ * α) * f y := by ring
      _ = α⁻¹ * ψ y + f y := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  rw [h_cancel, h_cancel_y] at h_mul
  simp only [smul_apply, map_sub, smul_eq_mul]
  linarith

/-- Helper: separating a point strictly below the epigraph when the separator has positive
vertical component. -/
private theorem affine_minorant_of_pos_vertical {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥)
    {x₀ : X} {t₀ : ℝ} {ψ : StrongDual ℝ X} {α u : ℝ} (hα : 0 < α)
    (h_below : ψ x₀ + α * t₀ < u)
    (h_above : ∀ p : X × ℝ, f p.1 ≤ (p.2 : EReal) → u < ψ p.1 + α * p.2) :
    ∃ (φ : StrongDual ℝ X) (c : ℝ),
      (∀ y, ((φ y + c : ℝ) : EReal) ≤ f y) ∧ t₀ < φ x₀ + c := by
  let φ : StrongDual ℝ X := (-α⁻¹) • ψ
  let c : ℝ := α⁻¹ * u
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  refine ⟨φ, c, ?_, ?_⟩
  · intro y
    rcases eq_or_ne (f y) ⊤ with hy_top | hy_ne_top
    · rw [hy_top]
      exact le_top
    · lift f y to ℝ using ⟨hy_ne_top, hbot y⟩ with s hs
      have h_mem : f (y, s).1 ≤ ((y, s).2 : EReal) := by simp [← hs]
      have h_in := h_above (y, s) h_mem
      have h_mul := mul_lt_mul_of_pos_left h_in hα_inv
      have h_rhs : α⁻¹ * (ψ y + α * s) = α⁻¹ * ψ y + s := by
        calc
          α⁻¹ * (ψ y + α * s) = α⁻¹ * ψ y + (α⁻¹ * α) * s := by ring
          _ = α⁻¹ * ψ y + s := by rw [inv_mul_cancel₀ hα.ne', one_mul]
      rw [h_rhs] at h_mul
      have h_le : φ y + c ≤ s := by
        simp only [φ, c, smul_apply, smul_eq_mul]
        linarith
      exact EReal.coe_le_coe_iff.mpr h_le
  · have h_mul := mul_lt_mul_of_pos_left h_below hα_inv
    have h_lhs : α⁻¹ * (ψ x₀ + α * t₀) = α⁻¹ * ψ x₀ + t₀ := by
      calc
        α⁻¹ * (ψ x₀ + α * t₀) = α⁻¹ * ψ x₀ + (α⁻¹ * α) * t₀ := by ring
        _ = α⁻¹ * ψ x₀ + t₀ := by rw [inv_mul_cancel₀ hα.ne', one_mul]
    rw [h_lhs] at h_mul
    simp only [φ, c, smul_apply, smul_eq_mul]
    linarith

/-- Helper: if the closed convex epigraph of `f` is nonempty and `f` never takes the value `⊥`,
then `f` admits at least one continuous affine minorant. -/
private theorem exists_affine_minorant_of_nonempty_epi {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hclosed : IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ x, f x ≠ ⊥) {y₀ : X} {r₀ : ℝ} (hy₀ : f y₀ ≤ (r₀ : EReal)) :
    ∃ (φ₀ : StrongDual ℝ X) (c₀ : ℝ), ∀ y, ((φ₀ y + c₀ : ℝ) : EReal) ≤ f y := by
  have hy₀_ne_top : f y₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hy₀
  lift f y₀ to ℝ using ⟨hy₀_ne_top, hbot y₀⟩ with s₀ hs₀
  have h_in_epi : (y₀, s₀) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simp [← hs₀]
  have h_not_in_epi : (y₀, s₀ - 1) ∉ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq, ← hs₀, EReal.coe_le_coe_iff]
    linarith
  obtain ⟨L, u, hL_below, hL_above⟩ :=
    geometric_hahn_banach_point_closed hconv hclosed h_not_in_epi
  let ψ : StrongDual ℝ X := L.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let α : ℝ := L (0, 1)
  have hL_decomp : ∀ (y : X) (t : ℝ), L (y, t) = ψ y + α * t := by
    intro y t
    have h_eq : ((y, t) : X × ℝ) = (y, 0) + t • (0, 1) := by ext <;> simp
    rw [h_eq, map_add, map_smul, smul_eq_mul]
    change ψ y + t * α = ψ y + α * t
    ring
  have h_s0 := hL_above (y₀, s₀) h_in_epi
  rw [hL_decomp] at hL_below h_s0
  have hα : 0 < α := by linarith
  obtain ⟨φ₀, c₀, h_min, _⟩ := affine_minorant_of_pos_vertical hbot hα hL_below
    (fun p hp => by simpa [hL_decomp p.1 p.2] using hL_above p hp)
  exact ⟨φ₀, c₀, h_min⟩

/-- **Fenchel–Moreau.** A function with values in `(-∞, ∞]` whose epigraph is closed and convex is
the supremum of its continuous affine minorants. -/
theorem eq_iSup_affine_minorants {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hclosed : IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥) (x : X) :
    f x = ⨆ (φ : StrongDual ℝ X) (c : ℝ) (_ : ∀ y, ((φ y + c : ℝ) : EReal) ≤ f y),
      ((φ x + c : ℝ) : EReal) := by
  set rhs : EReal :=
    ⨆ (φ : StrongDual ℝ X) (c : ℝ) (_ : ∀ y, ((φ y + c : ℝ) : EReal) ≤ f y),
      ((φ x + c : ℝ) : EReal)
  refine le_antisymm ?_ (iSup_le fun φ => iSup_le fun c => iSup_le fun h => h x)
  have h_sep_real : ∀ t : ℝ, (t : EReal) < f x →
      ∃ (φ : StrongDual ℝ X) (c : ℝ),
        (∀ y, ((φ y + c : ℝ) : EReal) ≤ f y) ∧ t < φ x + c := by
    intro t ht
    let epi : Set (X × ℝ) := {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
    by_cases h_nonempty : epi.Nonempty
    · obtain ⟨⟨y₀, r₀⟩, hy₀⟩ := h_nonempty
      have h_not_mem : (x, t) ∉ epi := by
        simp only [epi, mem_ofPred_eq, not_le]
        exact ht
      obtain ⟨L, u, hL_below, hL_above⟩ :=
        geometric_hahn_banach_point_closed hconv hclosed h_not_mem
      let ψ : StrongDual ℝ X := L.comp (ContinuousLinearMap.inl ℝ X ℝ)
      let α : ℝ := L (0, 1)
      have hL_decomp : ∀ (y : X) (s : ℝ), L (y, s) = ψ y + α * s := by
        intro y s
        have h_eq : ((y, s) : X × ℝ) = (y, 0) + s • (0, 1) := by ext <;> simp
        rw [h_eq, map_add, map_smul, smul_eq_mul]
        change ψ y + s * α = ψ y + α * s
        ring
      have hα_nonneg : 0 ≤ α := by
        by_contra! hα_neg
        have h_neg_pos : 0 < -α := neg_pos.mpr hα_neg
        let k : ℝ := max 0 ((ψ y₀ + α * r₀ - u) / (-α) + 1)
        have hk : 0 ≤ k := le_max_left _ _
        have hk_gt : (ψ y₀ + α * r₀ - u) / (-α) < k :=
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have h_mem_k : (y₀, r₀ + k) ∈ epi := by
          change f y₀ ≤ ((r₀ + k : ℝ) : EReal)
          exact hy₀.trans (EReal.coe_le_coe_iff.mpr (by linarith))
        have h_ab := hL_above (y₀, r₀ + k) h_mem_k
        rw [hL_decomp] at h_ab
        have h_mul := (div_lt_iff₀ h_neg_pos).mp hk_gt
        linarith
      rcases eq_or_lt_of_le hα_nonneg with hα_zero | hα_pos
      · obtain ⟨φ₀, c₀, h_min₀⟩ :=
          exists_affine_minorant_of_nonempty_epi hconv hclosed hbot hy₀
        have h_ux : 0 < u - ψ x := by
          rw [hL_decomp, ← hα_zero, zero_mul, add_zero] at hL_below
          linarith
        let M : ℝ := max 0 ((t - (φ₀ x + c₀)) / (u - ψ x)) + 1
        have hM_pos : 0 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
        have hM_gt : (t - (φ₀ x + c₀)) / (u - ψ x) < M :=
          lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        let φ : StrongDual ℝ X := φ₀ - M • ψ
        let c : ℝ := c₀ + M * u
        refine ⟨φ, c, ?_, ?_⟩
        · intro y
          rcases eq_or_ne (f y) ⊤ with hy_top | hy_ne_top
          · rw [hy_top]
            exact le_top
          · lift f y to ℝ using ⟨hy_ne_top, hbot y⟩ with s hs
            have h_mem_y : (y, s) ∈ epi := by simp [epi, ← hs]
            have h_ab_y := hL_above (y, s) h_mem_y
            rw [hL_decomp, ← hα_zero, zero_mul, add_zero] at h_ab_y
            have h_min_y : φ₀ y + c₀ ≤ s := by
              have h0 := h_min₀ y
              rw [← hs, EReal.coe_le_coe_iff] at h0
              exact h0
            have h_neg_term : M * (u - ψ y) < 0 :=
              mul_neg_of_pos_of_neg hM_pos (sub_neg.mpr h_ab_y)
            have h_le_s : φ y + c ≤ s := by
              simp only [φ, c, sub_apply, smul_apply, smul_eq_mul]
              linarith
            exact EReal.coe_le_coe_iff.mpr h_le_s
        · have h_mul := (div_lt_iff₀ h_ux).mp hM_gt
          simp only [φ, c, sub_apply, smul_apply, smul_eq_mul]
          linarith
      · rw [hL_decomp] at hL_below
        exact affine_minorant_of_pos_vertical hbot hα_pos hL_below
          (fun p hp => by simpa [hL_decomp p.1 p.2] using hL_above p hp)
    · refine ⟨0, t + 1, ?_, ?_⟩
      · intro y
        have hy_top : f y = ⊤ := by
          by_contra hy_ne_top
          lift f y to ℝ using ⟨hy_ne_top, hbot y⟩ with s hs
          exact h_nonempty ⟨(y, s), by simp [epi, ← hs]⟩
        rw [hy_top]
        exact le_top
      · simp
  by_contra! h_lt
  have ht : ∃ t : ℝ, (t : EReal) < f x ∧ rhs ≤ (t : EReal) := by
    induction h_rhs : rhs using EReal.rec with
    | bot =>
      rcases eq_or_ne (f x) ⊤ with hfx | hfx
      · exact ⟨0, by simp [hfx], bot_le⟩
      · lift f x to ℝ using ⟨hfx, hbot x⟩ with s hs
        refine ⟨s - 1, ?_, bot_le⟩
        rw [EReal.coe_lt_coe_iff]
        linarith
    | coe r =>
      rw [h_rhs] at h_lt
      exact ⟨r, h_lt, le_rfl⟩
    | top =>
      rw [h_rhs] at h_lt
      exact (not_top_lt h_lt).elim
  obtain ⟨t, htf, h_rhs_le⟩ := ht
  obtain ⟨φ, c, h_min, ht_lt⟩ := h_sep_real t htf
  have h_le_rhs : ((φ x + c : ℝ) : EReal) ≤ rhs :=
    le_iSup_of_le φ (le_iSup_of_le c (le_iSup_of_le h_min le_rfl))
  have h_le_t : φ x + c ≤ t := EReal.coe_le_coe_iff.mp (h_le_rhs.trans h_rhs_le)
  linarith

end AnalysisBase.Convex
