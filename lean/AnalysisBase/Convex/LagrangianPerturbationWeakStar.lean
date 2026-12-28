/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Interfaces
import AnalysisBase.Convex.Subgradients
import AnalysisBase.Spec.Convex.Lagrangian

/-! # Weak-star helpers for the perturbation function of a Lagrangian

Supporting lemmas for `AnalysisBase.Convex.PerturbationLagrangian` (Ekeland and Témam 1999,
Chapter VI, Section 4): elementary evaluation of `lagrangianPerturbation` on and off `A`, an
extended-real identity for negated suprema, the weak-star separation argument producing affine
minorants of a convex weak-star lower semicontinuous function on a weak-star closed convex set, and
the computation of the conjugate of a perturbation slice (equation (4.12)).

All declarations live in the namespace `AnalysisBase.Convex.PerturbationLagrangian`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex.PerturbationLagrangian

/-! ### Helper lemmas on `lagrangianPerturbation` -/

/-- For `u ∈ A` the perturbation `Φ(u, p)` is the supremum over `B` of `p* p + L u p*`. -/
lemma lagrangianPerturbation_of_mem {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} {L : V → StrongDual ℝ Y → ℝ}
    {u : V} (hu : u ∈ A) (p : Y) :
    lagrangianPerturbation A B L u p =
      ⨆ pStar ∈ B, ((pStar p + L u pStar : ℝ) : EReal) := by
  classical
  simp [lagrangianPerturbation, hu]

/-- For `u ∉ A` the perturbation `Φ(u, p)` is `⊤`. -/
lemma lagrangianPerturbation_of_notMem {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} {L : V → StrongDual ℝ Y → ℝ}
    {u : V} (hu : u ∉ A) (p : Y) :
    lagrangianPerturbation A B L u p = ⊤ := by
  classical
  simp [lagrangianPerturbation, hu]

/-- For nonempty `B`, the perturbation `Φ(u, p)` never takes the value `⊥`. -/
lemma lagrangianPerturbation_ne_bot {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} (hB : B.Nonempty)
    (L : V → StrongDual ℝ Y → ℝ) (u : V) (p : Y) :
    lagrangianPerturbation A B L u p ≠ ⊥ := by
  by_cases hu : u ∈ A
  · rw [lagrangianPerturbation_of_mem hu]
    obtain ⟨p₀, hp₀⟩ := hB
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_iSup₂_of_le p₀ hp₀ le_rfl)
  · rw [lagrangianPerturbation_of_notMem hu]
    exact top_ne_bot

/-- Negation turns a supremum of extended reals into an infimum of the negatives. -/
lemma ereal_neg_iSup {ι : Sort*} (f : ι → EReal) :
    -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm (le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup f i)) ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  refine iSup_le fun i => ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact iInf_le (fun j => -f j) i

/-- A real-valued function that is lower semicontinuous on a closed set has closed sublevel sets in
the ambient space. -/
lemma isClosed_sublevel_of_lscOn_isClosed {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → ℝ} (hS : IsClosed S) (hf : LowerSemicontinuousOn f S) (r : ℝ) :
    IsClosed {x : X | x ∈ S ∧ f x ≤ r} := by
  have hf_sub : LowerSemicontinuous (fun z : S => f z) :=
    lowerSemicontinuous_restrict_iff.mpr hf
  have hclosed_sub : IsClosed {z : S | f z ≤ r} := hf_sub.isClosed_preimage r
  rw [isClosed_induced_iff] at hclosed_sub
  obtain ⟨T, hT_closed, hT_eq⟩ := hclosed_sub
  have h_eq : {x : X | x ∈ S ∧ f x ≤ r} = S ∩ T := by
    ext x
    constructor
    · rintro ⟨hxS, hfx⟩
      have hx_mem : (⟨x, hxS⟩ : S) ∈ (Subtype.val ⁻¹' T : Set S) := by
        rw [hT_eq]
        exact hfx
      exact ⟨hxS, hx_mem⟩
    · rintro ⟨hxS, hxT⟩
      have hx_mem : (⟨x, hxS⟩ : S) ∈ {z : S | f z ≤ r} := by
        rw [← hT_eq]
        exact hxT
      exact ⟨hxS, hx_mem⟩
  rw [h_eq]
  exact hS.inter hT_closed

/-! ### Weak-star epigraph separation and Proposition VI.4.1 -/

/-- Strict separation of a point from the weak-star epigraph along a non-horizontal functional
produces an affine minorant `qStar ↦ qStar p - c` of `g` on `B` lying strictly below the point
`(pStar₀, t₀)`. -/
lemma weakStar_affine_minorant_of_pos_vertical {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Set (StrongDual ℝ Y)} {g : StrongDual ℝ Y → ℝ}
    {pStar₀ : StrongDual ℝ Y} {t₀ : ℝ}
    {y₁ : Y} {γ α : ℝ} (hγ : 0 < γ)
    (h_below : pStar₀ y₁ + γ * t₀ < α)
    (h_above : ∀ qStar ∈ B, α < qStar y₁ + γ * g qStar) :
    ∃ (p : Y) (c : ℝ),
      (∀ qStar ∈ B, qStar p - c ≤ g qStar) ∧ t₀ < pStar₀ p - c := by
  let p : Y := (-γ⁻¹) • y₁
  let c : ℝ := -(γ⁻¹ * α)
  have hγ_inv : 0 < γ⁻¹ := inv_pos.mpr hγ
  refine ⟨p, c, ?_, ?_⟩
  · intro qStar hqStar
    have h_mul := mul_lt_mul_of_pos_left (h_above qStar hqStar) hγ_inv
    have h_rhs : γ⁻¹ * (qStar y₁ + γ * g qStar) = γ⁻¹ * qStar y₁ + g qStar := by
      calc
        γ⁻¹ * (qStar y₁ + γ * g qStar) = γ⁻¹ * qStar y₁ + (γ⁻¹ * γ) * g qStar := by ring
        _ = γ⁻¹ * qStar y₁ + g qStar := by rw [inv_mul_cancel₀ hγ.ne', one_mul]
    rw [h_rhs] at h_mul
    simp only [p, c, map_smul, smul_eq_mul]
    linarith
  · have h_mul := mul_lt_mul_of_pos_left h_below hγ_inv
    have h_lhs : γ⁻¹ * (pStar₀ y₁ + γ * t₀) = γ⁻¹ * pStar₀ y₁ + t₀ := by
      calc
        γ⁻¹ * (pStar₀ y₁ + γ * t₀) = γ⁻¹ * pStar₀ y₁ + (γ⁻¹ * γ) * t₀ := by ring
        _ = γ⁻¹ * pStar₀ y₁ + t₀ := by rw [inv_mul_cancel₀ hγ.ne', one_mul]
    rw [h_lhs] at h_mul
    simp only [p, c, map_smul, smul_eq_mul]
    linarith

/-- A continuous linear functional on `WeakDual ℝ Y × ℝ` is given by evaluation at some `y₁ : Y`
plus a real multiple of the second coordinate. -/
lemma decomp_strongDual_weakDual_prod {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Λ : StrongDual ℝ (WeakDual ℝ Y × ℝ)) :
    ∃ (y₁ : Y) (γ : ℝ), ∀ (w : WeakDual ℝ Y) (s : ℝ),
      Λ (w, s) = w.toStrongDual y₁ + γ * s := by
  let Ψ : StrongDual ℝ (WeakDual ℝ Y) :=
    Λ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ Y) ℝ)
  obtain ⟨y₁, hy₁⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ Y) Ψ
  refine ⟨y₁, Λ (0, 1), fun w s => ?_⟩
  have h_eq : ((w, s) : WeakDual ℝ Y × ℝ) = (w, 0) + s • (0, 1) := by ext <;> simp
  have hΨw : Ψ w = w.toStrongDual y₁ :=
    (congr_arg (fun T : StrongDual ℝ (WeakDual ℝ Y) => T w) hy₁).symm
  rw [h_eq, map_add, map_smul, smul_eq_mul]
  change Ψ w + s * Λ (0, 1) = w.toStrongDual y₁ + Λ (0, 1) * s
  rw [hΨw]
  ring

/-- The epigraph of a convex weak-star lower semicontinuous function on a weak-star closed convex
set is convex and weak-star closed. -/
lemma weakStar_epigraph_convex_closed {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Set (StrongDual ℝ Y)} {g : StrongDual ℝ Y → ℝ}
    (hB_closed : IsClosed {w : WeakDual ℝ Y | w.toStrongDual ∈ B})
    (hB_conv : Convex ℝ B)
    (hg_conv : ConvexOn ℝ B g)
    (hg_lsc : LowerSemicontinuousOn (fun w : WeakDual ℝ Y => g w.toStrongDual)
      {w : WeakDual ℝ Y | w.toStrongDual ∈ B}) :
    Convex ℝ {z : WeakDual ℝ Y × ℝ | z.1.toStrongDual ∈ B ∧ g z.1.toStrongDual ≤ z.2} ∧
      IsClosed {z : WeakDual ℝ Y × ℝ | z.1.toStrongDual ∈ B ∧ g z.1.toStrongDual ≤ z.2} := by
  let BW : Set (WeakDual ℝ Y) := {w : WeakDual ℝ Y | w.toStrongDual ∈ B}
  constructor
  · rintro ⟨w₁, s₁⟩ ⟨hw₁, hs₁⟩ ⟨w₂, s₂⟩ ⟨hw₂, hs₂⟩ a b ha hb hab
    change w₁.toStrongDual ∈ B at hw₁
    change g w₁.toStrongDual ≤ s₁ at hs₁
    change w₂.toStrongDual ∈ B at hw₂
    change g w₂.toStrongDual ≤ s₂ at hs₂
    refine ⟨?_, ?_⟩
    · change (a • w₁ + b • w₂).toStrongDual ∈ B
      rw [map_add, map_smul, map_smul]
      exact hB_conv hw₁ hw₂ ha hb hab
    · change g (a • w₁ + b • w₂).toStrongDual ≤ a * s₁ + b * s₂
      rw [map_add, map_smul, map_smul]
      have h_ineq := hg_conv.2 hw₁ hw₂ ha hb hab
      simp only [smul_eq_mul] at h_ineq
      nlinarith
  · have h_prod_closed : IsClosed (BW ×ˢ (univ : Set ℝ)) := hB_closed.prod isClosed_univ
    have h_diff_lsc : LowerSemicontinuousOn
        (fun z : WeakDual ℝ Y × ℝ => g z.1.toStrongDual - z.2) (BW ×ˢ (univ : Set ℝ)) :=
      (hg_lsc.comp continuous_fst.continuousOn
        (fun z (hz : z ∈ BW ×ˢ (univ : Set ℝ)) => hz.1)).add
        ((continuous_snd.neg).continuousOn.lowerSemicontinuousOn)
    have h_closed := isClosed_sublevel_of_lscOn_isClosed h_prod_closed h_diff_lsc 0
    convert h_closed using 1
    ext ⟨w, s⟩
    simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, BW, sub_nonpos]

/-- A convex weak-star lower semicontinuous function on a nonempty weak-star closed convex set has
an affine minorant `qStar ↦ qStar p₀ - c₀` given by evaluation at a point of `Y`. -/
lemma exists_weakStar_affine_minorant {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Set (StrongDual ℝ Y)} {g : StrongDual ℝ Y → ℝ}
    (hB_ne : B.Nonempty)
    (hB_closed : IsClosed {w : WeakDual ℝ Y | w.toStrongDual ∈ B})
    (hB_conv : Convex ℝ B)
    (hg_conv : ConvexOn ℝ B g)
    (hg_lsc : LowerSemicontinuousOn (fun w : WeakDual ℝ Y => g w.toStrongDual)
      {w : WeakDual ℝ Y | w.toStrongDual ∈ B}) :
    ∃ (p₀ : Y) (c₀ : ℝ), ∀ qStar ∈ B, qStar p₀ - c₀ ≤ g qStar := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ Y) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ Y)
  obtain ⟨hepi_conv, hepi_closed⟩ :=
    weakStar_epigraph_convex_closed hB_closed hB_conv hg_conv hg_lsc
  let epi : Set (WeakDual ℝ Y × ℝ) :=
    {z | z.1.toStrongDual ∈ B ∧ g z.1.toStrongDual ≤ z.2}
  obtain ⟨q₀, hq₀⟩ := hB_ne
  have h_in : (StrongDual.toWeakDual q₀, g q₀) ∈ epi := ⟨hq₀, le_rfl⟩
  have h_not_in : (StrongDual.toWeakDual q₀, g q₀ - 1) ∉ epi := by
    rintro ⟨-, h_le⟩
    change g q₀ ≤ g q₀ - 1 at h_le
    linarith
  obtain ⟨Λ, α, h_below, h_above⟩ :=
    geometric_hahn_banach_point_closed hepi_conv hepi_closed h_not_in
  obtain ⟨y₁, γ, h_dec⟩ := decomp_strongDual_weakDual_prod Λ
  have h1 := h_above _ h_in
  rw [h_dec, StrongDual.toStrongDual_toWeakDual] at h_below h1
  have hγ : 0 < γ := by linarith
  obtain ⟨p₀, c₀, h_min, _⟩ := weakStar_affine_minorant_of_pos_vertical hγ h_below
    (fun qStar hqStar => by
      simpa [h_dec] using h_above (StrongDual.toWeakDual qStar, g qStar) ⟨hqStar, le_rfl⟩)
  exact ⟨p₀, c₀, h_min⟩

/-- The conjugate of the slice `p ↦ Φ(u, p)` at `u ∈ A` is `-L(u, p*)` on `B` and `⊤` off `B`, for
concave weak-star upper semicontinuous `L(u, ·)` on a weak-star closed convex `B`. -/
lemma conjugate_lagrangianPerturbation_slice {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ)
    (hB_closed : IsClosed {p : WeakDual ℝ Y | p.toStrongDual ∈ B})
    (hB_conv : Convex ℝ B)
    {u : V} (hu : u ∈ A)
    (hL_conc : ConcaveOn ℝ B (fun pStar => L u pStar))
    (hL_usc : UpperSemicontinuousOn (fun p : WeakDual ℝ Y => L u p.toStrongDual)
      {p : WeakDual ℝ Y | p.toStrongDual ∈ B})
    (pStar : StrongDual ℝ Y) :
    open Classical in
    conjugate (lagrangianPerturbation A B L u) pStar =
      if pStar ∈ B then ((-L u pStar : ℝ) : EReal) else ⊤ := by
  classical
  have : LocallyConvexSpace ℝ (WeakDual ℝ Y) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ Y)
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp only [mem_empty_iff_false, ↓reduceIte]
    rw [← top_le_iff]
    calc
      (⊤ : EReal) = (pStar (0 : Y) : EReal) - ⊥ := by simp
      _ = (pStar (0 : Y) : EReal) - lagrangianPerturbation A ∅ L u 0 := by
        rw [lagrangianPerturbation_of_mem hu 0]; simp
      _ ≤ conjugate (lagrangianPerturbation A ∅ L u) pStar :=
        le_iSup (fun p : Y => (pStar p : EReal) - lagrangianPerturbation A ∅ L u p) 0
  · let g : StrongDual ℝ Y → ℝ := fun qStar => -L u qStar
    have hg_conv : ConvexOn ℝ B g := hL_conc.neg
    have hg_lsc : LowerSemicontinuousOn (fun w : WeakDual ℝ Y => g w.toStrongDual)
        {w : WeakDual ℝ Y | w.toStrongDual ∈ B} := hL_usc.neg
    obtain ⟨hepi_conv, hepi_closed⟩ :=
      weakStar_epigraph_convex_closed hB_closed hB_conv hg_conv hg_lsc
    let epi : Set (WeakDual ℝ Y × ℝ) :=
      {z | z.1.toStrongDual ∈ B ∧ g z.1.toStrongDual ≤ z.2}
    refine le_antisymm ?_ ?_
    · by_cases hpStar : pStar ∈ B
      · simp only [hpStar, ↓reduceIte, conjugate, iSup_le_iff]
        intro p
        rw [lagrangianPerturbation_of_mem hu p]
        have hle : ((pStar p + L u pStar : ℝ) : EReal) ≤
            ⨆ qStar ∈ B, ((qStar p + L u qStar : ℝ) : EReal) :=
          le_iSup₂_of_le pStar hpStar le_rfl
        refine (EReal.sub_le_sub le_rfl hle).trans ?_
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · simp [hpStar]
    · set target : EReal := if pStar ∈ B then ((-L u pStar : ℝ) : EReal) else ⊤
      have h_sep : ∀ t : ℝ, (t : EReal) < target →
          ∃ (p : Y) (c : ℝ),
            (∀ qStar ∈ B, qStar p - c ≤ g qStar) ∧ t < pStar p - c := by
        intro t ht
        have h_not_in : (StrongDual.toWeakDual pStar, t) ∉ epi := by
          rintro ⟨hpB, hgt⟩
          change pStar ∈ B at hpB
          change -L u pStar ≤ t at hgt
          have ht' : (t : EReal) < ((-L u pStar : ℝ) : EReal) := by
            simpa only [target, hpB, ↓reduceIte] using ht
          linarith [EReal.coe_lt_coe_iff.mp ht']
        obtain ⟨Λ, α, h_below, h_above⟩ :=
          geometric_hahn_banach_point_closed hepi_conv hepi_closed h_not_in
        obtain ⟨y₁, γ, h_dec⟩ := decomp_strongDual_weakDual_prod Λ
        have ⟨q₀, hq₀⟩ := hB_ne
        have hγ_nonneg : 0 ≤ γ := by
          by_contra! hγ_neg
          have h_neg_pos : 0 < -γ := neg_pos.mpr hγ_neg
          let k : ℝ := max 0 ((q₀ y₁ + γ * g q₀ - α) / (-γ) + 1)
          have hk_nonneg : 0 ≤ k := le_max_left _ _
          have hk_gt : (q₀ y₁ + γ * g q₀ - α) / (-γ) < k :=
            lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
          have h_ab := h_above (StrongDual.toWeakDual q₀, g q₀ + k)
            ⟨hq₀, by change g q₀ ≤ g q₀ + k; linarith⟩
          rw [h_dec, StrongDual.toStrongDual_toWeakDual] at h_ab
          linarith [(div_lt_iff₀ h_neg_pos).mp hk_gt]
        rcases eq_or_lt_of_le hγ_nonneg with hγ_zero | hγ_pos
        · obtain ⟨p₀, c₀, h_min₀⟩ :=
            exists_weakStar_affine_minorant hB_ne hB_closed hB_conv hg_conv hg_lsc
          rw [h_dec, StrongDual.toStrongDual_toWeakDual, ← hγ_zero, zero_mul, add_zero] at h_below
          have h_gap : 0 < α - pStar y₁ := sub_pos.mpr h_below
          let M : ℝ := max 0 ((t - (pStar p₀ - c₀)) / (α - pStar y₁)) + 1
          have hM_pos : 0 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
          have hM_gt : (t - (pStar p₀ - c₀)) / (α - pStar y₁) < M :=
            lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
          refine ⟨p₀ - M • y₁, c₀ - M * α, ?_, ?_⟩
          · intro qStar hqStar
            have h_ab := h_above (StrongDual.toWeakDual qStar, g qStar) ⟨hqStar, le_rfl⟩
            rw [h_dec, StrongDual.toStrongDual_toWeakDual, ← hγ_zero, zero_mul, add_zero] at h_ab
            have h_min_q := h_min₀ qStar hqStar
            have h_neg_term : M * (α - qStar y₁) < 0 :=
              mul_neg_of_pos_of_neg hM_pos (sub_neg.mpr h_ab)
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith
          · have h_mul := (div_lt_iff₀ h_gap).mp hM_gt
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith
        · rw [h_dec, StrongDual.toStrongDual_toWeakDual] at h_below
          exact weakStar_affine_minorant_of_pos_vertical hγ_pos h_below
            (fun qStar hqStar => by
              simpa [h_dec] using h_above (StrongDual.toWeakDual qStar, g qStar) ⟨hqStar, le_rfl⟩)
      by_contra! h_lt
      set rhs : EReal := conjugate (lagrangianPerturbation A B L u) pStar
      have ht : ∃ t : ℝ, (t : EReal) < target ∧ rhs ≤ (t : EReal) := by
        induction h_rhs : rhs using EReal.rec with
        | bot =>
          by_cases hpStar : pStar ∈ B
          · refine ⟨-L u pStar - 1, ?_, bot_le⟩
            simp only [target, hpStar, ↓reduceIte, EReal.coe_lt_coe_iff]
            linarith
          · refine ⟨0, ?_, bot_le⟩
            simp [target, hpStar]
        | coe r =>
          rw [h_rhs] at h_lt
          exact ⟨r, h_lt, le_rfl⟩
        | top =>
          rw [h_rhs] at h_lt
          exact (not_top_lt h_lt).elim
      obtain ⟨t, ht_target, h_rhs_le⟩ := ht
      obtain ⟨p, c, h_min, ht_lt⟩ := h_sep t ht_target
      have hΦ_le : lagrangianPerturbation A B L u p ≤ (c : EReal) := by
        rw [lagrangianPerturbation_of_mem hu p, iSup₂_le_iff]
        intro qStar hqStar
        rw [EReal.coe_le_coe_iff]
        have hq := h_min qStar hqStar
        dsimp [g] at hq
        linarith
      have h_le_rhs : ((pStar p - c : ℝ) : EReal) ≤ rhs := by
        calc
          ((pStar p - c : ℝ) : EReal) = (pStar p : EReal) - (c : EReal) := EReal.coe_sub _ _
          _ ≤ (pStar p : EReal) - lagrangianPerturbation A B L u p :=
            EReal.sub_le_sub le_rfl hΦ_le
          _ ≤ rhs :=
            le_iSup (fun y : Y => (pStar y : EReal) - lagrangianPerturbation A B L u y) p
      linarith [EReal.coe_le_coe_iff.mp (h_le_rhs.trans h_rhs_le)]

end AnalysisBase.Convex.PerturbationLagrangian
