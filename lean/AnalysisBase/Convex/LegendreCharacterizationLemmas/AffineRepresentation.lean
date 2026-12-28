/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.ExtendedRealConvexity
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.AffineCollineation
import AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic
import AnalysisBase.Convex.LegendreCharacterizationLemmas.ParameterMaps

/-!
# Proposition C.5, Lemmas C.3 and C.4

Third part of `AnalysisBase.Convex.LegendreCharacterizationLemmas`: Proposition C.5 (affine
representation of `T` on delta-type functions), Lemma C.3 and Lemma C.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Matrix
open scoped Affine

namespace AnalysisBase.Convex

/-! ### Proposition C.5: Affine representation of `T` on delta-type functions -/

private lemma mem_line_iff_three_segments {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : V} (hpq : p ≠ q) (x : V) :
    x ∈ line[ℝ, p, q] ↔ x ∈ segment ℝ p q ∨ p ∈ segment ℝ x q ∨ q ∈ segment ℝ p x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr0 : r < 0
    · right; left
      have h1 : (1 - r : ℝ) ≠ 0 := by linarith
      refine ⟨1 / (1 - r), -r / (1 - r), div_nonneg zero_le_one (by linarith),
        div_nonneg (by linarith) (by linarith), ?_, ?_⟩
      · field_simp; ring
      · have h2 : (1 / (1 - r)) * (1 - r) = 1 := by field_simp
        have h3 : (1 / (1 - r)) * r + (-r / (1 - r)) = 0 := by field_simp; ring
        calc (1 / (1 - r)) • ((1 - r) • p + r • q) + (-r / (1 - r)) • q
            = ((1 / (1 - r)) * (1 - r)) • p + ((1 / (1 - r)) * r + (-r / (1 - r))) • q := by
              module
          _ = p := by rw [h2, h3]; simp
    · push Not at hr0
      by_cases hr1 : r ≤ 1
      · left; exact ⟨1 - r, r, by linarith, hr0, by ring, rfl⟩
      · push Not at hr1
        right; right
        have hrne : r ≠ 0 := by linarith
        refine ⟨(r - 1) / r, 1 / r, div_nonneg (by linarith) (by linarith),
          div_nonneg zero_le_one (by linarith), ?_, ?_⟩
        · field_simp; ring
        · have h2 : (r - 1) / r + (1 / r) * (1 - r) = 0 := by field_simp; ring
          have h3 : (1 / r) * r = 1 := by field_simp
          calc ((r - 1) / r) • p + (1 / r) • ((1 - r) • p + r • q)
              = ((r - 1) / r + (1 / r) * (1 - r)) • p + ((1 / r) * r) • q := by module
            _ = q := by rw [h2, h3]; simp
  · rintro (⟨a, b, _, _, hab, rfl⟩ | ⟨a, b, ha, hb, hab, hp⟩ | ⟨a, b, ha, hb, hab, hq⟩)
    · exact ⟨b, by rw [show a = 1 - b by linarith]⟩
    · by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        simp only [zero_smul, zero_add, one_smul] at hp
        exact absurd hp.symm hpq
      · refine ⟨-b / a, ?_⟩
        have h1 : (1 - -b / a) = 1 / a := by field_simp; linarith
        rw [h1, ← hp]
        have h2 : (1 / a) * a = 1 := by field_simp
        have h3 : (1 / a) * b + (-b / a) = 0 := by field_simp; ring
        calc (1 / a) • (a • x + b • q) + (-b / a) • q
            = ((1 / a) * a) • x + ((1 / a) * b + (-b / a)) • q := by module
          _ = x := by rw [h2, h3]; simp
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        subst hb0; subst ha1
        simp only [zero_smul, add_zero, one_smul] at hq
        exact absurd hq hpq
      · refine ⟨1 / b, ?_⟩
        have h1 : (1 - 1 / b) = -a / b := by field_simp; linarith
        rw [h1, ← hq]
        have h2 : -a / b + (1 / b) * a = 0 := by field_simp; ring
        have h3 : (1 / b) * b = 1 := by field_simp
        calc (-a / b) • p + (1 / b) • (a • p + b • x)
            = (-a / b + (1 / b) * a) • p + ((1 / b) * b) • x := by module
          _ = x := by rw [h2, h3]; simp

private lemma deltaToAffineMap_image_line {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    (p q : EuclideanSpace ℝ (Fin n) × ℝ) (hpq : p ≠ q) :
    ∃ a b : EuclideanSpace ℝ (Fin n) × ℝ, a ≠ b ∧
      deltaToAffineMap hT '' (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin n) × ℝ)) =
        (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  let G := deltaToAffineMap hT
  have hG_inj : Function.Injective G := deltaToAffineMap_injective hT
  have hGpq : G p ≠ G q := fun h => hpq (hG_inj h)
  have hG_seg : ∀ u v x, x ∈ segment ℝ u v ↔ G x ∈ segment ℝ (G u) (G v) := by
    intro u v x
    have himg := orderReversingInvolution_deltaToAffineMap_image_segment hT u v
    constructor
    · intro hx; rw [← himg]; exact ⟨x, hx, rfl⟩
    · intro hGx
      rw [← himg] at hGx
      obtain ⟨y, hy, hyx⟩ := hGx
      rwa [hG_inj hyx] at hy
  refine ⟨G p, G q, hGpq, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := deltaToAffineMap_surjective hT y
  simp only [mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x', hx', hxx'⟩
    have := hG_inj hxx'
    subst this
    rw [mem_line_iff_three_segments hpq] at hx'
    rw [mem_line_iff_three_segments hGpq]
    rcases hx' with h | h | h
    · exact Or.inl ((hG_seg p q x').mp h)
    · exact Or.inr (Or.inl ((hG_seg x' q p).mp h))
    · exact Or.inr (Or.inr ((hG_seg p x' q).mp h))
  · intro hGx
    refine ⟨x, ?_, rfl⟩
    rw [mem_line_iff_three_segments hGpq] at hGx
    rw [mem_line_iff_three_segments hpq]
    rcases hGx with h | h | h
    · exact Or.inl ((hG_seg p q x).mpr h)
    · exact Or.inr (Or.inl ((hG_seg x q p).mpr h))
    · exact Or.inr (Or.inr ((hG_seg p x q).mpr h))

/-- **Proposition C.5** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 179–182):
For `1 ≤ n` and any order-reversing involution `T` on `CvxClass n`, there exist `c₀ : ℝ`,
`c₁ > 0`, an invertible `n × n` matrix `B`, and `v₀, v₁ : EuclideanSpace ℝ (Fin n)` such that
`T (deltaFn z c) x = (⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ * c + c₀ : ℝ)`. -/
theorem orderReversingInvolution_deltaFn_affine_rep {n : ℕ} (hn : 1 ≤ n)
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    ∃ (c₀ c₁ : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin n)),
      0 < c₁ ∧ IsUnit B.det ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        T (deltaFn z c) x =
          ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  obtain ⟨A, hA⟩ := exists_affineEquiv_of_injective_image_line hdim
    (deltaToAffineMap_injective hT) (deltaToAffineMap_image_line hT)
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) := A.linear
  have hA_eq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, deltaToAffineMap hT p = A 0 + L p := by
    intro p
    rw [hA p]
    have := A.map_vadd 0 p
    simpa [L, vadd_eq_add, add_comm] using this
  let v₁ : EuclideanSpace ℝ (Fin n) := (A 0).1
  let c₀ : ℝ := (A 0).2
  -- By Remark C.7, (L (0, 1)).1 = 0
  have hL00 : L (0, 0) = 0 := L.map_zero
  have hL01_fst : (L (0, 1)).1 = 0 := by
    have h0 := hA_eq (0, 0)
    have h1 := hA_eq (0, 1)
    have hsame := (deltaToAffineMap_vertical hT 0 0 1).1
    rw [h0, h1, hL00, add_zero, Prod.fst_add] at hsame
    have hsub := congrArg (fun u => u - (A 0).1) hsame.symm
    simpa using hsub
  let c₁ : ℝ := -(L (0, 1)).2
  have hc₁_pos : 0 < c₁ := by
    have hdec := (deltaToAffineMap_vertical hT 0 0 1).2.mp zero_le_one
    have h0 := hA_eq (0, 0)
    have h1 := hA_eq (0, 1)
    rw [h0, h1, hL00, add_zero, Prod.snd_add] at hdec
    have hne : c₁ ≠ 0 := by
      intro hzero
      have hL0_snd : (L (0, 1)).2 = 0 := by dsimp [c₁] at hzero; linarith
      have hL0 : L (0, 1) = 0 := Prod.ext hL01_fst hL0_snd
      have h01 : ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) = 0 :=
        L.injective (by rw [hL0, map_zero])
      have := congrArg Prod.snd h01
      norm_num at this
    exact lt_of_le_of_ne (by dsimp [c₁]; linarith) hne.symm
  -- First n × n block of L
  let LB : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (L.toLinearMap.comp (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have hLB_inj : Function.Injective LB := by
    intro z₁ z₂ h
    have hdiff : LB (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    let r : ℝ := (L (z₁ - z₂, 0)).2
    have hL_eq : L (z₁ - z₂, 0) = L (0, -(r / c₁)) := by
      have hsmul : L (0, -(r / c₁)) = (-(r / c₁)) • L (0, 1) := by
        rw [← map_smul]; simp
      rw [hsmul]
      apply Prod.ext
      · change (L (z₁ - z₂, 0)).1 = (-(r / c₁)) • (L (0, 1)).1
        rw [hL01_fst, smul_zero]
        exact hdiff
      · change r = (-(r / c₁)) * (L (0, 1)).2
        have hL2 : (L (0, 1)).2 = -c₁ := by dsimp [c₁]; ring
        rw [hL2]
        field_simp [hc₁_pos.ne']
    have hpair := L.injective hL_eq
    exact sub_eq_zero.mp (congrArg Prod.fst hpair)
  have hLB_bij : Function.Bijective LB :=
    ⟨hLB_inj, LinearMap.injective_iff_surjective.mp hLB_inj⟩
  let eB : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective LB hLB_bij
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let Lmat : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    e.toLinearEquiv.symm.trans (eB.trans e.toLinearEquiv)
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (Lmat : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  let Binv : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (Lmat.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hmul : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (Lmat : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (Lmat.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hB_unit : IsUnit B.det := by
    refine isUnit_iff_exists_inv.mpr ⟨Binv.det, ?_⟩
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hB_apply : ∀ z : EuclideanSpace ℝ (Fin n), matMulVec B z = (L (z, 0)).1 := by
    intro z
    dsimp only [matMulVec, B]
    rw [LinearMap.toMatrix'_mulVec]
    simp [Lmat, eB, LB, e]
  -- Bottom-left linear functional z ↦ (L (z, 0)).2 represented by v₀
  let lf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (L.toLinearMap.comp (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))).toContinuousLinearMap
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm lf
  have hv₀_apply : ∀ z : EuclideanSpace ℝ (Fin n), inner ℝ v₀ z = (L (z, 0)).2 := by
    intro z
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v₀) z = (L (z, 0)).2
    simp [v₀, lf]
  refine ⟨c₀, c₁, B, v₀, v₁, hc₁_pos, hB_unit, fun z c x => ?_⟩
  rw [T_deltaFn_eq_affineFn hT (z, c)]
  have hp_decomp : (z, c) = (z, 0) + c • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
    ext <;> simp
  have hG : deltaToAffineMap hT (z, c) = (matMulVec B z + v₁, inner ℝ v₀ z - c₁ * c + c₀) := by
    rw [hA_eq (z, c), hp_decomp, map_add, map_smul]
    apply Prod.ext
    · change (A 0).1 + ((L (z, 0)).1 + c • (L (0, 1)).1) = matMulVec B z + v₁
      rw [hL01_fst, smul_zero, add_zero, hB_apply]
      dsimp only [v₁]; abel
    · change (A 0).2 + ((L (z, 0)).2 + c * (L (0, 1)).2) = inner ℝ v₀ z - c₁ * c + c₀
      have hL2 : (L (0, 1)).2 = -c₁ := by dsimp [c₁]; ring
      rw [hv₀_apply, hL2]
      dsimp only [c₀]; ring
  rw [hG]
  simp only [affineFn, EReal.coe_eq_coe_iff]
  ring

/-! ### Lemma C.3: Recovering `T` on all of `CvxClass n` from its action on `deltaFn` -/

private lemma euclideanLegendre_eq_iSup {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanLegendre φ x = ⨆ y : EuclideanSpace ℝ (Fin n), ((inner ℝ x y : ℝ) : EReal) - φ y :=
  rfl

private lemma convexEnvelopeInf_deltaFn_proper {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n) (hprop : IsProper φ) :
    convexEnvelopeInf (fun y : {y : EuclideanSpace ℝ (Fin n) // φ y ≠ ⊤} =>
      deltaFn y.1 (φ y.1).toReal) = φ := by
  apply le_antisymm
  · intro x
    by_cases hx : φ x = ⊤
    · rw [hx]; exact le_top
    · have hle := convexEnvelopeInf_le
        (fun y : {y : EuclideanSpace ℝ (Fin n) // φ y ≠ ⊤} => deltaFn y.1 (φ y.1).toReal)
        ⟨x, hx⟩ x
      rw [deltaFn_self, EReal.coe_toReal hx (hprop.1 x)] at hle
      exact hle
  · refine le_convexEnvelopeInf hφ fun y x => ?_
    by_cases hx : x = y.1
    · subst hx; rw [deltaFn_self, EReal.coe_toReal y.2 (hprop.1 y.1)]
    · rw [deltaFn_ne hx]; exact le_top

private lemma ereal_coe_mul_le_mul {t : ℝ} (ht : 0 ≤ t) {a b : EReal} (hab : a ≤ b) :
    (t : EReal) * a ≤ (t : EReal) * b := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · induction a using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos htpos]; exact bot_le
    | top => rw [top_unique hab]
    | coe x =>
      induction b using EReal.rec with
      | bot => exact absurd hab (not_le.mpr (EReal.bot_lt_coe x))
      | top => rw [EReal.coe_mul_top_of_pos htpos]; exact le_top
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) ht

/-- **Lemma C.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 104–114):
If `T (deltaFn z c) x = ⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ c + c₀` with `c₁ > 0` and `B` invertible,
then for every `φ ∈ CvxClass n`,
`(T φ) x = c₁ * φ^*(c₁⁻¹ Bᵀ x + c₁⁻¹ v₀) + ⟪v₁, x⟫ + c₀`. -/
theorem orderReversingInvolution_of_deltaFn_rep {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {v₀ v₁ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : 0 < c₁) (_hB : IsUnit B.det)
    (hrep : ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (deltaFn z c) x =
        ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal))
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n)
    (x : EuclideanSpace ℝ (Fin n)) :
    T φ x = (c₁ : EReal) *
        euclideanLegendre φ (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) +
        ((inner ℝ v₁ x + c₀ : ℝ) : EReal) := by
  by_cases htop : φ = fun _ => ⊤
  · subst htop
    rw [orderReversingInvolution_constTop hT]
    have hleg : euclideanLegendre (fun _ : EuclideanSpace ℝ (Fin n) => (⊤ : EReal))
        (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) = ⊥ := by
      rw [euclideanLegendre_eq_iSup, iSup_eq_bot]
      intro y; exact EReal.sub_top _
    rw [hleg, EReal.coe_mul_bot_of_pos hc₁, EReal.bot_add]
  · by_cases hbot : φ = fun _ => ⊥
    · subst hbot
      rw [orderReversingInvolution_constBot hT]
      have hleg : euclideanLegendre (fun _ : EuclideanSpace ℝ (Fin n) => (⊥ : EReal))
          (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) = ⊤ := by
        rw [euclideanLegendre_eq_iSup]
        refine top_unique ?_
        have h0 : ((inner ℝ (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) 0 : ℝ) : EReal) - ⊥ = ⊤ := by
          simp [sub_eq_add_neg]
        exact h0 ▸ le_iSup
          (fun y => ((inner ℝ (matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀) y : ℝ) : EReal) - ⊥) 0
      rw [hleg, EReal.coe_mul_top_of_pos hc₁, EReal.top_add_coe]
    · have hprop : IsProper φ := cvxClass_isProper_of_ne_const hφ htop hbot
      let idx := {y : EuclideanSpace ℝ (Fin n) // φ y ≠ ⊤}
      let f : idx → EuclideanSpace ℝ (Fin n) → EReal := fun y => deltaFn y.1 (φ y.1).toReal
      have hf : ∀ y : idx, f y ∈ CvxClass n := fun y => deltaFn_mem_cvxClass y.1 (φ y.1).toReal
      have hTenv := orderReversingInvolution_convexEnvelopeInf hT hf
      rw [convexEnvelopeInf_deltaFn_proper hφ hprop] at hTenv
      rw [congrFun hTenv x]
      let p : EuclideanSpace ℝ (Fin n) := matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀
      -- Compare both sides as iSup over y : idx
      have hterm : ∀ y : idx,
          T (f y) x = (c₁ : EReal) * (((inner ℝ p y.1 : ℝ) : EReal) - φ y.1) +
            ((inner ℝ v₁ x + c₀ : ℝ) : EReal) := by
        intro y
        rw [hrep y.1 (φ y.1).toReal x]
        have hφy : φ y.1 = ((φ y.1).toReal : EReal) := (EReal.coe_toReal y.2 (hprop.1 y.1)).symm
        conv_rhs => rw [hφy]
        rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        have hinner : c₁ * inner ℝ p y.1 = inner ℝ (matMulVec B y.1) x + inner ℝ v₀ y.1 := by
          dsimp only [p]
          rw [inner_add_left, smul_matMulVec, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          rw [real_inner_comm y.1 (matMulVec Bᵀ x), ← inner_matMulVec_left B y.1 x]
          field_simp [hc₁.ne']
        rw [inner_add_left]
        linarith
      have hleg_eq : euclideanLegendre φ p =
          ⨆ y : idx, (((inner ℝ p y.1 : ℝ) : EReal) - φ y.1) := by
        rw [euclideanLegendre_eq_iSup]
        apply le_antisymm
        · refine iSup_le fun y => ?_
          by_cases hy : φ y = ⊤
          · rw [hy, EReal.sub_top]; exact bot_le
          · exact le_iSup (fun z : idx => ((inner ℝ p z.1 : ℝ) : EReal) - φ z.1) ⟨y, hy⟩
        · exact iSup_le fun y => le_iSup (fun z => ((inner ℝ p z : ℝ) : EReal) - φ z) y.1
      rw [hleg_eq]
      -- Pull positive scalar c₁ and finite constant out of iSup
      obtain ⟨y₀, hy₀⟩ := hprop.2
      have hne_idx : Nonempty idx := ⟨⟨y₀, hy₀⟩⟩
      let g : idx → EReal := fun y => ((inner ℝ p y.1 : ℝ) : EReal) - φ y.1
      have hmul_sup : (c₁ : EReal) * (⨆ y : idx, g y) = ⨆ y : idx, (c₁ : EReal) * g y := by
        apply le_antisymm
        · rcases eq_or_ne (⨆ y : idx, g y) ⊤ with hS | hS
          · rw [hS, EReal.coe_mul_top_of_pos hc₁]
            by_contra hlt
            push Not at hlt
            have hne_top : (⨆ y : idx, (c₁ : EReal) * g y) ≠ ⊤ := ne_top_of_lt hlt
            have hne_bot : (⨆ y : idx, (c₁ : EReal) * g y) ≠ ⊥ := by
              have h0 : (c₁ : EReal) * g ⟨y₀, hy₀⟩ ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub, ← EReal.coe_mul]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0 (le_iSup (fun y => (c₁ : EReal) * g y) ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, (c₁ : EReal) * g y) to ℝ using ⟨hne_top, hne_bot⟩ with M hM
            have hle_div : (⨆ y : idx, g y) ≤ ((M / c₁ : ℝ) : EReal) := by
              refine iSup_le fun y => ?_
              have hy_le : (c₁ : EReal) * g y ≤ (M : EReal) := by
                rw [hM]; exact le_iSup (fun z => (c₁ : EReal) * g z) y
              dsimp only [g] at hy_le ⊢
              rw [← EReal.coe_toReal y.2 (hprop.1 y.1), ← EReal.coe_sub] at hy_le ⊢
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hy_le
              rw [EReal.coe_le_coe_iff]
              exact (le_div_iff₀' hc₁).mpr hy_le
            rw [hS] at hle_div
            exact not_le.mpr (EReal.coe_lt_top (M / c₁)) hle_div
          · have hne_bot : (⨆ y : idx, g y) ≠ ⊥ := by
              have h0 : g ⟨y₀, hy₀⟩ ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0 (le_iSup g ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, g y) to ℝ using ⟨hS, hne_bot⟩ with S hS_eq
            rw [← EReal.coe_mul]
            by_contra hlt
            push Not at hlt
            have hne_top' : (⨆ y : idx, (c₁ : EReal) * g y) ≠ ⊤ := ne_top_of_lt hlt
            have hne_bot' : (⨆ y : idx, (c₁ : EReal) * g y) ≠ ⊥ := by
              have h0 : (c₁ : EReal) * g ⟨y₀, hy₀⟩ ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub, ← EReal.coe_mul]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0 (le_iSup (fun y => (c₁ : EReal) * g y) ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, (c₁ : EReal) * g y) to ℝ using ⟨hne_top', hne_bot'⟩ with M hM
            have hM_lt : M < c₁ * S := EReal.coe_lt_coe_iff.mp (hM ▸ hlt)
            have hle_div : (⨆ y : idx, g y) ≤ ((M / c₁ : ℝ) : EReal) := by
              refine iSup_le fun y => ?_
              have hy_le : (c₁ : EReal) * g y ≤ (M : EReal) := by
                rw [hM]; exact le_iSup (fun z => (c₁ : EReal) * g z) y
              dsimp only [g] at hy_le ⊢
              rw [← EReal.coe_toReal y.2 (hprop.1 y.1), ← EReal.coe_sub] at hy_le ⊢
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hy_le
              rw [EReal.coe_le_coe_iff]
              exact (le_div_iff₀' hc₁).mpr hy_le
            rw [← hS_eq, EReal.coe_le_coe_iff] at hle_div
            have : c₁ * S ≤ M := (le_div_iff₀' hc₁).mp hle_div
            linarith
        · refine iSup_le fun y => ?_
          exact ereal_coe_mul_le_mul hc₁.le (le_iSup g y)
      have hadd_sup : (⨆ y : idx, (c₁ : EReal) * g y) + ((inner ℝ v₁ x + c₀ : ℝ) : EReal) =
          ⨆ y : idx, ((c₁ : EReal) * g y + ((inner ℝ v₁ x + c₀ : ℝ) : EReal)) := by
        let K : ℝ := inner ℝ v₁ x + c₀
        apply le_antisymm
        · rcases eq_or_ne (⨆ y : idx, (c₁ : EReal) * g y) ⊤ with hS | hS
          · rw [hS, EReal.top_add_coe]
            by_contra hlt
            push Not at hlt
            have hne_top' : (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) ≠ ⊤ := ne_top_of_lt hlt
            have hne_bot' : (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) ≠ ⊥ := by
              have h0 : (c₁ : EReal) * g ⟨y₀, hy₀⟩ + (K : EReal) ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub, ← EReal.coe_mul,
                  ← EReal.coe_add]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0
                (le_iSup (fun y => (c₁ : EReal) * g y + (K : EReal)) ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) to ℝ
              using ⟨hne_top', hne_bot'⟩ with M hM
            have hle_sub : (⨆ y : idx, (c₁ : EReal) * g y) ≤ ((M - K : ℝ) : EReal) := by
              refine iSup_le fun y => ?_
              have hy_le : (c₁ : EReal) * g y + (K : EReal) ≤ (M : EReal) := by
                rw [hM]; exact le_iSup (fun z => (c₁ : EReal) * g z + (K : EReal)) y
              dsimp only [g] at hy_le ⊢
              rw [← EReal.coe_toReal y.2 (hprop.1 y.1), ← EReal.coe_sub, ← EReal.coe_mul] at hy_le ⊢
              rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy_le
              rw [EReal.coe_le_coe_iff]
              linarith
            rw [hS] at hle_sub
            exact not_le.mpr (EReal.coe_lt_top (M - K)) hle_sub
          · have hne_bot : (⨆ y : idx, (c₁ : EReal) * g y) ≠ ⊥ := by
              have h0 : (c₁ : EReal) * g ⟨y₀, hy₀⟩ ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub, ← EReal.coe_mul]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0 (le_iSup (fun y => (c₁ : EReal) * g y) ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, (c₁ : EReal) * g y) to ℝ using ⟨hS, hne_bot⟩ with S hS_eq
            rw [← EReal.coe_add]
            by_contra hlt
            push Not at hlt
            have hne_top' : (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) ≠ ⊤ := ne_top_of_lt hlt
            have hne_bot' : (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) ≠ ⊥ := by
              have h0 : (c₁ : EReal) * g ⟨y₀, hy₀⟩ + (K : EReal) ≠ ⊥ := by
                dsimp only [g]
                rw [← EReal.coe_toReal hy₀ (hprop.1 y₀), ← EReal.coe_sub, ← EReal.coe_mul,
                  ← EReal.coe_add]
                exact EReal.coe_ne_bot _
              exact ne_bot_of_le_ne_bot h0
                (le_iSup (fun y => (c₁ : EReal) * g y + (K : EReal)) ⟨y₀, hy₀⟩)
            lift (⨆ y : idx, ((c₁ : EReal) * g y + (K : EReal))) to ℝ
              using ⟨hne_top', hne_bot'⟩ with M hM
            have hM_lt : M < S + K := EReal.coe_lt_coe_iff.mp (hM ▸ hlt)
            have hle_sub : (⨆ y : idx, (c₁ : EReal) * g y) ≤ ((M - K : ℝ) : EReal) := by
              refine iSup_le fun y => ?_
              have hy_le : (c₁ : EReal) * g y + (K : EReal) ≤ (M : EReal) := by
                rw [hM]; exact le_iSup (fun z => (c₁ : EReal) * g z + (K : EReal)) y
              dsimp only [g] at hy_le ⊢
              rw [← EReal.coe_toReal y.2 (hprop.1 y.1), ← EReal.coe_sub, ← EReal.coe_mul] at hy_le ⊢
              rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy_le
              rw [EReal.coe_le_coe_iff]
              linarith
            rw [← hS_eq, EReal.coe_le_coe_iff] at hle_sub
            linarith
        · refine iSup_le fun y => ?_
          exact add_le_add (le_iSup (fun z => (c₁ : EReal) * g z) y) le_rfl
      rw [hmul_sup, hadd_sup]
      congr 1 with y
      exact hterm y

/-! ### Lemma C.4: Symmetry of `B`, `c₁ = 1`, and `v₀ = v₁` -/

private lemma euclideanLegendre_affineFn {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    euclideanLegendre (affineFn a s) = deltaFn a (-s) := by
  ext p
  rw [euclideanLegendre_eq_iSup]
  by_cases hp : p = a
  · subst hp
    rw [deltaFn_self]
    apply le_antisymm
    · refine iSup_le fun y => ?_
      simp only [affineFn, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · have h0 := le_iSup (fun y => ((inner ℝ p y : ℝ) : EReal) - affineFn p s y) 0
      simpa [affineFn] using h0
  · rw [deltaFn_ne hp]
    refine top_unique ?_
    by_contra hlt
    push Not at hlt
    have hne_top : (⨆ y, ((inner ℝ p y : ℝ) : EReal) - affineFn a s y) ≠ ⊤ := ne_top_of_lt hlt
    have hne_bot : (⨆ y, ((inner ℝ p y : ℝ) : EReal) - affineFn a s y) ≠ ⊥ := by
      have h0 := le_iSup (fun y => ((inner ℝ p y : ℝ) : EReal) - affineFn a s y) 0
      simp only [inner_zero_right, affineFn, zero_add] at h0
      exact ne_bot_of_le_ne_bot (by rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _) h0
    lift (⨆ y, ((inner ℝ p y : ℝ) : EReal) - affineFn a s y) to ℝ
      using ⟨hne_top, hne_bot⟩ with M hM
    have hpos : 0 < ‖p - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
    let t : ℝ := (|M + s| + 1) / ‖p - a‖ ^ 2
    have hle := le_iSup (fun y => ((inner ℝ p y : ℝ) : EReal) - affineFn a s y) (t • (p - a))
    rw [← hM, affineFn, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have hinner : inner ℝ p (t • (p - a)) - inner ℝ a (t • (p - a)) = t * ‖p - a‖ ^ 2 := by
      rw [← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
    have hval : t * ‖p - a‖ ^ 2 = |M + s| + 1 := div_mul_cancel₀ _ hpos.ne'
    have habs : M + s ≤ |M + s| := le_abs_self _
    linarith

/-- **Lemma C.4** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 133–143):
If `T (deltaFn z c) x = ⟪B z + v₁, x⟫ + ⟪v₀, z⟫ - c₁ c + c₀` with `c₁ > 0` and `B` invertible,
then `B` is symmetric (`Bᵀ = B`), `c₁ = 1`, `v₀ = v₁`, and
`(T φ) x = φ^*(B x + v₀) + ⟪v₀, x⟫ + c₀` for all `φ ∈ CvxClass n`. -/
theorem orderReversingInvolution_symm_of_deltaFn_rep {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {c₀ c₁ : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {v₀ v₁ : EuclideanSpace ℝ (Fin n)}
    (hc₁ : 0 < c₁) (hB : IsUnit B.det)
    (hrep : ∀ (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      T (deltaFn z c) x =
        ((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal)) :
    Bᵀ = B ∧ c₁ = 1 ∧ v₀ = v₁ ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → EReal}, φ ∈ CvxClass n →
        ∀ x : EuclideanSpace ℝ (Fin n),
          T φ x = euclideanLegendre φ (matMulVec B x + v₀) +
            ((inner ℝ v₀ x + c₀ : ℝ) : EReal) := by
  have hBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hBt_mul : Bᵀ * Bᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Bᵀ hBt
  have hBt_inv_mul : Bᵀ⁻¹ * Bᵀ = 1 := Matrix.nonsing_inv_mul Bᵀ hBt
  -- Step 1: evaluate T (affineFn a C) via Lemma C.3
  have hT_affine : ∀ (a : EuclideanSpace ℝ (Fin n)) (C : ℝ),
      T (affineFn a C) = deltaFn (matMulVec Bᵀ⁻¹ (c₁ • a - v₀))
        (c₀ - c₁ * C + inner ℝ v₁ (matMulVec Bᵀ⁻¹ (c₁ • a - v₀))) := by
    intro a C
    ext x
    rw [orderReversingInvolution_of_deltaFn_rep hT hc₁ hB hrep (affineFn_mem_cvxClass a C) x,
      euclideanLegendre_affineFn a C]
    let z : EuclideanSpace ℝ (Fin n) := matMulVec Bᵀ⁻¹ (c₁ • a - v₀)
    have hiff : matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀ = a ↔ x = z := by
      constructor
      · intro h
        have h1 : matMulVec Bᵀ x + v₀ = c₁ • a := by
          have hsmul := congrArg (fun u => c₁ • u) h
          simp only [smul_add, smul_matMulVec, smul_smul,
            mul_inv_cancel₀ hc₁.ne', one_smul] at hsmul
          exact hsmul
        have h2 : matMulVec Bᵀ x = c₁ • a - v₀ := eq_sub_of_add_eq h1
        have h3 := congrArg (matMulVec Bᵀ⁻¹) h2
        rw [← matMulVec_mul, hBt_inv_mul, matMulVec_one] at h3
        exact h3
      · rintro rfl
        rw [smul_matMulVec, ← matMulVec_mul, hBt_mul, matMulVec_one, smul_sub, smul_smul,
          inv_mul_cancel₀ hc₁.ne', one_smul, sub_add_cancel]
    by_cases hx : x = z
    · subst hx
      rw [hiff.mpr rfl, deltaFn_self, deltaFn_self, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      ring
    · have hne : matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀ ≠ a := fun h => hx (hiff.mp h)
      rw [deltaFn_ne hne, deltaFn_ne hx, EReal.coe_mul_top_of_pos hc₁, EReal.top_add_coe]
  -- Step 2: test T(T(affineFn 0 C)) = affineFn 0 C to get c₁ = 1 and v₁ = B (Bᵀ)⁻¹ v₀
  have hTT_const : ∀ (C : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      C = inner ℝ (-matMulVec B (matMulVec Bᵀ⁻¹ v₀) + v₁) x +
        inner ℝ v₀ (-matMulVec Bᵀ⁻¹ v₀) -
        c₁ * (c₀ - c₁ * C - inner ℝ v₁ (matMulVec Bᵀ⁻¹ v₀)) + c₀ := by
    intro C x
    have hinv := congrFun (hT.2.1 (affineFn_mem_cvxClass 0 C)) x
    rw [hT_affine 0 C] at hinv
    simp only [smul_zero, zero_sub,
      show matMulVec Bᵀ⁻¹ (-v₀) = -matMulVec Bᵀ⁻¹ v₀ from by
        have := matMulVec_smul Bᵀ⁻¹ (-1) v₀; simpa using this] at hinv
    rw [hrep (-matMulVec Bᵀ⁻¹ v₀) (c₀ - c₁ * C + inner ℝ v₁ (-matMulVec Bᵀ⁻¹ v₀)) x] at hinv
    have hBneg : matMulVec B (-matMulVec Bᵀ⁻¹ v₀) = -matMulVec B (matMulVec Bᵀ⁻¹ v₀) := by
      have := matMulVec_smul B (-1) (matMulVec Bᵀ⁻¹ v₀); simpa using this
    rw [hBneg, inner_neg_right, inner_neg_right] at hinv
    simp only [affineFn, inner_zero_left, zero_add, EReal.coe_eq_coe_iff] at hinv
    rw [inner_neg_right]
    linarith
  have hc₁_eq : c₁ = 1 := by
    have h0 := hTT_const 0 0
    have h1 := hTT_const 1 0
    have hsq : c₁ ^ 2 = 1 := by nlinarith
    nlinarith
  subst hc₁_eq
  have hv₁_eq : v₁ = matMulVec B (matMulVec Bᵀ⁻¹ v₀) := by
    have hlin : ∀ x : EuclideanSpace ℝ (Fin n),
        inner ℝ (-matMulVec B (matMulVec Bᵀ⁻¹ v₀) + v₁) x = 0 := by
      intro x
      have hx := hTT_const 0 x
      have h0 := hTT_const 0 0
      simp only [inner_zero_right] at h0
      linarith
    have hself := hlin (-matMulVec B (matMulVec Bᵀ⁻¹ v₀) + v₁)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
    exact eq_of_sub_eq_zero (by rw [← hself]; abel)
  -- Step 3: test T(T(affineFn a 0)) = affineFn a 0 to get Bᵀ = B and v₀ = v₁
  have hB_symm : Bᵀ = B := by
    have hmat_id : ∀ a : EuclideanSpace ℝ (Fin n), matMulVec (B * Bᵀ⁻¹) a = a := by
      intro a
      have hinv := hT.2.1 (affineFn_mem_cvxClass a 0)
      rw [hT_affine a 0] at hinv
      simp only [one_smul, mul_zero, sub_zero] at hinv
      have haff : affineFn (matMulVec B (matMulVec Bᵀ⁻¹ (a - v₀)) + v₁)
          (inner ℝ v₀ (matMulVec Bᵀ⁻¹ (a - v₀)) -
            1 * (c₀ + inner ℝ v₁ (matMulVec Bᵀ⁻¹ (a - v₀))) + c₀) = affineFn a 0 := by
        ext x
        rw [← hinv, hrep]
        simp only [affineFn, EReal.coe_eq_coe_iff]
        ring
      have hslope := (eq_of_affineFn_eq_affineFn haff).1
      rw [matMulVec_sub, matMulVec_sub, hv₁_eq, sub_add_cancel, ← matMulVec_mul] at hslope
      exact hslope
    have hBBt : B * Bᵀ⁻¹ = 1 := by
      ext i j
      let ej : EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single j 1)
      have h := congrArg (fun v => EuclideanSpace.equiv (Fin n) ℝ v i) (hmat_id ej)
      simp only [matMulVec, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct,
        ej, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h
      simpa [Matrix.one_apply] using h
    have := congrArg (fun M => M * Bᵀ) hBBt
    rw [Matrix.mul_assoc, hBt_inv_mul, Matrix.mul_one, Matrix.one_mul] at this
    exact this.symm
  have hv₀_eq : v₀ = v₁ := by
    have hBBt : B * Bᵀ⁻¹ = 1 := by
      rw [hB_symm]
      exact Matrix.mul_nonsing_inv B hB
    rw [hv₁_eq, ← matMulVec_mul, hBBt, matMulVec_one]
  refine ⟨hB_symm, rfl, hv₀_eq, fun {φ} hφ x => ?_⟩
  rw [orderReversingInvolution_of_deltaFn_rep hT hc₁ hB hrep hφ x]
  simp only [inv_one, one_smul, EReal.coe_one, one_mul, hB_symm, hv₀_eq]

end AnalysisBase.Convex
