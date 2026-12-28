/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Duality, reflexivity, and uniform convexity of quotient spaces

This module proves the four results of Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011), Chapter 11, Section 11.2 (pp. 353–355) concerning quotients of
normed and Banach spaces by closed subspaces:

* `AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry` (**Brezis, Proposition
  11.9**): for a closed subspace `M` of a real normed space `E`, the adjoint
  `M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E` of the canonical quotient map
  `M.mkQL : E →L[ℝ] E ⧸ M` is a linear isometry with range equal to the annihilator
  `M.orthogonalBilin (topDualPairing ℝ E).flip`, inducing a linear isometric equivalence
  `StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip`.
* `AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry` (**Brezis, Proposition
  11.10**): for a closed subspace `M` of a real normed space `E`, the restriction map
  `M.subtypeL.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ M` has kernel
  `M.orthogonalBilin (topDualPairing ℝ E).flip` and descends to a linear isometric equivalence
  `(StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip) ≃ₗᵢ[ℝ] StrongDual ℝ M`.
* `AnalysisBase.FunctionalAnalysis.reflexive_quotient` (**Brezis, Proposition 11.11**): the
  quotient `E ⧸ M` of a reflexive real normed space `E` by a closed subspace `M` is reflexive.
* `AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient` (**Brezis, Proposition 11.12**):
  the quotient `E ⧸ M` of a uniformly convex real normed space `E` by a closed subspace `M` is
  uniformly convex.
-/

open Filter Function Metric Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-- The adjoint `M.mkQL.precomp ℝ` of the quotient projection `M.mkQL : E →L[ℝ] E ⧸ M` preserves
norms. -/
private lemma norm_precomp_mkQL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) (f : StrongDual ℝ (E ⧸ M)) :
    ‖(M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E) f‖ = ‖f‖ := by
  change ‖f.comp M.mkQL‖ = ‖f‖
  refine le_antisymm ?_ ?_
  · refine (f.comp M.mkQL).opNorm_le_bound (norm_nonneg f) fun x => ?_
    calc
      ‖(f.comp M.mkQL) x‖ = ‖f (Submodule.Quotient.mk x)‖ := rfl
      _ ≤ ‖f‖ * ‖(Submodule.Quotient.mk x : E ⧸ M)‖ := f.le_opNorm _
      _ ≤ ‖f‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le M x) (norm_nonneg f)
  · refine f.opNorm_le_bound (norm_nonneg (f.comp M.mkQL)) fun q => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases h0 : ‖f.comp M.mkQL‖ = 0
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
      have hfx : (f.comp M.mkQL) x = 0 := by
        have := (f.comp M.mkQL).le_opNorm x
        rw [h0, zero_mul, norm_le_zero_iff] at this
        exact this
      have hfq : f (Submodule.Quotient.mk x) = 0 := hfx
      rw [hfq, norm_zero, h0, zero_mul, zero_add]
      exact hε.le
    · have hpos : 0 < ‖f.comp M.mkQL‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hδ : 0 < ε / ‖f.comp M.mkQL‖ := div_pos hε hpos
      obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt q hδ
      calc
        ‖f (Submodule.Quotient.mk x)‖ = ‖(f.comp M.mkQL) x‖ := rfl
        _ ≤ ‖f.comp M.mkQL‖ * ‖x‖ := (f.comp M.mkQL).le_opNorm x
        _ ≤ ‖f.comp M.mkQL‖ * (‖(Submodule.Quotient.mk x : E ⧸ M)‖ + ε / ‖f.comp M.mkQL‖) :=
          mul_le_mul_of_nonneg_left hx.le hpos.le
        _ = ‖f.comp M.mkQL‖ * ‖(Submodule.Quotient.mk x : E ⧸ M)‖ + ε := by
          rw [mul_add, mul_div_cancel₀ ε hpos.ne']

/-- **Brezis, Proposition 11.9.** Let `M` be a closed subspace of a real normed space `E` and let
`M.mkQL : E →L[ℝ] E ⧸ M` be the canonical quotient map. Then the adjoint
`M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E` has range equal to the annihilator
`M.orthogonalBilin (topDualPairing ℝ E).flip`, preserves norms, and induces a linear isometric
equivalence `StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip`. -/
theorem quotient_dual_annihilator_isometry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    (M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E).range =
      M.orthogonalBilin (topDualPairing ℝ E).flip ∧
    (∀ f : StrongDual ℝ (E ⧸ M),
      ‖(M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E) f‖ = ‖f‖) ∧
    ∃ e : StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip,
      ∀ f : StrongDual ℝ (E ⧸ M), (e f : StrongDual ℝ E) = f.comp M.mkQL := by
  have _ := hM
  let πStar : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E := M.mkQL.precomp ℝ
  have hmem : ∀ f : StrongDual ℝ (E ⧸ M),
      πStar f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro f x hx
    change f (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
  have hrange : πStar.range = M.orthogonalBilin (topDualPairing ℝ E).flip := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact hmem f
    · intro g hg
      have hker : M ≤ LinearMap.ker g.toLinearMap := by
        intro x hx
        exact hg x hx
      refine ⟨M.liftQL g hker, ?_⟩
      ext x
      rfl
  have hnorm : ∀ f : StrongDual ℝ (E ⧸ M), ‖πStar f‖ = ‖f‖ :=
    norm_precomp_mkQL M
  let toAnn : StrongDual ℝ (E ⧸ M) →ₗ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip :=
    πStar.toLinearMap.codRestrict (M.orthogonalBilin (topDualPairing ℝ E).flip) hmem
  let invAnn : M.orthogonalBilin (topDualPairing ℝ E).flip →ₗ[ℝ] StrongDual ℝ (E ⧸ M) :=
    { toFun := fun g => M.liftQL g.1 (fun x hx => g.2 x hx)
      map_add' := fun g₁ g₂ => by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
        rfl
      map_smul' := fun c g => by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
        rfl }
  let eLin : StrongDual ℝ (E ⧸ M) ≃ₗ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip :=
    { toAnn with
      invFun := invAnn
      left_inv := fun f => by
        ext q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
        rfl
      right_inv := fun g => by
        ext x
        rfl }
  let e : StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip :=
    { eLin with
      norm_map' := fun f => hnorm f }
  exact ⟨hrange, hnorm, ⟨e, fun _ => rfl⟩⟩

/-- **Brezis, Proposition 11.10.** Let `M` be a closed subspace of a real normed space `E` and let
`M.subtypeL.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ M` be the restriction map `f ↦ f|_M`.
Then its kernel is the annihilator `M.orthogonalBilin (topDualPairing ℝ E).flip`, the quotient norm
of `Submodule.Quotient.mk f` in `StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip`
equals `‖f.comp M.subtypeL‖` for all `f : StrongDual ℝ E`, and restriction descends to a linear
isometric equivalence
`(StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip) ≃ₗᵢ[ℝ] StrongDual ℝ M`. -/
theorem subspace_dual_quotient_isometry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    (M.subtypeL.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ M).ker =
      M.orthogonalBilin (topDualPairing ℝ E).flip ∧
    (∀ f : StrongDual ℝ E,
      ‖(Submodule.Quotient.mk f :
          StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip)‖ =
        ‖f.comp M.subtypeL‖) ∧
    ∃ e : (StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip) ≃ₗᵢ[ℝ]
        StrongDual ℝ M,
      ∀ f : StrongDual ℝ E, e (Submodule.Quotient.mk f) = f.comp M.subtypeL := by
  have _ := hM
  let T : StrongDual ℝ E →L[ℝ] StrongDual ℝ M := M.subtypeL.precomp ℝ
  let Mp : Submodule ℝ (StrongDual ℝ E) := M.orthogonalBilin (topDualPairing ℝ E).flip
  have hker : T.ker = Mp := by
    ext f
    constructor
    · intro hf x hx
      have h0 : (f.comp M.subtypeL) ⟨x, hx⟩ = 0 := by
        rw [show f.comp M.subtypeL = 0 from hf]
        rfl
      exact h0
    · intro hf
      change f.comp M.subtypeL = 0
      ext ⟨x, hx⟩
      exact hf x hx
  have hnorm : ∀ f : StrongDual ℝ E,
      ‖(Submodule.Quotient.mk f : StrongDual ℝ E ⧸ Mp)‖ = ‖f.comp M.subtypeL‖ := by
    intro f
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq M (f.comp M.subtypeL)
      have hfg_mem : f - g ∈ Mp := by
        intro x hx
        have hgx : g x = f x := hg_ext ⟨x, hx⟩
        simp [hgx]
      have hmk_eq : (Submodule.Quotient.mk f : StrongDual ℝ E ⧸ Mp) = Submodule.Quotient.mk g :=
        (Submodule.Quotient.eq Mp).mpr hfg_mem
      rw [hmk_eq, ← hg_norm]
      exact Submodule.Quotient.norm_mk_le Mp g
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hmk, hg_lt⟩ :=
        Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk f : StrongDual ℝ E ⧸ Mp) hε
      have hgf_mem : g - f ∈ Mp := (Submodule.Quotient.eq Mp).mp hmk
      have hcomp_eq : f.comp M.subtypeL = g.comp M.subtypeL := by
        ext ⟨x, hx⟩
        have h0 : g x - f x = 0 := hgf_mem x hx
        change f x = g x
        linarith
      have hcomp_le : ‖f.comp M.subtypeL‖ ≤ ‖g‖ := by
        rw [hcomp_eq]
        refine (g.comp M.subtypeL).opNorm_le_bound (norm_nonneg g) fun x => ?_
        exact g.le_opNorm x.1
      exact hcomp_le.trans hg_lt.le
  let liftT : (StrongDual ℝ E ⧸ Mp) →ₗ[ℝ] StrongDual ℝ M :=
    Mp.liftQ T.toLinearMap hker.ge
  have hbij : Bijective liftT := by
    refine ⟨?_, ?_⟩
    · rintro q₁ q₂ hq
      obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective Mp q₁
      obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective Mp q₂
      refine (Submodule.Quotient.eq Mp).mpr ?_
      rw [← hker]
      exact sub_eq_zero.mpr hq
    · intro φ
      obtain ⟨f, hf_ext, -⟩ := exists_extension_norm_eq M φ
      refine ⟨Submodule.Quotient.mk f, ?_⟩
      ext x
      exact hf_ext x
  let eLin : (StrongDual ℝ E ⧸ Mp) ≃ₗ[ℝ] StrongDual ℝ M :=
    LinearEquiv.ofBijective liftT hbij
  have heLin_mk : ∀ f : StrongDual ℝ E, eLin (Submodule.Quotient.mk f) = f.comp M.subtypeL := by
    intro f
    rfl
  let e : (StrongDual ℝ E ⧸ Mp) ≃ₗᵢ[ℝ] StrongDual ℝ M :=
    { eLin with
      norm_map' := fun q => by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective Mp q
        exact (hnorm f).symm }
  exact ⟨hker, hnorm, ⟨e, heLin_mk⟩⟩

/-- **Brezis, Proposition 11.11.** If `E` is a reflexive real normed space and `M` is a closed
subspace of `E`, then the quotient space `E ⧸ M` is reflexive. -/
theorem reflexive_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E ⧸ M)) := by
  intro Φ
  obtain ⟨-, -, ⟨e, he⟩⟩ := quotient_dual_annihilator_isometry M hM
  let Mp : Submodule ℝ (StrongDual ℝ E) := M.orthogonalBilin (topDualPairing ℝ E).flip
  let Φ₀ : StrongDual ℝ Mp := Φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨Ψ, hΨ_ext, -⟩ := exists_extension_norm_eq Mp Φ₀
  obtain ⟨x, hx⟩ := hE Ψ
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change f (Submodule.Quotient.mk x) = Φ f
  have hΨ_eval : Ψ (e f).1 = (e f).1 x := by
    have := congr_arg (fun Λ : StrongDual ℝ (StrongDual ℝ E) => Λ (e f).1) hx
    simpa [NormedSpace.inclusionInDoubleDual] using this.symm
  have hΨ_ext_f : Ψ (e f).1 = Φ₀ (e f) := hΨ_ext (e f)
  have hΦ₀_f : Φ₀ (e f) = Φ f := by
    change Φ (e.symm (e f)) = Φ f
    rw [e.symm_apply_apply]
  have hef_x : (e f).1 x = f (Submodule.Quotient.mk x) := by
    rw [he f]
    rfl
  rw [← hef_x, ← hΨ_eval, hΨ_ext_f, hΦ₀_f]

/-- **Brezis, Proposition 11.12.** If `E` is a uniformly convex real normed space and `M` is a
closed subspace of `E`, then the quotient space `E ⧸ M` is uniformly convex. -/
theorem uniformConvexSpace_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    UniformConvexSpace (E ⧸ M) := by
  have _ := hM
  refine ⟨fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (half_pos hε)
  let δ' : ℝ := min 1 (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min one_pos (half_pos hδ_pos)
  have hδ'_le_one : δ' ≤ 1 := min_le_left 1 (δ / 2)
  have hδ'_le_half : δ' ≤ δ / 2 := min_le_right 1 (δ / 2)
  refine ⟨δ' / 2, half_pos hδ'_pos, fun x hx y hy hxy => ?_⟩
  let η : ℝ := δ' / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x hη_pos
  obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y hη_pos
  rw [hx] at ha
  rw [hy] at hb
  let r : ℝ := 1 + η
  have hr_pos : 0 < r := by positivity
  have hr_le_two : r ≤ 2 := by
    change 1 + δ' / 4 ≤ 2
    linarith
  let u : E := r⁻¹ • a
  let v : E := r⁻¹ • b
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_one₀ hr_pos).mpr ha.le
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_one₀ hr_pos).mpr hb.le
  have hab_diff : ε ≤ ‖a - b‖ :=
    hxy.trans (Submodule.Quotient.norm_mk_le M (a - b))
  have huv_diff : ε / 2 ≤ ‖u - v‖ := by
    have h_eq : u - v = r⁻¹ • (a - b) := (smul_sub r⁻¹ a b).symm
    rw [h_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc
      ε / 2 = 2⁻¹ * ε := by ring
      _ ≤ r⁻¹ * ε :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ two_pos hr_pos).mpr hr_le_two) hε.le
      _ ≤ r⁻¹ * ‖a - b‖ := mul_le_mul_of_nonneg_left hab_diff (inv_nonneg.mpr hr_pos.le)
  have huv_sum : ‖u + v‖ ≤ 2 - δ := hδ hu_norm hv_norm huv_diff
  have hab_sum : ‖a + b‖ ≤ r * (2 - δ) := by
    have h_eq : a + b = r • (u + v) := by
      simp [u, v, ← smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [h_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul_of_nonneg_left huv_sum hr_pos.le
  have hprod_pos : 0 ≤ η * δ := mul_nonneg hη_pos.le hδ_pos.le
  calc
    ‖(Submodule.Quotient.mk a : E ⧸ M) + Submodule.Quotient.mk b‖
        = ‖(Submodule.Quotient.mk (a + b) : E ⧸ M)‖ := rfl
    _ ≤ ‖a + b‖ := Submodule.Quotient.norm_mk_le M (a + b)
    _ ≤ r * (2 - δ) := hab_sum
    _ = 2 - δ + 2 * η - η * δ := by change (1 + η) * (2 - δ) = _; ring
    _ ≤ 2 - δ' / 2 := by
      change 2 - δ + 2 * (δ' / 4) - η * δ ≤ 2 - δ' / 2
      linarith

end AnalysisBase.FunctionalAnalysis
