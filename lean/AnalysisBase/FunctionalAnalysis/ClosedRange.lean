/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The closed range theorem and surjectivity characterizations for bounded operators

This module formalizes the closed-sum distance estimate and the closed range theorem for bounded
linear operators between real Banach spaces following Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations* (2011), Sections 2.4, 2.6, and 2.7:

* `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate` (**Brezis, Corollary 2.11**): for
  closed subspaces `G, L` of a Banach space `E` with `G ⊔ L` closed, there exists `C ≥ 0` such that
  `Metric.infDist x (G ⊓ L : Set E) ≤ C * (Metric.infDist x (G : Set E) +
    Metric.infDist x (L : Set E))` for all `x : E`.
* `AnalysisBase.FunctionalAnalysis.closed_range_theorem` (**Brezis, Theorem 2.19**): for a bounded
  linear operator `A : E →L[ℝ] F` between Banach spaces `E` and `F` with Banach adjoint
  `A* = (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`, the following are equivalent:
  (i) `A.range` is closed in `F`,
  (ii) `A*.range` is closed in `StrongDual ℝ E`,
  (iii) `A.range = (A*.ker)^\perp`,
  (iv) `A*.range = (A.ker)^\perp`.
* `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below` (**Brezis, Theorem
  2.20**): `A` is surjective if and only if `A*` is bounded below
  (`∃ C > 0, ∀ v, ‖v‖ ≤ C * ‖A* v‖`), if and only if `A*.ker = ⊥` and `A*.range` is closed.
* `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below` (**Brezis, Theorem
  2.21**): `A*` is surjective if and only if `A` is bounded below (`∃ C > 0, ∀ u, ‖u‖ ≤ C * ‖A u‖`),
  if and only if `A.ker = ⊥` and `A.range` is closed.
-/

open Filter Function Metric Set Topology
open scoped BigOperators NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- If a continuous linear functional `f` on a topological vector space is bounded above by `u` on
a submodule `S`, then `f` vanishes on `S` and `0 < u`. -/
private lemma apply_eq_zero_of_lt_on_submodule {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (S : Submodule ℝ X) (f : StrongDual ℝ X) {u : ℝ}
    (hf : ∀ x ∈ S, f x < u) : (0 < u) ∧ ∀ x ∈ S, f x = 0 := by
  have hu : 0 < u := by simpa using hf 0 S.zero_mem
  refine ⟨hu, fun x hx => ?_⟩
  by_contra hfx
  have hmem : (u / f x) • x ∈ S := S.smul_mem (u / f x) hx
  have hlt := hf _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfx] at hlt
  exact lt_irrefl u hlt

/-- If a continuous linear functional `φ` on a real normed space `W` satisfies `φ v ≤ b` on the
closed unit ball (with `0 ≤ b`), then `‖φ‖ ≤ b`. -/
private lemma opNorm_le_of_le_on_unit_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : StrongDual ℝ W) {b : ℝ} (hb : 0 ≤ b) (hφ : ∀ v : W, ‖v‖ ≤ 1 → φ v ≤ b) :
    ‖φ‖ ≤ b := by
  refine φ.opNorm_le_bound hb fun v => ?_
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm_unit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have h1 : φ (‖v‖⁻¹ • v) ≤ b := hφ (‖v‖⁻¹ • v) hnorm_unit
    have h2 : φ (-(‖v‖⁻¹ • v)) ≤ b := by
      refine hφ (-(‖v‖⁻¹ • v)) ?_
      simpa only [norm_neg] using hnorm_unit
    rw [map_neg] at h2
    have habs : |φ (‖v‖⁻¹ • v)| ≤ b := abs_le.mpr ⟨by linarith, h1⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at habs
    rw [Real.norm_eq_abs, mul_comm b ‖v‖]
    exact (inv_mul_le_iff₀ hv_pos).mp habs

/-- For any subspace `N` of `StrongDual ℝ E`, its pre-annihilator is closed in `E`. -/
private lemma isClosed_orthogonalBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Submodule ℝ (StrongDual ℝ E)) :
    IsClosed (N.orthogonalBilin (topDualPairing ℝ E) : Set E) := by
  have h_eq : (N.orthogonalBilin (topDualPairing ℝ E) : Set E) = ⋂ f ∈ N, {x : E | f x = 0} := by
    ext x
    simp [Submodule.mem_orthogonalBilin]
  rw [h_eq]
  exact isClosed_biInter fun f _ => isClosed_singleton.preimage f.continuous

/-- For any subspace `M` of `E`, its annihilator is closed in `StrongDual ℝ E`. -/
private lemma isClosed_orthogonalBilin_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) :
    IsClosed (M.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E)) := by
  have h_eq :
      (M.orthogonalBilin (topDualPairing ℝ E).flip : Set (StrongDual ℝ E)) =
        ⋂ x ∈ M, {f : StrongDual ℝ E | f x = 0} := by
    ext f
    simp [Submodule.mem_orthogonalBilin]
  rw [h_eq]
  exact isClosed_biInter fun x _ =>
    isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ ℝ x).continuous

/-- For any subspace `M` of `E`, `(M^\perp)^\perp = M.topologicalClosure`. -/
private lemma biorthogonal_eq_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) :
    (M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      M.topologicalClosure := by
  refine le_antisymm ?_ ?_
  · intro x hx
    by_contra hxM
    obtain ⟨f, u, hfM, hfx⟩ :=
      geometric_hahn_banach_closed_point M.topologicalClosure.convex
        (Submodule.isClosed_topologicalClosure M) hxM
    obtain ⟨hu, hf0⟩ := apply_eq_zero_of_lt_on_submodule M.topologicalClosure f hfM
    have hf_orth : f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip := by
      intro y hy
      exact hf0 y (M.le_topologicalClosure hy)
    have hfx0 : f x = 0 := hx f hf_orth
    linarith
  · exact M.topologicalClosure_minimal Submodule.le_orthogonalBilin_flip_orthogonalBilin
      (isClosed_orthogonalBilin _)

/-- **Brezis, Corollary 2.11.** For closed subspaces `G` and `L` of a Banach space `E` whose sum
`G ⊔ L` is closed, there exists `C ≥ 0` such that for all `x : E`,
`Metric.infDist x (G ⊓ L : Set E)` is bounded by
`C * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E))`. -/
theorem closed_sum_distance_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G L : Submodule ℝ E) (hG : IsClosed (G : Set E))
    (hL : IsClosed (L : Set E)) (hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)) :
    ∃ C ≥ 0, ∀ x : E,
      Metric.infDist x (G ⊓ L : Set E) ≤
        C * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E)) := by
  have : CompleteSpace G := hG.completeSpace_coe
  have : CompleteSpace L := hL.completeSpace_coe
  have : CompleteSpace (G ⊔ L : Submodule ℝ E) := hGL.completeSpace_coe
  let T₀ : G × L →L[ℝ] E :=
    G.subtypeL.comp (ContinuousLinearMap.fst ℝ G L) +
      L.subtypeL.comp (ContinuousLinearMap.snd ℝ G L)
  let T : G × L →L[ℝ] (G ⊔ L : Submodule ℝ E) :=
    T₀.codRestrict (G ⊔ L) fun p => Submodule.add_mem_sup p.1.2 p.2.2
  have hsurj : Surjective T := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
    ext
    rfl
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := T.exists_preimage_norm_le hsurj
  refine ⟨1 + C₀, by positivity, fun x => ?_⟩
  have h_pt : ∀ a ∈ G, ∀ b ∈ L,
      Metric.infDist x (G ⊓ L : Set E) ≤ (1 + C₀) * (dist x a + dist x b) := by
    intro a ha b hb
    have hab : a - b ∈ G ⊔ L := Submodule.sub_mem_sup ha hb
    obtain ⟨p, hxy, hnorm⟩ := hC₀ ⟨a - b, hab⟩
    let a' : E := p.1.1
    let b' : E := p.2.1
    have ha' : a' ∈ G := p.1.2
    have hb' : b' ∈ L := p.2.2
    have hab' : a' + b' = a - b := congr_arg Subtype.val hxy
    have ha'_norm : ‖a'‖ ≤ C₀ * ‖a - b‖ := (le_max_left ‖p.1‖ ‖p.2‖).trans hnorm
    have hmem_inf : a - a' ∈ (G ⊓ L : Set E) := by
      refine ⟨G.sub_mem ha ha', ?_⟩
      have heq : a - a' = b + b' := by
        calc a - a' = (a - b) - a' + b := by abel
          _ = (a' + b') - a' + b := by rw [← hab']
          _ = b + b' := by abel
      rw [heq]
      exact L.add_mem hb hb'
    have hdist_le : Metric.infDist x (G ⊓ L : Set E) ≤ dist x (a - a') :=
      Metric.infDist_le_dist_of_mem hmem_inf
    have hab_bound : ‖a - b‖ ≤ dist x a + dist x b := by
      rw [← dist_eq_norm, dist_comm x a]
      exact dist_triangle a x b
    have h_tri : dist x (a - a') ≤ (1 + C₀) * (dist x a + dist x b) := by
      calc dist x (a - a') = ‖(x - a) + a'‖ := by
            rw [dist_eq_norm]
            congr 1
            abel
        _ ≤ ‖x - a‖ + ‖a'‖ := norm_add_le (x - a) a'
        _ = dist x a + ‖a'‖ := by rw [dist_eq_norm]
        _ ≤ dist x a + C₀ * ‖a - b‖ := by gcongr
        _ ≤ dist x a + C₀ * (dist x a + dist x b) := by gcongr
        _ ≤ (dist x a + dist x b) + C₀ * (dist x a + dist x b) := by
            gcongr
            exact le_add_of_nonneg_right dist_nonneg
        _ = (1 + C₀) * (dist x a + dist x b) := by ring
    exact hdist_le.trans h_tri
  have hG_ne : (G : Set E).Nonempty := ⟨0, G.zero_mem⟩
  have hL_ne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * (1 + C₀)) := by positivity
  have ha_lt : Metric.infDist x (G : Set E) < Metric.infDist x (G : Set E) + ε / (2 * (1 + C₀)) :=
    lt_add_of_pos_right _ hε'
  have hb_lt : Metric.infDist x (L : Set E) < Metric.infDist x (L : Set E) + ε / (2 * (1 + C₀)) :=
    lt_add_of_pos_right _ hε'
  obtain ⟨a, haG, hadist⟩ := (Metric.infDist_lt_iff hG_ne).mp ha_lt
  obtain ⟨b, hbL, hbdist⟩ := (Metric.infDist_lt_iff hL_ne).mp hb_lt
  have h1 := h_pt a haG b hbL
  calc Metric.infDist x (G ⊓ L : Set E)
      ≤ (1 + C₀) * (dist x a + dist x b) := h1
    _ ≤ (1 + C₀) *
          ((Metric.infDist x (G : Set E) + ε / (2 * (1 + C₀))) +
            (Metric.infDist x (L : Set E) + ε / (2 * (1 + C₀)))) := by
        gcongr
    _ = (1 + C₀) * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E)) + ε := by
        have hpos : 1 + C₀ ≠ 0 := by positivity
        field_simp [hpos]
        ring

/-- **Brezis, Corollary 2.18 (ii).** For any continuous linear operator `A : E →L[ℝ] F`, the kernel
of its Banach adjoint `A.precomp ℝ` is the annihilator of `A.range`. -/
theorem ker_precomp_eq_orthogonalBilin_range {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker =
      A.range.orthogonalBilin (topDualPairing ℝ F).flip := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    zero_apply, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
    topDualPairing_apply, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- **Brezis, Corollary 2.18 (iv).** For any continuous linear operator `A : E →L[ℝ] F`, the
pre-annihilator of `(A.precomp ℝ).ker` equals `A.range.topologicalClosure`. -/
theorem orthogonalBilin_ker_precomp_eq_topologicalClosure_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) :
    ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker).orthogonalBilin
        (topDualPairing ℝ F) =
      A.range.topologicalClosure := by
  rw [ker_precomp_eq_orthogonalBilin_range A, biorthogonal_eq_topologicalClosure A.range]

/-- **Brezis, Corollary 2.18 (iii).** For any continuous linear operator `A : E →L[ℝ] F`, the range
of its Banach adjoint `A.precomp ℝ` is contained in the annihilator of `A.ker`. -/
theorem range_precomp_le_orthogonalBilin_ker {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range ≤
      A.ker.orthogonalBilin (topDualPairing ℝ E).flip := by
  rintro f ⟨v, rfl⟩ x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  change v (A x) = 0
  rw [hx, map_zero]

/-- Implication `(i) ⇒ (iv)` of **Brezis, Theorem 2.19**: if `A.range` is closed in `F`, then
`(A.precomp ℝ).range = (A.ker)^\perp`. -/
private lemma range_precomp_eq_orthogonalBilin_ker_of_isClosed_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F)
    (hA : IsClosed (A.range : Set F)) :
    (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range =
      A.ker.orthogonalBilin (topDualPairing ℝ E).flip := by
  refine le_antisymm (range_precomp_le_orthogonalBilin_ker A) ?_
  have : CompleteSpace A.range := hA.completeSpace_coe
  obtain ⟨C, hC_pos, hpre⟩ := A.rangeRestrict.exists_preimage_norm_le A.surjective_rangeRestrict
  intro f hf
  classical
  have hwell : ∀ x₁ x₂ : E, A x₁ = A x₂ → f x₁ = f x₂ := by
    intro x₁ x₂ hAx
    have hker : x₁ - x₂ ∈ A.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact hAx
    have hf0 : f (x₁ - x₂) = 0 := hf (x₁ - x₂) hker
    linarith [map_sub f x₁ x₂]
  let v_lin : A.range →ₗ[ℝ] ℝ :=
    { toFun := fun y => f (Classical.choose (hpre y))
      map_add' := fun y₁ y₂ => by
        let x₁ := Classical.choose (hpre y₁)
        obtain ⟨hx₁, -⟩ := Classical.choose_spec (hpre y₁)
        let x₂ := Classical.choose (hpre y₂)
        obtain ⟨hx₂, -⟩ := Classical.choose_spec (hpre y₂)
        let x₃ := Classical.choose (hpre (y₁ + y₂))
        obtain ⟨hx₃, -⟩ := Classical.choose_spec (hpre (y₁ + y₂))
        have hA_eq : A x₃ = A (x₁ + x₂) := by
          have h1 : A x₁ = y₁.1 := congr_arg Subtype.val hx₁
          have h2 : A x₂ = y₂.1 := congr_arg Subtype.val hx₂
          have h3 : A x₃ = y₁.1 + y₂.1 := congr_arg Subtype.val hx₃
          rw [h3, map_add, h1, h2]
        have heq := hwell x₃ (x₁ + x₂) hA_eq
        change f x₃ = f x₁ + f x₂
        rw [heq, map_add]
      map_smul' := fun c y => by
        let x₁ := Classical.choose (hpre y)
        obtain ⟨hx₁, -⟩ := Classical.choose_spec (hpre y)
        let x₂ := Classical.choose (hpre (c • y))
        obtain ⟨hx₂, -⟩ := Classical.choose_spec (hpre (c • y))
        have hA_eq : A x₂ = A (c • x₁) := by
          have h1 : A x₁ = y.1 := congr_arg Subtype.val hx₁
          have h2 : A x₂ = c • y.1 := congr_arg Subtype.val hx₂
          rw [h2, map_smul, h1]
        have heq := hwell x₂ (c • x₁) hA_eq
        change f x₂ = c • f x₁
        rw [heq, map_smul] }
  have hv_val : ∀ x : E, v_lin (A.rangeRestrict x) = f x := by
    intro x
    let x₁ := Classical.choose (hpre (A.rangeRestrict x))
    obtain ⟨hx₁, -⟩ := Classical.choose_spec (hpre (A.rangeRestrict x))
    exact hwell x₁ x (congr_arg Subtype.val hx₁)
  let v₀ : StrongDual ℝ A.range :=
    v_lin.mkContinuous (‖f‖ * C) fun y => by
      let x₁ := Classical.choose (hpre y)
      obtain ⟨hx₁, hx₁_norm⟩ := Classical.choose_spec (hpre y)
      change ‖f x₁‖ ≤ ‖f‖ * C * ‖y‖
      calc ‖f x₁‖ ≤ ‖f‖ * ‖x₁‖ := f.le_opNorm x₁
        _ ≤ ‖f‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hx₁_norm (norm_nonneg f)
        _ = ‖f‖ * C * ‖y‖ := (mul_assoc ‖f‖ C ‖y‖).symm
  obtain ⟨v, hv_ext, -⟩ := exists_extension_norm_eq A.range v₀
  refine ⟨v, ?_⟩
  ext x
  change v (A x) = f x
  have h1 := hv_ext (A.rangeRestrict x)
  exact h1.trans (hv_val x)

/-- Implication `(ii) ⇒ (i)` of **Brezis, Theorem 2.19**: if `(A.precomp ℝ).range` is closed in
`StrongDual ℝ E`, then `A.range` is closed in `F`. -/
private lemma isClosed_range_of_isClosed_range_precomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F)
    (hAstar : IsClosed
      ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
        Set (StrongDual ℝ E))) :
    IsClosed (A.range : Set F) := by
  let Astar : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := A.precomp ℝ
  have : CompleteSpace Astar.range := hAstar.completeSpace_coe
  obtain ⟨C, hC_pos, hpre⟩ :=
    Astar.rangeRestrict.exists_preimage_norm_le Astar.surjective_rangeRestrict
  let Y : Submodule ℝ F := A.range.topologicalClosure
  have hdual_bound : ∀ (v : StrongDual ℝ F) (y : Y), ‖v y.1‖ ≤ C * ‖Astar v‖ * ‖y.1‖ := by
    intro v y
    obtain ⟨v₀, hv₀_eq, hv₀_norm⟩ := hpre (Astar.rangeRestrict v)
    have hker : v - v₀ ∈ Astar.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (congr_arg Subtype.val hv₀_eq).symm
    have hy_orth : y.1 ∈ Astar.ker.orthogonalBilin (topDualPairing ℝ F) := by
      rw [orthogonalBilin_ker_precomp_eq_topologicalClosure_range A]
      exact y.2
    have hsub0 : (v - v₀) y.1 = 0 := hy_orth (v - v₀) hker
    have hvy : v y.1 = v₀ y.1 := sub_eq_zero.mp hsub0
    rw [hvy]
    calc ‖v₀ y.1‖ ≤ ‖v₀‖ * ‖y.1‖ := v₀.le_opNorm y.1
      _ ≤ C * ‖Astar v‖ * ‖y.1‖ :=
        mul_le_mul_of_nonneg_right hv₀_norm (norm_nonneg y.1)
  let T : E →L[ℝ] Y :=
    A.codRestrict Y fun x => A.range.le_topologicalClosure ⟨x, rfl⟩
  let B : Set E := closedBall 0 1
  have hB_mem_closure : ∀ y : Y, ‖y‖ ≤ 1 → (1 / C) • y ∈ closure (T '' B) := by
    intro y hy
    by_contra hy_not
    have hconv : Convex ℝ (closure (T '' B)) :=
      ((convex_closedBall (0 : E) 1).is_linear_image T.isLinear).closure
    obtain ⟨Λ, u, hΛB, hΛy⟩ :=
      geometric_hahn_banach_closed_point hconv isClosed_closure hy_not
    have h0B : (0 : Y) ∈ closure (T '' B) :=
      subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero T⟩
    have hu_pos : 0 < u := by simpa using hΛB 0 h0B
    obtain ⟨v, hv_ext, -⟩ := exists_extension_norm_eq Y Λ
    have hAstar_le : ‖Astar v‖ ≤ u := by
      refine opNorm_le_of_le_on_unit_ball (Astar v) hu_pos.le fun x hx => ?_
      have hmem : x ∈ B := by simpa [B, mem_closedBall, dist_zero_right] using hx
      have hT : T x ∈ closure (T '' B) := subset_closure ⟨x, hmem, rfl⟩
      have hlt := hΛB (T x) hT
      have heq : Λ (T x) = (Astar v) x := (hv_ext (T x)).symm
      linarith
    have hvy_bound := hdual_bound v y
    have hΛy_eq : Λ ((1 / C) • y) = (1 / C) * v y.1 := by
      rw [map_smul, ← hv_ext y, smul_eq_mul]
    have hvy_le : (1 / C) * v y.1 ≤ u := by
      have h1 : v y.1 ≤ ‖v y.1‖ := le_abs_self (v y.1)
      have h2 : ‖v y.1‖ ≤ C * u * 1 := by
        calc ‖v y.1‖ ≤ C * ‖Astar v‖ * ‖y.1‖ := hvy_bound
          _ ≤ C * u * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hAstar_le hC_pos.le) hy
              (norm_nonneg y.1) (mul_nonneg hC_pos.le hu_pos.le)
      have h3 : (1 / C) * v y.1 ≤ (1 / C) * (C * u) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      have h4 : (1 / C) * (C * u) = u := by field_simp [hC_pos.ne']
      rwa [h4] at h3
    linarith [hΛy, hΛy_eq, hvy_le]
  have happrox : ∀ y : Y, ∃ x : E, dist (T x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, by simp, by simp⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y₁ : Y := ‖y‖⁻¹ • y
      have hy₁_norm : ‖y₁‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
      have hmem := hB_mem_closure y₁ hy₁_norm
      have hε : 0 < 1 / (2 * C) := by positivity
      rcases Metric.mem_closure_iff.mp hmem (1 / (2 * C)) hε with ⟨_, ⟨p, hpB, rfl⟩, hdist⟩
      let x : E := (C * ‖y‖) • p
      refine ⟨x, ?_, ?_⟩
      · have hscalar : (C * ‖y‖) * (1 / C * ‖y‖⁻¹) = 1 := by
          field_simp [hC_pos.ne', hy_pos.ne']
        have hTx : T x - y = (C * ‖y‖) • (T p - (1 / C) • y₁) := by
          simp only [x, y₁, map_smul, smul_sub, smul_smul, hscalar, one_smul]
        rw [dist_eq_norm, hTx, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hdist' : ‖T p - (1 / C) • y₁‖ ≤ 1 / (2 * C) := by
          rw [← dist_eq_norm, dist_comm]
          exact hdist.le
        calc C * ‖y‖ * ‖T p - (1 / C) • y₁‖
            ≤ C * ‖y‖ * (1 / (2 * C)) :=
              mul_le_mul_of_nonneg_left hdist' (by positivity)
          _ = 1 / 2 * ‖y‖ := by
              field_simp [hC_pos.ne']
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hp_norm : ‖p‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hpB
        calc C * ‖y‖ * ‖p‖ ≤ C * ‖y‖ * 1 :=
              mul_le_mul_of_nonneg_left hp_norm (by positivity)
          _ = C * ‖y‖ := mul_one _
  choose g hg using happrox
  let h (y : Y) : Y := y - T (g y)
  have hle : ∀ y : Y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  have hsurj : ∀ y : Y, ∃ x : E, T x = y := by
    intro y
    have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n IH =>
        rw [iterate_succ']
        refine (hle _).trans ?_
        rw [pow_succ', mul_assoc]
        gcongr
    let u (n : ℕ) : E := g (h^[n] y)
    have ule : ∀ n : ℕ, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n => by
      refine (hg _).2.trans ?_
      calc C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
        _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
    have sNu : Summable fun n => ‖u n‖ := by
      refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
      exact Summable.mul_right _ (summable_geometric_of_lt_one (by positivity) (by norm_num))
    have su : Summable u := sNu.of_norm
    let x : E := tsum u
    have fsumeq : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
      intro n
      induction n with
      | zero => simp
      | succ n IH => rw [Finset.sum_range_succ, T.map_add, IH, iterate_succ_apply', sub_add]
    have hsum_tendsto : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) :=
      su.hasSum.tendsto_sum_nat
    have L₁ : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) :=
      (T.continuous.tendsto x).comp hsum_tendsto
    simp only [fsumeq] at L₁
    have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
      refine tendsto_const_nhds.sub ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
      rw [← zero_mul ‖y‖]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul
        tendsto_const_nhds
    have feq : T x = y - 0 := tendsto_nhds_unique L₁ L₂
    rw [sub_zero] at feq
    exact ⟨x, feq⟩
  have hY_eq : A.range.topologicalClosure = A.range := by
    refine le_antisymm ?_ A.range.le_topologicalClosure
    intro z hz
    obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
    exact ⟨x, congr_arg Subtype.val hx⟩
  have h_coe : (A.range : Set F) = (A.range.topologicalClosure : Set F) := by
    rw [hY_eq]
  rw [h_coe]
  exact Submodule.isClosed_topologicalClosure A.range

/-- **Brezis, Theorem 2.19 (Closed Range Theorem for bounded operators).** Let `E` and `F` be real
Banach spaces and `A : E →L[ℝ] F` a continuous linear operator with Banach adjoint
`A* = (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`. Then the following four properties are
equivalent:
(i) `A.range` is closed in `F`,
(ii) `A*.range` is closed in `StrongDual ℝ E`,
(iii) `A.range = (A*.ker)^\perp`,
(iv) `A*.range = (A.ker)^\perp`. -/
theorem closed_range_theorem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) :
    (IsClosed (A.range : Set F) ↔
      IsClosed
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
          Set (StrongDual ℝ E))) ∧
    (IsClosed (A.range : Set F) ↔
      A.range =
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker).orthogonalBilin
          (topDualPairing ℝ F)) ∧
    (IsClosed (A.range : Set F) ↔
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range =
        A.ker.orthogonalBilin (topDualPairing ℝ E).flip) := by
  have h_iii : IsClosed (A.range : Set F) ↔
      A.range =
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker).orthogonalBilin
          (topDualPairing ℝ F) := by
    rw [orthogonalBilin_ker_precomp_eq_topologicalClosure_range A]
    refine ⟨fun h => h.submodule_topologicalClosure_eq.symm, fun h => ?_⟩
    have h_coe : (A.range : Set F) = (A.range.topologicalClosure : Set F) :=
      congr_arg SetLike.coe h
    rw [h_coe]
    exact Submodule.isClosed_topologicalClosure A.range
  have h_i_iv : IsClosed (A.range : Set F) →
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range =
        A.ker.orthogonalBilin (topDualPairing ℝ E).flip :=
    range_precomp_eq_orthogonalBilin_ker_of_isClosed_range A
  have h_iv_ii :
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range =
        A.ker.orthogonalBilin (topDualPairing ℝ E).flip →
      IsClosed
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
          Set (StrongDual ℝ E)) := by
    intro h
    rw [h]
    exact isClosed_orthogonalBilin_flip A.ker
  have h_ii_i :
      IsClosed
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
          Set (StrongDual ℝ E)) →
      IsClosed (A.range : Set F) :=
    isClosed_range_of_isClosed_range_precomp A
  exact ⟨⟨fun hi => h_iv_ii (h_i_iv hi), h_ii_i⟩,
    h_iii,
    ⟨h_i_iv, fun hiv => h_ii_i (h_iv_ii hiv)⟩⟩

/-- For any bounded linear operator `L : X →L[ℝ] Y` between Banach spaces, `L` is bounded below
(`∃ C > 0, ∀ x, ‖x‖ ≤ C * ‖L x‖`) if and only if `L.ker = ⊥` and `L.range` is closed. -/
private lemma bounded_below_iff_ker_eq_bot_and_isClosed_range {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y) :
    (∃ C > 0, ∀ x : X, ‖x‖ ≤ C * ‖L x‖) ↔
      L.ker = ⊥ ∧ IsClosed (L.range : Set Y) := by
  constructor
  · rintro ⟨C, hC_pos, hC⟩
    have hinj : Injective L := by
      intro x₁ x₂ hLx
      have h0 : ‖x₁ - x₂‖ ≤ C * ‖L (x₁ - x₂)‖ := hC (x₁ - x₂)
      rw [map_sub, hLx, sub_self, norm_zero, mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hanti : AntilipschitzWith ⟨C, hC_pos.le⟩ L := by
      refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ => ?_
      change dist x₁ x₂ ≤ C * dist (L x₁) (L x₂)
      simpa only [dist_eq_norm, map_sub] using hC (x₁ - x₂)
    have hclosed : IsClosed (Set.range L) :=
      (L.isClosed_range_iff_antilipschitz_of_injective hinj).mpr ⟨⟨C, hC_pos.le⟩, hanti⟩
    exact ⟨LinearMap.ker_eq_bot.mpr hinj, hclosed⟩
  · rintro ⟨hker, hclosed⟩
    have hinj : Injective L := LinearMap.ker_eq_bot.mp hker
    obtain ⟨K, hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    refine ⟨(K : ℝ) + 1, by positivity, fun x => ?_⟩
    have hdist := hK.le_mul_dist x 0
    simp only [dist_zero_right, map_zero] at hdist
    calc ‖x‖ ≤ (K : ℝ) * ‖L x‖ := hdist
      _ ≤ ((K : ℝ) + 1) * ‖L x‖ := by
        nlinarith [norm_nonneg (L x)]

/-- **Brezis, Theorem 2.20.** Let `E` and `F` be real Banach spaces and `A : E →L[ℝ] F` a
continuous linear operator with Banach adjoint
`A* = (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`. The following three properties are
equivalent:
(a) `A` is surjective,
(b) `∃ C > 0, ∀ v : StrongDual ℝ F, ‖v‖ ≤ C * ‖A* v‖`,
(c) `A*.ker = ⊥ ∧ IsClosed (A*.range : Set (StrongDual ℝ E))`. -/
theorem surjective_iff_adjoint_bounded_below {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) :
    (Function.Surjective A ↔
      ∃ C > 0, ∀ v : StrongDual ℝ F,
        ‖v‖ ≤ C * ‖(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v‖) ∧
    (Function.Surjective A ↔
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker = ⊥ ∧
        IsClosed
          ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
            Set (StrongDual ℝ E))) := by
  let Astar : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := A.precomp ℝ
  have hcr := closed_range_theorem A
  have h_ac : Function.Surjective A ↔
      Astar.ker = ⊥ ∧ IsClosed (Astar.range : Set (StrongDual ℝ E)) := by
    refine (LinearMap.range_eq_top (f := (A : E →ₗ[ℝ] F))).symm.trans ⟨fun htop => ?_, ?_⟩
    · have hclosed_A : IsClosed (A.range : Set F) := by
        rw [htop]
        exact isClosed_univ
      have hker : Astar.ker = ⊥ := by
        rw [ker_precomp_eq_orthogonalBilin_range A, htop, eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        ext y
        exact hv y trivial
      exact ⟨hker, hcr.1.mp hclosed_A⟩
    · rintro ⟨hker, hclosed_Astar⟩
      have hclosed_A : IsClosed (A.range : Set F) := hcr.1.mpr hclosed_Astar
      have hrange := hcr.2.1.mp hclosed_A
      rw [hrange, hker, Submodule.orthogonalBilin_bot]
  have h_bc := bounded_below_iff_ker_eq_bot_and_isClosed_range Astar
  exact ⟨h_ac.trans h_bc.symm, h_ac⟩

/-- **Brezis, Theorem 2.21.** Let `E` and `F` be real Banach spaces and `A : E →L[ℝ] F` a
continuous linear operator with Banach adjoint
`A* = (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`. The following three properties are
equivalent:
(a) `A*` is surjective,
(b) `∃ C > 0, ∀ u : E, ‖u‖ ≤ C * ‖A u‖`,
(c) `A.ker = ⊥ ∧ IsClosed (A.range : Set F)`. -/
theorem adjoint_surjective_iff_bounded_below {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) :
    (Function.Surjective (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) ↔
      ∃ C > 0, ∀ u : E, ‖u‖ ≤ C * ‖A u‖) ∧
    (Function.Surjective (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) ↔
      A.ker = ⊥ ∧ IsClosed (A.range : Set F)) := by
  let Astar : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := A.precomp ℝ
  have hcr := closed_range_theorem A
  have h_ac : Function.Surjective Astar ↔
      A.ker = ⊥ ∧ IsClosed (A.range : Set F) := by
    refine (LinearMap.range_eq_top (f := (Astar : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E))).symm.trans
      ⟨fun htop => ?_, ?_⟩
    · have hclosed_Astar : IsClosed (Astar.range : Set (StrongDual ℝ E)) := by
        rw [htop]
        exact isClosed_univ
      have hclosed_A : IsClosed (A.range : Set F) := hcr.1.mpr hclosed_Astar
      have horth : A.ker.orthogonalBilin (topDualPairing ℝ E).flip = ⊤ := by
        rw [← hcr.2.2.mp hclosed_A]
        exact htop
      have hker_cl : A.ker.topologicalClosure = A.ker :=
        (ContinuousLinearMap.isClosed_ker A).submodule_topologicalClosure_eq
      have hker : A.ker = ⊥ := by
        rw [← hker_cl, ← biorthogonal_eq_topologicalClosure A.ker, horth, eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        by_contra hx0
        obtain ⟨f, hf⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
        have hfx0 : f x = 0 := hx f trivial
        have hfx_norm : f x = ‖x‖ := by
          have := hf.2
          simpa using this
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        linarith
      exact ⟨hker, hclosed_A⟩
    · rintro ⟨hker, hclosed_A⟩
      rw [hcr.2.2.mp hclosed_A, hker, Submodule.orthogonalBilin_bot]
  have h_bc := bounded_below_iff_ker_eq_bot_and_isClosed_range A
  exact ⟨h_ac.trans h_bc.symm, h_ac⟩

end AnalysisBase.FunctionalAnalysis
