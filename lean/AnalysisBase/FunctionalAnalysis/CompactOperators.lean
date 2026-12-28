/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Compact Operators, the Fredholm Alternative, and the Spectrum of Compact Operators

This file proves the core spectral and Fredholm results for compact linear operators between real
Banach spaces from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Sections 6.1–6.3:

* `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint` (**Theorem 6.4**, Schauder's theorem):
  a continuous linear operator `T : E →L[ℝ] F` between real Banach spaces is compact if and only if
  its Banach adjoint `T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` is compact.
* `AnalysisBase.FunctionalAnalysis.fredholm_alternative` (**Theorem 6.6**, Fredholm alternative):
  for a compact operator `T : E →L[ℝ] E` on a real Banach space `E`, `ker(I - T)` is
  finite-dimensional, `range(I - T)` is closed and equal to `ker(I - T')^⊥`, `I - T` is injective
  if and only if it is surjective, and `finrank ker(I - T) = finrank ker(I - T')`.
* `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum` (**Theorem 6.8**):
  for a compact operator `T : E →L[ℝ] E` on an infinite-dimensional real Banach space `E`,
  `0 ∈ spectrum ℝ T`, the nonzero points of `spectrum ℝ T` are exactly the nonzero eigenvalues of
  `T`, and `spectrum ℝ T \ {0}` is either finite or enumerated without repetition by a sequence
  tending to `0`.
-/

namespace AnalysisBase.FunctionalAnalysis

open Set Filter Metric Topology ContinuousLinearMap Submodule Function

/-- Forward direction of **Brezis, Theorem 6.4 (Schauder)**: if `T : E →L[ℝ] F` is a compact
operator between normed spaces, then its Banach adjoint
`T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` is a compact operator. -/
private lemma isCompactOperator_precomp_of_isCompactOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : IsCompactOperator T) :
    IsCompactOperator (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  let Tstar : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := T.precomp ℝ
  change IsCompactOperator (Tstar : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (Tstar : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E) zero_lt_one]
  suffices TotallyBounded (Tstar '' closedBall 0 1) from
    this.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hTB : TotallyBounded (T '' closedBall 0 1) :=
    (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp hTB (ε / 4) (by positivity)
  classical
  let _ : Fintype s := hs_fin.fintype
  let Φ : StrongDual ℝ F → (s → ℝ) := fun v y => v y.1
  let R : ℝ := ↑(Finset.sup Finset.univ (fun y : s => ‖y.1‖₊))
  have hR_nonneg : 0 ≤ R := NNReal.coe_nonneg _
  have hΦ_sub : Φ '' closedBall 0 1 ⊆ closedBall (0 : s → ℝ) R := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [pi_norm_le_iff_of_nonneg hR_nonneg]
    intro y
    calc ‖v y.1‖ ≤ ‖v‖ * ‖y.1‖ := v.le_opNorm y.1
      _ ≤ 1 * ‖y.1‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg y.1)
      _ = ‖y.1‖ := one_mul ‖y.1‖
      _ ≤ R := by
        exact_mod_cast Finset.le_sup (f := fun z : s => ‖z.1‖₊) (Finset.mem_univ y)
  have hΦ_tb : TotallyBounded (Φ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : s → ℝ) R).totallyBounded.subset hΦ_sub
  obtain ⟨t₀, ht₀_sub, ht₀_fin, ht₀_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hΦ_tb (ε / 4) (by positivity)
  have hw_ex : ∀ z : t₀, ∃ w ∈ closedBall (0 : StrongDual ℝ F) 1, Φ w = z.1 :=
    fun z => ht₀_sub z.2
  choose w hw_ball hw_eq using hw_ex
  have : Finite t₀ := ht₀_fin.to_subtype
  refine ⟨Set.range (fun z : t₀ => Tstar (w z)), Set.finite_range _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hΦv : Φ v ∈ ⋃ z ∈ t₀, ball z (ε / 4) := ht₀_cov ⟨v, hv, rfl⟩
  simp only [mem_iUnion, exists_prop] at hΦv
  obtain ⟨z, hz, hvz⟩ := hΦv
  let z' : t₀ := ⟨z, hz⟩
  rw [mem_iUnion₂]
  refine ⟨Tstar (w z'), ⟨z', rfl⟩, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hnorm_le : ‖Tstar v - Tstar (w z')‖ ≤ 3 * ε / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · simp [norm_eq_zero.mp hx0]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      let u : E := ‖x‖⁻¹ • x
      have hu_ball : u ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
      have hTu : T u ∈ ⋃ y ∈ s, ball y (ε / 4) := hs_cov ⟨u, hu_ball, rfl⟩
      simp only [mem_iUnion, exists_prop] at hTu
      obtain ⟨y, hy, hTuy⟩ := hTu
      rw [mem_ball, dist_eq_norm] at hTuy
      have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have hw_norm : ‖w z'‖ ≤ 1 := mem_closedBall_zero_iff.mp (hw_ball z')
      have hy_diff : ‖v y - w z' y‖ < ε / 4 := by
        have hpi : dist (Φ v) (Φ (w z')) < ε / 4 := by
          rw [hw_eq z']
          exact hvz
        exact (dist_le_pi_dist (Φ v) (Φ (w z')) ⟨y, hy⟩).trans_lt hpi
      have hu_bound : ‖(Tstar v - Tstar (w z')) u‖ ≤ 3 * ε / 4 := by
        change ‖v (T u) - w z' (T u)‖ ≤ 3 * ε / 4
        have h_decomp : v (T u) - w z' (T u) =
            v (T u - y) + (v y - w z' y) - w z' (T u - y) := by
          simp only [map_sub]
          ring
        rw [h_decomp]
        have h1 : ‖v (T u - y)‖ ≤ ε / 4 := by
          calc ‖v (T u - y)‖ ≤ ‖v‖ * ‖T u - y‖ := v.le_opNorm (T u - y)
            _ ≤ 1 * (ε / 4) := mul_le_mul hv_norm hTuy.le (norm_nonneg _) zero_le_one
            _ = ε / 4 := one_mul (ε / 4)
        have h2 : ‖w z' (T u - y)‖ ≤ ε / 4 := by
          calc ‖w z' (T u - y)‖ ≤ ‖w z'‖ * ‖T u - y‖ := (w z').le_opNorm (T u - y)
            _ ≤ 1 * (ε / 4) := mul_le_mul hw_norm hTuy.le (norm_nonneg _) zero_le_one
            _ = ε / 4 := one_mul (ε / 4)
        calc ‖v (T u - y) + (v y - w z' y) - w z' (T u - y)‖
            ≤ ‖v (T u - y) + (v y - w z' y)‖ + ‖w z' (T u - y)‖ := norm_sub_le _ _
          _ ≤ ‖v (T u - y)‖ + ‖v y - w z' y‖ + ‖w z' (T u - y)‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
          _ = 3 * ε / 4 := by ring
      have hx_eq : x = ‖x‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hx0, one_smul]
      calc ‖(Tstar v - Tstar (w z')) x‖
          = ‖(Tstar v - Tstar (w z')) (‖x‖ • u)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖(Tstar v - Tstar (w z')) u‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
        _ ≤ ‖x‖ * (3 * ε / 4) := mul_le_mul_of_nonneg_left hu_bound hx_pos.le
        _ = 3 * ε / 4 * ‖x‖ := mul_comm _ _
  linarith

/-- **Brezis, Theorem 6.4 (Schauder).** Let `E` and `F` be real Banach spaces and `T : E →L[ℝ] F`
a continuous linear operator with Banach adjoint `T.precomp ℝ`. Then `T` is a compact operator if
and only if `T.precomp ℝ` is a compact operator. -/
theorem schauder_compact_adjoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) :
    IsCompactOperator T ↔
      IsCompactOperator (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) := by
  constructor
  · exact isCompactOperator_precomp_of_isCompactOperator T
  · intro hTstar
    let Tstar : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := T.precomp ℝ
    let Tstarstar :
        StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
      Tstar.precomp ℝ
    have hTstarstar : IsCompactOperator Tstarstar :=
      isCompactOperator_precomp_of_isCompactOperator Tstar hTstar
    let JE : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
      (NormedSpace.inclusionInDoubleDualLi ℝ :
        E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)).toContinuousLinearMap
    let JF : F →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
      (NormedSpace.inclusionInDoubleDualLi ℝ :
        F →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ F)).toContinuousLinearMap
    have hcomm : JF.comp T = Tstarstar.comp JE := by
      ext x v
      rfl
    have hcomp_compact : IsCompactOperator (JF.comp T) := by
      rw [hcomm]
      exact hTstarstar.comp_clm JE
    change IsCompactOperator (T : E →ₗ[ℝ] F)
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℝ] F) zero_lt_one]
    have hTB_img : TotallyBounded (JF '' (T '' closedBall 0 1)) := by
      rw [← Set.image_comp]
      exact (hcomp_compact.isCompact_closure_image_closedBall 1).totallyBounded.subset
        subset_closure
    have hTB : TotallyBounded (T '' closedBall 0 1) :=
      (totallyBounded_image_iff (NormedSpace.inclusionInDoubleDualLi ℝ :
        F →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ F)).isometry.isUniformInducing).mp
          hTB_img
    exact hTB.closure.isCompact_of_isClosed isClosed_closure

/-- For any continuous linear operator `A : E →L[ℝ] F`, the kernel of `A.precomp ℝ` is the
annihilator of `A.range`. -/
private lemma ker_precomp_eq_orthogonalBilin_range {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker =
      A.range.orthogonalBilin (topDualPairing ℝ F).flip := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    zero_apply, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
    topDualPairing_apply, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- The pre-annihilator of the annihilator of a subspace `M ≤ E` equals `M.topologicalClosure`. -/
private lemma biorthogonal_eq_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) :
    (M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin (topDualPairing ℝ E) =
      M.topologicalClosure := by
  have hclosed :
      IsClosed (((M.orthogonalBilin (topDualPairing ℝ E).flip).orthogonalBilin
        (topDualPairing ℝ E) : Submodule ℝ E) : Set E) := by
    change IsClosed
      {x : E | ∀ f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip, f x = 0}
    have h_eq : {x : E | ∀ f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip, f x = 0} =
        ⋂ f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip, f ⁻¹' ({0} : Set ℝ) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    rw [h_eq]
    exact isClosed_biInter fun f _ => isClosed_singleton.preimage f.continuous
  refine le_antisymm ?_ (M.topologicalClosure_minimal
    Submodule.le_orthogonalBilin_flip_orthogonalBilin hclosed)
  intro x hx
  by_contra hx_not_mem
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point M.topologicalClosure.convex
      M.isClosed_topologicalClosure hx_not_mem
  have hf_orth : f ∈ M.orthogonalBilin (topDualPairing ℝ E).flip := by
    intro y hy
    have h_lt : ∀ t : ℝ, t * f y < u := by
      intro t
      have hty : t • y ∈ M.topologicalClosure :=
        M.topologicalClosure.smul_mem t (M.le_topologicalClosure hy)
      have := hfu (t • y) hty
      rwa [map_smul, smul_eq_mul] at this
    by_contra hfy
    change f y ≠ 0 at hfy
    have h1 := h_lt (u / f y)
    rw [div_mul_cancel₀ u hfy] at h1
    exact lt_irrefl u h1
  have h0 : (0 : ℝ) < u := by
    have := hfu 0 M.topologicalClosure.zero_mem
    rwa [map_zero] at this
  have hfx0 : f x = 0 := hx f hf_orth
  linarith

/-- **Brezis, Theorem 6.6(a).** For a compact operator `T : E →L[ℝ] E` on a normed space `E`,
the kernel of `I - T` is finite-dimensional. -/
private lemma finiteDimensional_ker_id_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (ContinuousLinearMap.id ℝ E - T).ker := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  have hinv : ∀ x ∈ S.ker, T x ∈ S.ker := by
    intro x hx
    have hx_eq : x = T x := by
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, id_apply, sub_eq_zero] at hx
    rwa [← hx_eq]
  have h_restr_compact : IsCompactOperator (T.toLinearMap.restrict hinv) :=
    hT.restrict hinv (ContinuousLinearMap.isClosed_ker S)
  have h_restr_id : (T.toLinearMap.restrict hinv : S.ker → S.ker) = _root_.id := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, id_apply, sub_eq_zero] at hx
    exact hx.symm
  rw [h_restr_id] at h_restr_compact
  exact FiniteDimensional.of_isCompactOperator_id h_restr_compact

/-- **Brezis, Theorem 6.6(b)** and strictness: for a compact operator `T : E →L[ℝ] E` on a real
Banach space `E`, `I - T` is a strict map with closed range equal to `ker(I - T')^⊥`. -/
private lemma isStrictMap_and_isClosed_range_id_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    IsStrictMap (ContinuousLinearMap.id ℝ E - T) ∧
    IsClosed ((ContinuousLinearMap.id ℝ E - T).range : Set E) ∧
    (ContinuousLinearMap.id ℝ E - T).range =
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
        (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker).orthogonalBilin
          (topDualPairing ℝ E) := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  have : FiniteDimensional ℝ S.ker := finiteDimensional_ker_id_sub T hT
  have hcompl : S.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional S.ker
  obtain ⟨A, hA_top⟩ := hcompl.exists_isTopCompl
  have hA_closed : IsClosed (A : Set E) := hA_top.symm.isClosed
  have : CompleteSpace A := hA_closed.completeSpace_coe
  have : A.CoFG := Submodule.FG.cofg_of_isCompl hA_top.isCompl .of_finite
  have h_anti : ∃ K, AntilipschitzWith K (S.domRestrict A) := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    by_contra! h_not_anti
    have hex : ∀ n : ℕ, ∃ x : A, ‖(S.domRestrict A) x‖ < ((n : ℝ) + 1)⁻¹ * ‖x‖ :=
      fun n => h_not_anti ((n : ℝ) + 1)⁻¹ (by positivity)
    choose x hx using hex
    have hx_ne : ∀ n, x n ≠ 0 := by
      intro n h0
      have := hx n
      simp [h0] at this
    let u : ℕ → A := fun n => ‖x n‖⁻¹ • x n
    have hu_norm : ∀ n, ‖u n‖ = 1 := fun n => norm_smul_inv_norm (hx_ne n)
    have hSu_bound : ∀ n, ‖S (u n).1‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have h1 : S (u n).1 = ‖x n‖⁻¹ • (S.domRestrict A) (x n) := by
        simp [u]
      rw [h1, norm_smul, norm_inv, norm_norm]
      have hx_pos : 0 < ‖x n‖ := norm_pos_iff.mpr (hx_ne n)
      rw [inv_mul_le_iff₀ hx_pos, mul_comm]
      exact (hx n).le
    have hSu_lim : Tendsto (fun n => S (u n).1) atTop (𝓝 0) := by
      refine squeeze_zero_norm hSu_bound ?_
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨K, hK_comp, hK_sub⟩ := hT.image_closedBall_subset_compact 1
    have hTu_mem : ∀ n, T (u n).1 ∈ K := by
      intro n
      apply hK_sub
      refine ⟨(u n).1, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (hu_norm n).le
    obtain ⟨y, -, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq hTu_mem
    have hu_lim : Tendsto (fun k => (u (ψ k)).1) atTop (𝓝 y) := by
      have h_eq : (fun k => (u (ψ k)).1) = fun k => S (u (ψ k)).1 + T (u (ψ k)).1 := by
        ext k
        simp [S]
      rw [h_eq, ← zero_add y]
      exact (hSu_lim.comp hψ_mono.tendsto_atTop).add hψ_lim
    have hy_mem_A : y ∈ A :=
      hA_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun k => (u (ψ k)).2)
    have hy_norm : ‖y‖ = 1 := by
      have h_norm_lim : Tendsto (fun k => ‖(u (ψ k)).1‖) atTop (𝓝 ‖y‖) :=
        hu_lim.norm
      have h_const : (fun k => ‖(u (ψ k)).1‖) = fun _ => (1 : ℝ) := by
        ext k
        exact hu_norm (ψ k)
      rw [h_const] at h_norm_lim
      exact tendsto_nhds_unique h_norm_lim tendsto_const_nhds
    have hSy : S y = 0 := by
      have h1 : Tendsto (fun k => S (u (ψ k)).1) atTop (𝓝 (S y)) :=
        (S.continuous.tendsto y).comp hu_lim
      exact tendsto_nhds_unique h1 (hSu_lim.comp hψ_mono.tendsto_atTop)
    have hy_bot : y ∈ S.ker ⊓ A := ⟨LinearMap.mem_ker.mpr hSy, hy_mem_A⟩
    rw [hA_top.isCompl.disjoint.eq_bot, Submodule.mem_bot] at hy_bot
    rw [hy_bot, norm_zero] at hy_norm
    exact zero_ne_one hy_norm
  obtain ⟨K, hK⟩ := h_anti
  have h_clemb : IsClosedEmbedding (S.domRestrict A) :=
    hK.isClosedEmbedding (S.domRestrict A).uniformContinuous
  have h_strict_closed : IsStrictMap S ∧ IsClosed (S.range : Set E) :=
    (S.isStrictMap_isClosed_range_iff_restrict A hA_closed).mpr
      ⟨h_clemb.isStrictMap, h_clemb.isClosed_range⟩
  refine ⟨h_strict_closed.1, h_strict_closed.2, ?_⟩
  have hpre : S.precomp ℝ =
      ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
        (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) := by
    ext f x
    simp [S]
  rw [← hpre, ker_precomp_eq_orthogonalBilin_range S, biorthogonal_eq_topologicalClosure S.range,
    h_strict_closed.2.submodule_topologicalClosure_eq]

/-- For a compact operator `T : E →L[ℝ] E` on a real Banach space `E`, `I - T` is a Fredholm
operator (`ContinuousLinearMap.IsFredholm`) and the codimension of `range(I - T)` equals
`finrank ℝ ker(I - T')`. -/
private lemma isFredholm_and_finrank_quotient_eq_id_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    (ContinuousLinearMap.id ℝ E - T).IsFredholm ∧
    Module.finrank ℝ (E ⧸ (ContinuousLinearMap.id ℝ E - T).range) =
      Module.finrank ℝ
        (ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
          (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  let Tstar : StrongDual ℝ E →L[ℝ] StrongDual ℝ E := T.precomp ℝ
  let Sstar : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
    ContinuousLinearMap.id ℝ (StrongDual ℝ E) - Tstar
  have hTstar : IsCompactOperator Tstar := (schauder_compact_adjoint T).mp hT
  have : FiniteDimensional ℝ S.ker := finiteDimensional_ker_id_sub T hT
  have : FiniteDimensional ℝ Sstar.ker := finiteDimensional_ker_id_sub Tstar hTstar
  obtain ⟨hS_strict, hS_closed, hS_range⟩ := isStrictMap_and_isClosed_range_id_sub T hT
  let Ψ₀ : E →ₗ[ℝ] Module.Dual ℝ Sstar.ker :=
    { toFun := fun x =>
        { toFun := fun f => f.1 x
          map_add' := fun f g => rfl
          map_smul' := fun c f => rfl }
      map_add' := fun x y => by ext f; exact map_add f.1 x y
      map_smul' := fun c x => by ext f; exact map_smul f.1 c x }
  have hΨ₀_ker : S.range = LinearMap.ker Ψ₀ := by
    rw [hS_range]
    ext x
    simp only [Submodule.mem_orthogonalBilin, topDualPairing_apply, LinearMap.mem_ker,
      LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  let Ψ : (E ⧸ S.range) →ₗ[ℝ] Module.Dual ℝ Sstar.ker :=
    S.range.liftQ Ψ₀ (le_of_eq hΨ₀_ker)
  have hΨ_inj : Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' S.range Ψ₀ hΨ₀_ker)
  have : FiniteDimensional ℝ (E ⧸ S.range) :=
    FiniteDimensional.of_injective Ψ hΨ_inj
  have hle1 : Module.finrank ℝ (E ⧸ S.range) ≤ Module.finrank ℝ Sstar.ker := by
    calc Module.finrank ℝ (E ⧸ S.range)
        ≤ Module.finrank ℝ (Module.Dual ℝ Sstar.ker) :=
          LinearMap.finrank_le_finrank_of_injective hΨ_inj
      _ = Module.finrank ℝ Sstar.ker := Subspace.dual_finrank_eq
  have hΨ_flip_inj : Injective Ψ.flip := by
    intro f g hfg
    ext x
    have h1 := LinearMap.congr_fun hfg (S.range.mkQ x)
    exact h1
  have hle2 : Module.finrank ℝ Sstar.ker ≤ Module.finrank ℝ (E ⧸ S.range) := by
    calc Module.finrank ℝ Sstar.ker
        ≤ Module.finrank ℝ (Module.Dual ℝ (E ⧸ S.range)) :=
          LinearMap.finrank_le_finrank_of_injective hΨ_flip_inj
      _ = Module.finrank ℝ (E ⧸ S.range) := Subspace.dual_finrank_eq
  have hS_fred : S.IsFredholm :=
    { isStrictMap := hS_strict
      isClosed_range := hS_closed
      finite_ker := inferInstance
      finite_coker := inferInstance
      closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional S.ker }
  exact ⟨hS_fred, le_antisymm hle1 hle2⟩

/-- **Brezis, Theorem 6.6 (Fredholm alternative).** Let `E` be a real Banach space and
`T : E →L[ℝ] E` a compact continuous linear operator with Banach adjoint `T.precomp ℝ`. Then:
(a) `ker(I - T)` is finite-dimensional,
(b) `range(I - T)` is closed in `E` and equals `ker(I - T')^⊥`,
(c) `I - T` is injective if and only if `I - T` is surjective,
(d) `finrank ℝ ker(I - T) = finrank ℝ ker(I - T')`. -/
theorem fredholm_alternative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (ContinuousLinearMap.id ℝ E - T).ker ∧
    IsClosed ((ContinuousLinearMap.id ℝ E - T).range : Set E) ∧
    (ContinuousLinearMap.id ℝ E - T).range =
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
        (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker).orthogonalBilin
          (topDualPairing ℝ E) ∧
    (Function.Injective (ContinuousLinearMap.id ℝ E - T) ↔
      Function.Surjective (ContinuousLinearMap.id ℝ E - T)) ∧
    Module.finrank ℝ (ContinuousLinearMap.id ℝ E - T).ker =
      Module.finrank ℝ
        (ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
          (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - T
  have : FiniteDimensional ℝ S.ker := finiteDimensional_ker_id_sub T hT
  obtain ⟨_, hS_closed, hS_range⟩ := isStrictMap_and_isClosed_range_id_sub T hT
  obtain ⟨hS_fred, h_coker_eq⟩ := isFredholm_and_finrank_quotient_eq_id_sub T hT
  have : S.range.CoFG := hS_fred.finite_coker
  have : FiniteDimensional ℝ (E ⧸ S.range) := hS_fred.finite_coker
  let γ : ℝ → (E →L[ℝ] E) := fun t => ContinuousLinearMap.id ℝ E - t • T
  have hγ_cont : Continuous γ :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hγ_fred : ∀ t : ℝ, (γ t).IsFredholm :=
    fun t => (isFredholm_and_finrank_quotient_eq_id_sub (t • T) (hT.smul t)).1
  have h_idx_cont : Continuous (fun t : ℝ => (γ t).index) :=
    ContinuousLinearMap.index_continuousOn_isFredholm.comp_continuous hγ_cont hγ_fred
  have h_idx_sub : (Set.range (fun t : ℝ => (γ t).index)).Subsingleton := by
    rw [← image_univ]
    exact (isPreconnected_univ.image _ h_idx_cont.continuousOn).subsingleton
  have h_idx_eq : (γ 1).index = (γ 0).index :=
    h_idx_sub ⟨1, rfl⟩ ⟨0, rfl⟩
  have hγ1 : γ 1 = S := by simp [γ, S]
  have hγ0 : γ 0 = ContinuousLinearMap.id ℝ E := by simp [γ]
  have hid_idx : (ContinuousLinearMap.id ℝ E).index = 0 := LinearMap.index_id
  rw [hγ1, hγ0, hid_idx] at h_idx_eq
  have h_finrank_coker :
      Module.finrank ℝ S.ker = Module.finrank ℝ (E ⧸ S.range) := by
    have := S.toLinearMap.index_eq_finrank_sub
    lia
  have h_finrank_eq :
      Module.finrank ℝ S.ker =
        Module.finrank ℝ
          (ContinuousLinearMap.id ℝ (StrongDual ℝ E) -
            (T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)).ker :=
    h_finrank_coker.trans h_coker_eq
  have h_inj_surj : Function.Injective S ↔ Function.Surjective S := by
    refine (LinearMap.ker_eq_bot (f := S.toLinearMap)).symm.trans
      (Iff.trans ?_ (LinearMap.range_eq_top (f := S.toLinearMap)))
    rw [← Submodule.finrank_eq_zero, h_finrank_coker, Module.finrank_zero_iff,
      Submodule.Quotient.subsingleton_iff]
  exact ⟨inferInstance, hS_closed, hS_range, h_inj_surj, h_finrank_eq⟩

/-- **Brezis, Lemma 6.2** (quantitative form): for any compact operator `T : E →L[ℝ] E` on a real
Banach space and any `ε > 0`, the set `{μ ∈ spectrum ℝ T | ε ≤ ‖μ‖}` is finite. -/
private lemma finite_spectrum_ge_of_isCompactOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    {ε : ℝ} (hε : 0 < ε) :
    {μ ∈ spectrum ℝ T | ε ≤ ‖μ‖}.Finite := by
  by_contra h_inf
  rw [Set.not_finite] at h_inf
  let emb := h_inf.natEmbedding
  let μ : ℕ → ℝ := fun n => (emb n).1
  have hμ_inj : Injective μ := Subtype.val_injective.comp emb.injective
  have hμ_spec : ∀ n, μ n ∈ spectrum ℝ T := fun n => (emb n).2.1
  have hμ_ge : ∀ n, ε ≤ ‖μ n‖ := fun n => (emb n).2.2
  have hμ_ne : ∀ n, μ n ≠ 0 := by
    intro n h0
    have := hμ_ge n
    rw [h0, norm_zero] at this
    linarith
  have h_eig : ∀ n, ∃ e : E, Module.End.HasEigenvector (T : Module.End ℝ E) (μ n) e := by
    intro n
    have h1 : Module.End.HasEigenvalue (T : Module.End ℝ E) (μ n) :=
      (hT.hasEigenvalue_iff_mem_spectrum (hμ_ne n)).mpr (hμ_spec n)
    exact h1.exists_hasEigenvector
  choose e he using h_eig
  have he_lin : LinearIndependent ℝ e :=
    Module.End.eigenvectors_linearIndependent' (T : Module.End ℝ E) μ hμ_inj e he
  let V : ℕ → Submodule ℝ E := fun n => Submodule.span ℝ (e '' Set.Iic n)
  have hV_mono : Monotone V := fun m n hmn =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  have hV_fin : ∀ n, FiniteDimensional ℝ (V n) :=
    fun n => FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image e)
  have hV_inv : ∀ n x, x ∈ V n → T x ∈ V n := by
    intro n x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩
      have hek_apply : T (e k) = μ k • e k := (he k).apply_eq_smul
      rw [hek_apply]
      exact (V n).smul_mem (μ k) (Submodule.subset_span ⟨k, hk, rfl⟩)
    · simp only [map_zero, Submodule.zero_mem]
    · intro a b _ _ ha hb
      rw [map_add]
      exact (V n).add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact (V n).smul_mem c ha
  have hV_shift : ∀ n x, x ∈ V (n + 1) → T x - μ (n + 1) • x ∈ V n := by
    intro n x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩
      rw [Set.mem_Iic] at hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hek_apply : T (e (n + 1)) = μ (n + 1) • e (n + 1) := (he (n + 1)).apply_eq_smul
        rw [hek_apply, sub_self]
        exact (V n).zero_mem
      · have hk_le : k ≤ n := Nat.le_of_lt_succ hlt
        have hek : e k ∈ V n := Submodule.subset_span ⟨k, hk_le, rfl⟩
        exact (V n).sub_mem (hV_inv n (e k) hek) ((V n).smul_mem (μ (n + 1)) hek)
    · simp only [map_zero, smul_zero, sub_self, Submodule.zero_mem]
    · intro a b _ _ ha hb
      have h_eq : T (a + b) - μ (n + 1) • (a + b) =
          (T a - μ (n + 1) • a) + (T b - μ (n + 1) • b) := by
        rw [map_add, smul_add]
        abel
      rw [h_eq]
      exact (V n).add_mem ha hb
    · intro c a _ ha
      have h_eq : T (c • a) - μ (n + 1) • (c • a) = c • (T a - μ (n + 1) • a) := by
        rw [map_smul, smul_comm (μ (n + 1)) c a, smul_sub]
      rw [h_eq]
      exact (V n).smul_mem c ha
  have hu_ex : ∀ n : ℕ, ∃ u ∈ V (n + 1), ‖u‖ = 1 ∧ ∀ y ∈ V n, (2⁻¹ : ℝ) ≤ ‖u - y‖ := by
    intro n
    let W : Submodule ℝ (V (n + 1)) := (V n).comap (V (n + 1)).subtype
    have : FiniteDimensional ℝ W := by
      have := hV_fin (n + 1)
      infer_instance
    have hW_closed : IsClosed (W : Set (V (n + 1))) := W.closed_of_finiteDimensional
    have hW_proper : ∃ x : V (n + 1), x ∉ W := by
      refine ⟨⟨e (n + 1), Submodule.subset_span ⟨n + 1, Set.mem_Iic.mpr le_rfl, rfl⟩⟩, ?_⟩
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      exact LinearIndependent.notMem_span_image he_lin (by simp)
    obtain ⟨u, -, hu_norm, hu_dist⟩ :=
      riesz_lemma_of_lt_one hW_closed hW_proper (r := 2⁻¹) (by norm_num)
    refine ⟨u.1, u.2, hu_norm, fun y hy => ?_⟩
    exact hu_dist ⟨y, hV_mono (Nat.le_succ n) hy⟩ hy
  choose u hu_mem hu_norm hu_dist using hu_ex
  let x : ℕ → E := fun n => (μ (n + 1))⁻¹ • u n
  have hx_ball : ∀ n, x n ∈ closedBall 0 ε⁻¹ := by
    intro n
    rw [mem_closedBall_zero_iff, norm_smul, hu_norm n, mul_one, norm_inv]
    exact inv_anti₀ hε (hμ_ge (n + 1))
  have hTx_sep : ∀ m n, m < n → (2⁻¹ : ℝ) ≤ ‖T (x n) - T (x m)‖ := by
    intro m n hmn
    let y : E :=
      u m + (μ (m + 1))⁻¹ • (T (u m) - μ (m + 1) • u m) -
        (μ (n + 1))⁻¹ • (T (u n) - μ (n + 1) • u n)
    have hy_mem : y ∈ V n := by
      have hm_le : m + 1 ≤ n := hmn
      have hum : u m ∈ V n := hV_mono hm_le (hu_mem m)
      have hTum : T (u m) - μ (m + 1) • u m ∈ V n :=
        hV_mono (Nat.le_trans (Nat.le_succ m) hm_le) (hV_shift m (u m) (hu_mem m))
      have hTun : T (u n) - μ (n + 1) • u n ∈ V n := hV_shift n (u n) (hu_mem n)
      exact (V n).sub_mem ((V n).add_mem hum ((V n).smul_mem _ hTum)) ((V n).smul_mem _ hTun)
    have h_eq : T (x n) - T (x m) = u n - y := by
      simp only [x, y, map_smul, smul_sub, inv_smul_smul₀ (hμ_ne (n + 1)),
        inv_smul_smul₀ (hμ_ne (m + 1))]
      abel
    rw [h_eq]
    exact hu_dist n y hy_mem
  obtain ⟨K, hK_comp, hK_sub⟩ := hT.image_closedBall_subset_compact ε⁻¹
  obtain ⟨z, -, ψ, hψ_mono, hψ_lim⟩ :=
    hK_comp.tendsto_subseq (x := fun n => T (x n)) (fun n => hK_sub ⟨x n, hx_ball n, rfl⟩)
  have h_cauchy := Metric.cauchySeq_iff'.mp hψ_lim.cauchySeq (2⁻¹ : ℝ) (by positivity)
  obtain ⟨N, hN⟩ := h_cauchy
  have h_lt : ‖T (x (ψ (N + 1))) - T (x (ψ N))‖ < 2⁻¹ := by
    simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  have h_ge : (2⁻¹ : ℝ) ≤ ‖T (x (ψ (N + 1))) - T (x (ψ N))‖ :=
    hTx_sep (ψ N) (ψ (N + 1)) (hψ_mono (Nat.lt_succ_self N))
  linarith

/-- **Brezis, Theorem 6.8.** Let `E` be an infinite-dimensional real Banach space and
`T : E →L[ℝ] E` a compact continuous linear operator. Then:
(a) `0 ∈ spectrum ℝ T`,
(b) `spectrum ℝ T \ {0} = {μ : ℝ | (T : Module.End ℝ E).HasEigenvalue μ} \ {0}`,
(c) either `spectrum ℝ T \ {0}` is finite, or there exists an injective sequence `u : ℕ → ℝ`
with `Set.range u = spectrum ℝ T \ {0}` and `Tendsto u atTop (𝓝 0)`. -/
theorem compact_operator_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] E)
    (hT : IsCompactOperator T) :
    0 ∈ spectrum ℝ T ∧
    spectrum ℝ T \ {0} = {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℝ E) μ} \ {0} ∧
    ((spectrum ℝ T \ {0}).Finite ∨
      ∃ u : ℕ → ℝ, Function.Injective u ∧ Set.range u = spectrum ℝ T \ {0} ∧
        Filter.Tendsto u Filter.atTop (nhds 0)) := by
  have h0_mem : 0 ∈ spectrum ℝ T := by
    by_contra h0
    rw [spectrum.mem_iff, not_not, map_zero, zero_sub, IsUnit.neg_iff] at h0
    obtain ⟨u, hu⟩ := h0
    have hid_eq : (_root_.id : E → E) = T ∘ (↑u⁻¹ : E →L[ℝ] E) := by
      ext x
      have h1 : (u * u⁻¹ : (E →L[ℝ] E)ˣ).1 x = x := by simp
      rw [Units.val_mul, hu] at h1
      exact h1.symm
    have hid_compact : IsCompactOperator (_root_.id : E → E) := by
      rw [hid_eq]
      exact hT.comp_clm (↑u⁻¹ : E →L[ℝ] E)
    exact hE (FiniteDimensional.of_isCompactOperator_id hid_compact)
  have h_eig_eq :
      spectrum ℝ T \ {0} = {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℝ E) μ} \ {0} := by
    ext μ
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, and_congr_left_iff]
    intro hμ
    exact (hT.hasEigenvalue_iff_mem_spectrum hμ).symm
  refine ⟨h0_mem, h_eig_eq, ?_⟩
  let A : Set ℝ := spectrum ℝ T \ {0}
  by_cases hA_fin : A.Finite
  · exact Or.inl hA_fin
  · right
    have hA_inf : A.Infinite := hA_fin
    have hA_union : A = ⋃ k : ℕ, {μ ∈ spectrum ℝ T | ((k : ℝ) + 1)⁻¹ ≤ ‖μ‖} := by
      ext μ
      simp only [A, Set.mem_sdiff, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨hμ_spec, hμ_ne⟩
        have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
        obtain ⟨k, hk⟩ := exists_nat_gt ‖μ‖⁻¹
        refine ⟨k, hμ_spec, ?_⟩
        have hk_pos : 0 < (k : ℝ) + 1 := by positivity
        rw [inv_le_comm₀ hk_pos hμ_pos]
        linarith
      · rintro ⟨k, hμ_spec, hμ_ge⟩
        refine ⟨hμ_spec, ?_⟩
        intro h0
        rw [h0, norm_zero] at hμ_ge
        have : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hA_count : A.Countable := by
      rw [hA_union]
      exact countable_iUnion fun k =>
        (finite_spectrum_ge_of_isCompactOperator T hT (by positivity)).countable
    have : Infinite A := hA_inf.to_subtype
    have : Countable A := hA_count.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
    obtain ⟨e⟩ := Function.Embedding.antisymm (Infinite.natEmbedding A) ⟨f, hf⟩
    let u : ℕ → ℝ := fun n => (e n).1
    have hu_inj : Injective u := Subtype.val_injective.comp e.injective
    have hu_range : Set.range u = A := by
      ext x
      simp only [u, mem_range]
      constructor
      · rintro ⟨n, rfl⟩
        exact (e n).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_fin_pre : {n : ℕ | ε ≤ ‖u n‖}.Finite := by
        have h_sub : {n : ℕ | ε ≤ ‖u n‖} ⊆ u ⁻¹' {μ ∈ spectrum ℝ T | ε ≤ ‖μ‖} := by
          intro n hn
          exact ⟨((e n).2).1, hn⟩
        exact ((finite_spectrum_ge_of_isCompactOperator T hT hε).preimage
          hu_inj.injOn).subset h_sub
      obtain ⟨N, hN⟩ := h_fin_pre.bddAbove
      refine ⟨N + 1, fun n hn => ?_⟩
      rw [dist_zero_right]
      by_contra! h_ge
      have hn_le : n ≤ N := hN h_ge
      lia
    exact ⟨u, hu_inj, hu_range, hu_lim⟩

end AnalysisBase.FunctionalAnalysis
