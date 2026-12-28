/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Compact Operators: Weak-to-Norm Continuity, Schauder's Theorem, and Fredholm Solvability

This module proves four results on compact (completely continuous) linear operators over `ℝ` or `ℂ`
(`[RCLike 𝕜]`) from Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 5,
Sections 5.1–5.2 (printed pp. 186–192):

* `AnalysisBase.FunctionalAnalysis.tendsto_of_isCompactOperator_of_weakly_tendsto`
  (**Theorem 5.1.1**, p. 186): a compact continuous linear operator between normed spaces maps
  weakly convergent sequences into norm-convergent sequences.
* `AnalysisBase.FunctionalAnalysis.isCompactOperator_iff_isCompactOperator_precomp`
  (**Theorem 5.1.4**, p. 187, Schauder's theorem): a continuous linear operator from a normed space
  into a Banach space is compact if and only if its Banach adjoint is compact.
* `AnalysisBase.FunctionalAnalysis.range_smul_id_sub_eq_orthogonalBilin_ker`
  (**Theorem 5.2.4**, p. 190): for a compact operator `T` on a Banach space and `μ ≠ 0`,
  `range(μI - T) = ker(μI - T*)^⊥` and `range(μI - T*) = ker(μI - T)^⊥`.
* `AnalysisBase.FunctionalAnalysis.finiteDimensional_and_finrank_ker_smul_id_sub_eq`
  (**Theorem 5.2.9**, p. 192): for a compact operator `T` on a Banach space and `μ ≠ 0`,
  `ker(μI - T)` and `ker(μI - T*)` are both finite-dimensional and have the same dimension.

Friedman's scalar field `𝔽` (`ℝ` or `ℂ`, Definition 4.1.1, p. 123) is `[RCLike 𝕜]`. A bounded
linear operator `T ∈ B(X, Y)` that is "completely continuous" or "compact" (Section 5.1 Definition,
p. 186: mapping bounded sets into compact sets, equivalently onto relatively compact sets) is
`T : X →L[𝕜] Y` satisfying Mathlib's `IsCompactOperator T`
(`isCompactOperator_iff_image_closedBall_subset_compact`,
`isCompactOperator_iff_isCompact_closure_image_closedBall`). Because `λ` is a reserved keyword in
Lean, the nonzero scalar of Section 5.2 is written `μ : 𝕜` (`μ ≠ 0`).
-/

namespace AnalysisBase.FunctionalAnalysis

open ContinuousLinearMap Filter Function Metric Set Submodule Topology

/-- Weakly convergent sequences in a normed space over `𝕜` (`[RCLike 𝕜]`) are norm-bounded, by
applying Banach–Steinhaus to their canonical images on the Banach dual `StrongDual 𝕜 X`. -/
private lemma isBounded_range_of_weakly_tendsto_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : ℕ → X} {x₀ : X}
    (hweak : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀))) :
    Bornology.IsBounded (Set.range x) := by
  let J : X →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := NormedSpace.inclusionInDoubleDualLi 𝕜
  have hpt : ∀ f : StrongDual 𝕜 X, ∃ C : ℝ, ∀ n : ℕ, ‖(J (x n)) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hweak f))
    exact ⟨C, fun n => hC (f (x n)) ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← J.norm_map (x n)]
  exact hC n

/-- **Friedman, Theorem 5.1.1** (printed p. 186): a completely continuous (compact) linear operator
`T : X →L[𝕜] Y` between normed spaces over `ℝ` or `ℂ` maps every weakly convergent sequence in `X`
into a norm-convergent sequence in `Y`.

Friedman defines weak convergence of `{xₙ}` in `X` to `x₀ ∈ X` by `limₙ x*(xₙ) = x*(x₀)` for every
`x* ∈ X*` (Definition 4.10.2, p. 161), and his proof establishes norm convergence of `{T xₙ}` to
`T x₀`; stating `x₀` explicitly records both convergence of `{T xₙ}` and the value of its limit. -/
theorem tendsto_of_isCompactOperator_of_weakly_tendsto {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (hT : IsCompactOperator T) {x : ℕ → X} {x₀ : X}
    (hweak : ∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀))) :
    Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq_ex⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, ε ≤ dist (T (x n)) (T x₀) :=
    frequently_atTop.mpr hfreq_ex
  obtain ⟨φ, hφ_mono, hφ_sep⟩ := extraction_of_frequently_atTop hfreq
  have hbdd : Bornology.IsBounded (Set.range x) :=
    isBounded_range_of_weakly_tendsto_rclike hweak
  obtain ⟨K, hK_comp, hK_sub⟩ := hT.image_subset_compact_of_bounded hbdd
  have hmem : ∀ k : ℕ, T (x (φ k)) ∈ K := fun k => hK_sub ⟨x (φ k), ⟨φ k, rfl⟩, rfl⟩
  obtain ⟨y, -, ψ, hψ_mono, hy_lim⟩ := hK_comp.tendsto_subseq hmem
  have hy_eq : y = T x₀ := by
    by_contra hy_ne
    have hnorm_ne : ‖y - T x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy_ne)
    obtain ⟨g, -, hg_val⟩ := exists_dual_vector 𝕜 (y - T x₀) hnorm_ne
    have hg_lim₁ : Tendsto (fun j => g (T (x (φ (ψ j))))) atTop (𝓝 (g y)) :=
      (g.continuous.tendsto y).comp hy_lim
    have hg_lim₂ : Tendsto (fun j => g (T (x (φ (ψ j))))) atTop (𝓝 (g (T x₀))) :=
      (hweak (g.comp T)).comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hgy : g y = g (T x₀) := tendsto_nhds_unique hg_lim₁ hg_lim₂
    have hg_sub : g (y - T x₀) = 0 := by rw [map_sub, hgy, sub_self]
    rw [hg_sub] at hg_val
    exact hnorm_ne (RCLike.ofReal_eq_zero.mp hg_val.symm)
  subst hy_eq
  have h_ev : ∀ᶠ j in atTop, dist (T (x (φ (ψ j)))) (T x₀) < ε :=
    Metric.tendsto_nhds.mp hy_lim ε hε
  obtain ⟨j, hj⟩ := h_ev.exists
  exact not_lt_of_ge (hφ_sep (ψ j)) hj

/-- Forward direction of **Friedman, Theorem 5.1.4** (printed pp. 187, 189): for normed spaces `X`
and `Y` over `𝕜` (`[RCLike 𝕜]`, neither assumed complete), if `T : X →L[𝕜] Y` is compact, then its
Banach adjoint `T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` is compact. -/
private lemma isCompactOperator_precomp_of_isCompactOperator_rclike {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (hT : IsCompactOperator T) :
    IsCompactOperator (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) := by
  let Tstar : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
  change IsCompactOperator (Tstar : StrongDual 𝕜 Y →ₗ[𝕜] StrongDual 𝕜 X)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (Tstar : StrongDual 𝕜 Y →ₗ[𝕜] StrongDual 𝕜 X) zero_lt_one]
  suffices TotallyBounded (Tstar '' closedBall 0 1) from
    this.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hTB : TotallyBounded (T '' closedBall 0 1) :=
    (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp hTB (ε / 4) (by positivity)
  classical
  let _ : Fintype s := hs_fin.fintype
  let Φ : StrongDual 𝕜 Y → (s → 𝕜) := fun v y => v y.1
  let R : ℝ := ↑(Finset.sup Finset.univ (fun y : s => ‖y.1‖₊))
  have hR_nonneg : 0 ≤ R := NNReal.coe_nonneg _
  have hΦ_sub : Φ '' closedBall 0 1 ⊆ closedBall (0 : s → 𝕜) R := by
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
    (isCompact_closedBall (0 : s → 𝕜) R).totallyBounded.subset hΦ_sub
  obtain ⟨t₀, ht₀_sub, ht₀_fin, ht₀_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hΦ_tb (ε / 4) (by positivity)
  have hw_ex : ∀ z : t₀, ∃ w ∈ closedBall (0 : StrongDual 𝕜 Y) 1, Φ w = z.1 :=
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
      let c : 𝕜 := (‖x‖ : 𝕜)
      have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hx0
      let u : X := c⁻¹ • x
      have hu_ball : u ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx0]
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
        simpa [Φ, dist_eq_norm] using (dist_le_pi_dist (Φ v) (Φ (w z')) ⟨y, hy⟩).trans_lt hpi
      have hu_bound : ‖(Tstar v - Tstar (w z')) u‖ ≤ 3 * ε / 4 := by
        change ‖v (T u) - w z' (T u)‖ ≤ 3 * ε / 4
        have h_decomp : v (T u) - w z' (T u) =
            v (T u - y) + (v y - w z' y) - w z' (T u - y) := by
          simp only [map_sub]
          abel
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
      have hx_eq : x = c • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      calc ‖(Tstar v - Tstar (w z')) x‖
          = ‖(Tstar v - Tstar (w z')) (c • u)‖ := by rw [← hx_eq]
        _ = ‖x‖ * ‖(Tstar v - Tstar (w z')) u‖ := by
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos]
        _ ≤ ‖x‖ * (3 * ε / 4) := mul_le_mul_of_nonneg_left hu_bound hx_pos.le
        _ = 3 * ε / 4 * ‖x‖ := mul_comm _ _
  linarith

/-- **Friedman, Theorem 5.1.4** (printed p. 187, Schauder's theorem): let `X` be a normed linear
space and `Y` a Banach space over `ℝ` or `ℂ`, and let `T : X →L[𝕜] Y` be a continuous linear
operator with Banach adjoint `T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X`
(`(T* y*)(x) = y*(T x)`, Definition 4.13.1, p. 172). Then `T` is compact if and only if `T*` is
compact. -/
theorem isCompactOperator_iff_isCompactOperator_precomp {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔
      IsCompactOperator (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) := by
  constructor
  · exact isCompactOperator_precomp_of_isCompactOperator_rclike T
  · intro hTstar
    let Tstar : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
    let Tstarstar :
        StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
      Tstar.precomp 𝕜
    have hTstarstar : IsCompactOperator Tstarstar :=
      isCompactOperator_precomp_of_isCompactOperator_rclike Tstar hTstar
    let JX : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      (NormedSpace.inclusionInDoubleDualLi 𝕜 :
        X →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)).toContinuousLinearMap
    let JY : Y →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
      (NormedSpace.inclusionInDoubleDualLi 𝕜 :
        Y →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).toContinuousLinearMap
    have hcomm : JY.comp T = Tstarstar.comp JX := by
      ext x v
      rfl
    have hcomp_compact : IsCompactOperator (JY.comp T) := by
      rw [hcomm]
      exact hTstarstar.comp_clm JX
    change IsCompactOperator (T : X →ₗ[𝕜] Y)
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[𝕜] Y) zero_lt_one]
    have hTB_img : TotallyBounded (JY '' (T '' closedBall 0 1)) := by
      rw [← Set.image_comp]
      exact (hcomp_compact.isCompact_closure_image_closedBall 1).totallyBounded.subset
        subset_closure
    have hTB : TotallyBounded (T '' closedBall 0 1) :=
      (totallyBounded_image_iff (NormedSpace.inclusionInDoubleDualLi 𝕜 :
        Y →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).isometry.isUniformInducing).mp hTB_img
    exact hTB.closure.isCompact_of_isClosed isClosed_closure

/-- For any continuous linear operator `A : X →L[𝕜] Y`, the kernel of its Banach adjoint
`A.precomp 𝕜` is the annihilator of `A.range`. -/
private lemma ker_precomp_eq_orthogonalBilin_range_rclike {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : X →L[𝕜] Y) :
    (A.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).ker =
      A.range.orthogonalBilin (topDualPairing 𝕜 Y).flip := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    zero_apply, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
    topDualPairing_apply, LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- For any closed submodule `M` of a normed space `X` over `𝕜` (`[RCLike 𝕜]`), the
pre-annihilator of the annihilator of `M` equals `M`. -/
private lemma biorthogonal_eq_self_of_isClosed {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X)) :
    (M.orthogonalBilin (topDualPairing 𝕜 X).flip).orthogonalBilin (topDualPairing 𝕜 X) = M := by
  have : IsClosed (M : Set X) := hM
  refine le_antisymm ?_ Submodule.le_orthogonalBilin_flip_orthogonalBilin
  intro x hx
  by_contra hx_not_mem
  have hq_ne : ‖(Submodule.Quotient.mk x : X ⧸ M)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt (Submodule.Quotient.mk_eq_zero M).mp hx_not_mem)
  obtain ⟨g, -, hg_val⟩ := exists_dual_vector 𝕜 (Submodule.Quotient.mk x : X ⧸ M) hq_ne
  let f : StrongDual 𝕜 X := g.comp M.mkQL
  have hf_orth : f ∈ M.orthogonalBilin (topDualPairing 𝕜 X).flip := by
    intro y hy
    change g (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hy, map_zero]
  have hfx0 : f x = 0 := hx f hf_orth
  change g (Submodule.Quotient.mk x) = 0 at hfx0
  rw [hfx0] at hg_val
  exact hq_ne (RCLike.ofReal_eq_zero.mp hg_val.symm)

/-- Closed range theorem direction (Friedman, Theorem 4.13.6, p. 174): if `A : X →L[𝕜] Y` between
Banach spaces over `𝕜` (`[RCLike 𝕜]`) has closed range, then `(A.precomp 𝕜).range = A.ker^⊥`. -/
private lemma range_precomp_eq_orthogonalBilin_ker_of_isClosed_range_rclike {𝕜 X Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →L[𝕜] Y) (hA : IsClosed (A.range : Set Y)) :
    (A.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).range =
      A.ker.orthogonalBilin (topDualPairing 𝕜 X).flip := by
  refine le_antisymm ?_ ?_
  · rintro f ⟨v, rfl⟩ x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    change v (A x) = 0
    rw [hx, map_zero]
  · have : CompleteSpace A.range := hA.completeSpace_coe
    obtain ⟨C, -, hpre⟩ := A.rangeRestrict.exists_preimage_norm_le A.surjective_rangeRestrict
    intro f hf
    classical
    have hwell : ∀ x₁ x₂ : X, A x₁ = A x₂ → f x₁ = f x₂ := by
      intro x₁ x₂ hAx
      have hker : x₁ - x₂ ∈ A.ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
        exact hAx
      exact sub_eq_zero.mp (map_sub f x₁ x₂ ▸ hf (x₁ - x₂) hker)
    let v_lin : A.range →ₗ[𝕜] 𝕜 :=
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
          change f x₃ = f x₁ + f x₂
          rw [hwell x₃ (x₁ + x₂) hA_eq, map_add]
        map_smul' := fun c y => by
          let x₁ := Classical.choose (hpre y)
          obtain ⟨hx₁, -⟩ := Classical.choose_spec (hpre y)
          let x₂ := Classical.choose (hpre (c • y))
          obtain ⟨hx₂, -⟩ := Classical.choose_spec (hpre (c • y))
          have hA_eq : A x₂ = A (c • x₁) := by
            have h1 : A x₁ = y.1 := congr_arg Subtype.val hx₁
            have h2 : A x₂ = c • y.1 := congr_arg Subtype.val hx₂
            rw [h2, map_smul, h1]
          change f x₂ = c • f x₁
          rw [hwell x₂ (c • x₁) hA_eq, map_smul] }
    have hv_val : ∀ x : X, v_lin (A.rangeRestrict x) = f x := by
      intro x
      let x₁ := Classical.choose (hpre (A.rangeRestrict x))
      obtain ⟨hx₁, -⟩ := Classical.choose_spec (hpre (A.rangeRestrict x))
      exact hwell x₁ x (congr_arg Subtype.val hx₁)
    let v₀ : StrongDual 𝕜 A.range :=
      v_lin.mkContinuous (‖f‖ * C) fun y => by
        let x₁ := Classical.choose (hpre y)
        obtain ⟨-, hx₁_norm⟩ := Classical.choose_spec (hpre y)
        change ‖f x₁‖ ≤ ‖f‖ * C * ‖y‖
        calc ‖f x₁‖ ≤ ‖f‖ * ‖x₁‖ := f.le_opNorm x₁
          _ ≤ ‖f‖ * (C * ‖y‖) := mul_le_mul_of_nonneg_left hx₁_norm (norm_nonneg f)
          _ = ‖f‖ * C * ‖y‖ := (mul_assoc ‖f‖ C ‖y‖).symm
    obtain ⟨v, hv_ext, -⟩ := exists_extension_norm_eq A.range v₀
    refine ⟨v, ?_⟩
    ext x
    change v (A x) = f x
    exact (hv_ext (A.rangeRestrict x)).trans (hv_val x)

/-- Friedman, Lemma 5.2.2 (p. 189), for `I - T`: if `T : X →L[𝕜] X` is compact on a normed space
`X`, then `ker(I - T)` is finite-dimensional. -/
private lemma finiteDimensional_ker_id_sub_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (hT : IsCompactOperator T) :
    FiniteDimensional 𝕜 (ContinuousLinearMap.id 𝕜 X - T).ker := by
  let S : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - T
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

/-- Strictness and closed range (Friedman, Lemma 5.2.3, p. 189) for `I - T` on a Banach space `X`
over `𝕜` (`[RCLike 𝕜]`). -/
private lemma isStrictMap_and_isClosed_range_id_sub_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) :
    IsStrictMap (ContinuousLinearMap.id 𝕜 X - T) ∧
      IsClosed ((ContinuousLinearMap.id 𝕜 X - T).range : Set X) := by
  let S : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - T
  have : FiniteDimensional 𝕜 S.ker := finiteDimensional_ker_id_sub_rclike T hT
  have hcompl : S.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional S.ker
  obtain ⟨A, hA_top⟩ := hcompl.exists_isTopCompl
  have hA_closed : IsClosed (A : Set X) := hA_top.symm.isClosed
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
    let u : ℕ → A := fun n => ((‖x n‖ : 𝕜)⁻¹) • x n
    have hu_norm : ∀ n, ‖u n‖ = 1 := by
      intro n
      have hx_norm_ne : ‖x n‖ ≠ 0 := norm_ne_zero_iff.mpr (hx_ne n)
      have hx_pos : 0 < ‖x n‖ := norm_pos_iff.mpr (hx_ne n)
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos]
      exact inv_mul_cancel₀ hx_norm_ne
    have hSu_bound : ∀ n, ‖S (u n).1‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hx_pos : 0 < ‖x n‖ := norm_pos_iff.mpr (hx_ne n)
      have h1 : S (u n).1 = ((‖x n‖ : 𝕜)⁻¹) • (S.domRestrict A) (x n) := by simp [u]
      rw [h1, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
        inv_mul_le_iff₀ hx_pos, mul_comm]
      exact (hx n).le
    have hSu_lim : Tendsto (fun n => S (u n).1) atTop (𝓝 0) := by
      refine squeeze_zero_norm hSu_bound ?_
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨K, hK_comp, hK_sub⟩ := hT.image_closedBall_subset_compact 1
    have hTu_mem : ∀ n, T (u n).1 ∈ K := fun n =>
      hK_sub ⟨(u n).1, mem_closedBall_zero_iff.mpr (hu_norm n).le, rfl⟩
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
      have h_norm_lim : Tendsto (fun k => ‖(u (ψ k)).1‖) atTop (𝓝 ‖y‖) := hu_lim.norm
      have h_const : (fun k => ‖(u (ψ k)).1‖) = fun _ => (1 : ℝ) := funext fun k => hu_norm (ψ k)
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
  exact (S.isStrictMap_isClosed_range_iff_restrict A hA_closed).mpr
    ⟨h_clemb.isStrictMap, h_clemb.isClosed_range⟩

/-- Rescaling identity `μI - T = μ • (I - μ⁻¹ • T)` for `μ ≠ 0`. -/
private lemma smul_id_sub_eq_smul_id_sub_inv_smul {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ • ContinuousLinearMap.id 𝕜 X - T =
      μ • (ContinuousLinearMap.id 𝕜 X - μ⁻¹ • T) := by
  rw [smul_sub, smul_inv_smul₀ hμ]

/-- Scaling a continuous linear map by a nonzero scalar preserves its kernel and range. -/
private lemma ker_and_range_smul_eq {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (L : X →L[𝕜] Y) {μ : 𝕜} (hμ : μ ≠ 0) :
    (μ • L).ker = L.ker ∧ (μ • L).range = L.range := by
  constructor
  · ext x
    simp [LinearMap.mem_ker, hμ]
  · ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨μ • x, map_smul L μ x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨μ⁻¹ • x, by rw [map_smul, smul_inv_smul₀ hμ]⟩

/-- **Friedman, Theorem 5.2.4** (printed p. 190): let `X` be a Banach space over `ℝ` or `ℂ`, let
`T : X →L[𝕜] X` be a compact continuous linear operator with Banach adjoint `T.precomp 𝕜`, and let
`μ ≠ 0` be a nonzero scalar. Then:
(a) `range(μI - T) = ker(μI - T*)^⊥`, so `(μI - T)x = y` is solvable if and only if `y` is
annihilated by `ker(μI - T*)`;
(b) `range(μI - T*) = ker(μI - T)^⊥`, so `(μI - T*)y* = x*` is solvable if and only if `x*`
vanishes on `ker(μI - T)`.

Friedman denotes the nonzero scalar by `λ`; because `λ` is a reserved keyword in Lean, it is
written `μ` here. Friedman's orthogonal complements `Γ^⊥ ⊆ X` and `A^⊥ ⊆ X*` (Definition 4.13.2,
p. 173) are `Submodule.orthogonalBilin` for `topDualPairing 𝕜 X` and `(topDualPairing 𝕜 X).flip`. -/
theorem range_smul_id_sub_eq_orthogonalBilin_ker {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    (μ • ContinuousLinearMap.id 𝕜 X - T).range =
      ((μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker).orthogonalBilin
          (topDualPairing 𝕜 X) ∧
    (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
      (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).range =
      ((μ • ContinuousLinearMap.id 𝕜 X - T).ker).orthogonalBilin
        (topDualPairing 𝕜 X).flip := by
  let S : X →L[𝕜] X := μ • ContinuousLinearMap.id 𝕜 X - T
  let Tstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
  let Sstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - Tstar
  have hpre : (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = Sstar := by
    ext f x
    simp [S, Sstar, Tstar]
  let T₀ : X →L[𝕜] X := μ⁻¹ • T
  have hT₀ : IsCompactOperator T₀ := hT.smul μ⁻¹
  have hS_closed : IsClosed (S.range : Set X) := by
    have h_eq : S.range = (ContinuousLinearMap.id 𝕜 X - T₀).range := by
      rw [show S = μ • (ContinuousLinearMap.id 𝕜 X - T₀) from
        smul_id_sub_eq_smul_id_sub_inv_smul T hμ]
      exact (ker_and_range_smul_eq (ContinuousLinearMap.id 𝕜 X - T₀) hμ).2
    rw [h_eq]
    exact (isStrictMap_and_isClosed_range_id_sub_rclike T₀ hT₀).2
  refine ⟨?_, ?_⟩
  · change S.range = Sstar.ker.orthogonalBilin (topDualPairing 𝕜 X)
    rw [← hpre, ker_precomp_eq_orthogonalBilin_range_rclike S,
      biorthogonal_eq_self_of_isClosed S.range hS_closed]
  · change Sstar.range = S.ker.orthogonalBilin (topDualPairing 𝕜 X).flip
    rw [← hpre]
    exact range_precomp_eq_orthogonalBilin_ker_of_isClosed_range_rclike S hS_closed

/-- For a compact operator `T : X →L[𝕜] X` on a Banach space over `𝕜` (`[RCLike 𝕜]`), `I - T` is
Fredholm and `finrank 𝕜 (X ⧸ (I - T).range) = finrank 𝕜 ker(I - T*)`. -/
private lemma isFredholm_and_finrank_quotient_eq_id_sub_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) :
    (ContinuousLinearMap.id 𝕜 X - T).IsFredholm ∧
      Module.finrank 𝕜 (X ⧸ (ContinuousLinearMap.id 𝕜 X - T).range) =
        Module.finrank 𝕜
          (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
            (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker := by
  let S : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - T
  let Tstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
  let Sstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - Tstar
  have hTstar : IsCompactOperator Tstar :=
    (isCompactOperator_iff_isCompactOperator_precomp T).mp hT
  have : FiniteDimensional 𝕜 S.ker := finiteDimensional_ker_id_sub_rclike T hT
  have : FiniteDimensional 𝕜 Sstar.ker := finiteDimensional_ker_id_sub_rclike Tstar hTstar
  obtain ⟨hS_strict, hS_closed⟩ := isStrictMap_and_isClosed_range_id_sub_rclike T hT
  have hS_range : S.range = Sstar.ker.orthogonalBilin (topDualPairing 𝕜 X) := by
    simpa [S, Sstar, Tstar] using
      (range_smul_id_sub_eq_orthogonalBilin_ker T hT (μ := (1 : 𝕜)) one_ne_zero).1
  let Ψ₀ : X →ₗ[𝕜] Module.Dual 𝕜 Sstar.ker :=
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
  let Ψ : (X ⧸ S.range) →ₗ[𝕜] Module.Dual 𝕜 Sstar.ker :=
    S.range.liftQ Ψ₀ (le_of_eq hΨ₀_ker)
  have hΨ_inj : Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' S.range Ψ₀ hΨ₀_ker)
  have : FiniteDimensional 𝕜 (X ⧸ S.range) := FiniteDimensional.of_injective Ψ hΨ_inj
  have hle₁ : Module.finrank 𝕜 (X ⧸ S.range) ≤ Module.finrank 𝕜 Sstar.ker := by
    calc Module.finrank 𝕜 (X ⧸ S.range)
        ≤ Module.finrank 𝕜 (Module.Dual 𝕜 Sstar.ker) :=
          LinearMap.finrank_le_finrank_of_injective hΨ_inj
      _ = Module.finrank 𝕜 Sstar.ker := Subspace.dual_finrank_eq
  have hΨ_flip_inj : Injective Ψ.flip := by
    intro f g hfg
    ext x
    exact LinearMap.congr_fun hfg (S.range.mkQ x)
  have hle₂ : Module.finrank 𝕜 Sstar.ker ≤ Module.finrank 𝕜 (X ⧸ S.range) := by
    calc Module.finrank 𝕜 Sstar.ker
        ≤ Module.finrank 𝕜 (Module.Dual 𝕜 (X ⧸ S.range)) :=
          LinearMap.finrank_le_finrank_of_injective hΨ_flip_inj
      _ = Module.finrank 𝕜 (X ⧸ S.range) := Subspace.dual_finrank_eq
  have hS_fred : S.IsFredholm :=
    { isStrictMap := hS_strict
      isClosed_range := hS_closed
      finite_ker := inferInstance
      finite_coker := inferInstance
      closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional S.ker }
  exact ⟨hS_fred, le_antisymm hle₁ hle₂⟩

/-- **Friedman, Theorem 5.2.9** (printed p. 192; summarized in eq. (5.2.3), p. 193): let `X` be a
Banach space over `ℝ` or `ℂ`, let `T : X →L[𝕜] X` be a compact continuous linear operator with
Banach adjoint `T.precomp 𝕜`, and let `μ ≠ 0` be a nonzero scalar. Then `ker(μI - T)` and
`ker(μI - T*)` are both finite-dimensional and have the same dimension (`Module.finrank`).

Both `FiniteDimensional` conjuncts are stated alongside the `Module.finrank` equality because
`Module.finrank` takes the junk value `0` on infinite-dimensional spaces. Friedman denotes the
nonzero scalar by `λ`, written `μ` here because `λ` is reserved in Lean. -/
theorem finiteDimensional_and_finrank_ker_smul_id_sub_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (μ • ContinuousLinearMap.id 𝕜 X - T).ker ∧
    FiniteDimensional 𝕜
      (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker ∧
    Module.finrank 𝕜 (μ • ContinuousLinearMap.id 𝕜 X - T).ker =
      Module.finrank 𝕜
        (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker := by
  let T₀ : X →L[𝕜] X := μ⁻¹ • T
  have hT₀ : IsCompactOperator T₀ := hT.smul μ⁻¹
  let T₀star : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X := T₀.precomp 𝕜
  have hT₀star : IsCompactOperator T₀star :=
    (isCompactOperator_iff_isCompactOperator_precomp T₀).mp hT₀
  let S₀ : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - T₀
  let S₀star : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - T₀star
  have hker_primal : (μ • ContinuousLinearMap.id 𝕜 X - T).ker = S₀.ker := by
    rw [smul_id_sub_eq_smul_id_sub_inv_smul T hμ]
    exact (ker_and_range_smul_eq S₀ hμ).1
  have hpre_smul : (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = μ • T₀star := by
    ext f x
    simp [T₀star, T₀, smul_inv_smul₀ hμ]
  have hker_dual :
      (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
        (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).ker = S₀star.ker := by
    have h_eq :
        μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (T.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = μ • S₀star := by
      rw [hpre_smul, smul_sub]
    rw [h_eq]
    exact (ker_and_range_smul_eq S₀star hμ).1
  rw [hker_primal, hker_dual]
  have hfin₁ : FiniteDimensional 𝕜 S₀.ker := finiteDimensional_ker_id_sub_rclike T₀ hT₀
  have hfin₂ : FiniteDimensional 𝕜 S₀star.ker := finiteDimensional_ker_id_sub_rclike T₀star hT₀star
  obtain ⟨hS₀_fred, h_coker_eq⟩ := isFredholm_and_finrank_quotient_eq_id_sub_rclike T₀ hT₀
  have : S₀.range.CoFG := hS₀_fred.finite_coker
  have : FiniteDimensional 𝕜 (X ⧸ S₀.range) := hS₀_fred.finite_coker
  let γ : ℝ → (X →L[𝕜] X) := fun t => ContinuousLinearMap.id 𝕜 X - (t : 𝕜) • T₀
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_fred : ∀ t : ℝ, (γ t).IsFredholm := fun t =>
    (isFredholm_and_finrank_quotient_eq_id_sub_rclike ((t : 𝕜) • T₀) (hT₀.smul (t : 𝕜))).1
  have h_idx_cont : Continuous (fun t : ℝ => (γ t).index) :=
    ContinuousLinearMap.index_continuousOn_isFredholm.comp_continuous hγ_cont hγ_fred
  have h_idx_sub : (Set.range (fun t : ℝ => (γ t).index)).Subsingleton := by
    rw [← image_univ]
    exact (isPreconnected_univ.image _ h_idx_cont.continuousOn).subsingleton
  have h_idx_eq : (γ 1).index = (γ 0).index := h_idx_sub ⟨1, rfl⟩ ⟨0, rfl⟩
  have hγ1 : γ 1 = S₀ := by simp [γ, S₀]
  have hγ0 : γ 0 = ContinuousLinearMap.id 𝕜 X := by simp [γ]
  have hid_idx : (ContinuousLinearMap.id 𝕜 X).index = 0 := LinearMap.index_id
  rw [hγ1, hγ0, hid_idx] at h_idx_eq
  have h_finrank_coker : Module.finrank 𝕜 S₀.ker = Module.finrank 𝕜 (X ⧸ S₀.range) := by
    have := S₀.toLinearMap.index_eq_finrank_sub
    lia
  exact ⟨hfin₁, hfin₂, h_finrank_coker.trans h_coker_eq⟩

end AnalysisBase.FunctionalAnalysis
