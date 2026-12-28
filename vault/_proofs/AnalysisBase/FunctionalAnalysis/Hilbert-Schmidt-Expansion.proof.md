---
note: "Hilbert-Schmidt-Expansion"
lean_digest: "sha256:ea724e6d11d7bb95ace2dd8ffaf0e81f9b7a2ae225403fe04fea83f23cf643f7"
---

<!-- generated:start -->
# Proof of Hilbert-Schmidt Eigenfunction Expansion Theorem

The record of the Lean proof of [[Hilbert-Schmidt-Expansion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_expansion`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Hilbert-Schmidt-Integral-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hilbert-Schmidt-Kernel-Compact]]
- [[Hilbert-Schmidt-Kernel-Self-Adjoint]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Finset.sum_congr`, `Finset.sum_empty`, `Finset.sum_insert`, `Finset.sum_map`, `Finset.sum_nonneg`, `Finset.sum_sdiff_eq_sub`, `Function.mem_support`, `Pi.add_apply`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `RingHom.id_apply`, `RingHomCompTriple.comp_apply`, `Submodule.eq_bot_iff`, `Submodule.mem_iInf`, `abs_of_nonneg`, `abs_pos`, `div_pos`, `inv_mul_cancel_left₀`, `map_zero`, `mul_comm`, `mul_inv_cancel_left₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_right_comm`, `one_div`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_le_sub_right`, `sub_self`, `zero_smul`
- Mathlib.Analysis (45): `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`, `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, `Filter.Tendsto.norm`, `HilbertBasis.coe_mkOfOrthogonalEqBot`, `HilbertBasis.hasSum_repr`, `HilbertBasis.orthonormal`, `HilbertBasis.repr_apply_apply`, `LinearMap.IsSymmetric.apply_clm`, `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`, `LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`, `Orthonormal.comp`, `Orthonormal.sum_inner_products_le`, `RCLike.conj_eq_iff_re`, `RCLike.conj_ofReal`, `RCLike.continuous_conj`, `RCLike.inner_apply`, `RCLike.norm_conj`, `RCLike.norm_ofReal`, `RCLike.ofReal_injective`, `RCLike.ofReal_ne_zero`, `RCLike.ofReal_pow`, `Real.continuous_sqrt`, `Real.norm_of_nonneg`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_zero`, `Real.sum_mul_le_sqrt_mul_sqrt`, `Submodule.iInf_orthogonal`, `Submodule.mem_orthogonal'`, `Summable.of_norm`, `dist_eq_norm`, `dist_zero_right`, `exists_hilbertBasis`, `inner_conj_symm`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_zero_left`, `inner_zero_right`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_sum_le`, `tendsto_iff_norm_sub_tendsto_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `not_finite_iff_infinite`
- Mathlib.Data (32): `Fin.snoc_castSucc`, `Fin.snoc_last`, `Finset.coe_image`, `Finset.coe_univ`, `Finset.exists_max_image`, `Finset.finite_toSet`, `Finset.induction_on`, `Finset.mem_image`, `Finset.mem_image_of_mem`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_map_of_mem`, `Finset.mem_univ`, `Fintype.card_coe`, `Fintype.card_fin`, `Fintype.card_le_of_injective`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Set.Finite.inter_of_left`, `Set.Finite.mem_toFinset`, `Set.Finite.subset`, `Set.Finite.toFinset.congr_simp`, `Set.Infinite.nonempty`, `Set.Infinite.sdiff`, `Set.Nonempty.some_mem`, `Set.ext`, `Set.image_univ`, `Set.infinite_univ`, `Set.mem_ofPred`, `Subtype.range_coe`, `Subtype.val_injective`, `Tuple.monotone_sort`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Module.End.hasEigenvalue_of_hasEigenvector`, `Module.End.mem_eigenspace_iff`, `Submodule.subset_span`
- Mathlib.Logic (3): `Equiv.apply_symm_apply`, `Equiv.injective`, `Function.injective_of_subsingleton`
- Mathlib.MeasureTheory (24): `Continuous.comp_aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.L2.inner_def`, `MeasureTheory.L2.integrable_inner`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.ext_iff`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`, `integral_ofReal`
- Mathlib.Order (26): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mem_cofinite`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `Set.Nonempty.some.congr_simp`, `Set.mem_iUnion`, `StrictMono.tendsto_atTop`, `eq_or_lt_of_le`, `le_max_left`, `le_rfl`, `lt_of_not_ge`, `lt_trichotomy`, `not_lt`
- Mathlib.Topology (26): `Continuous.tendsto`, `Equiv.hasSum_iff`, `Equiv.summable_iff`, `Equiv.tsum_eq`, `Filter.Tendsto.abs`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.sub`, `HasSum.mapL`, `HasSum.unique`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_nhds`, `Real.dist_eq`, `Submodule.subtypeL_apply`, `Summable.comp_injective`, `Summable.congr`, `Summable.hasSum`, `Summable.sum_le_tsum`, `Summable.tendsto_cofinite_zero`, `hasSum_subtype_iff_of_support_subset`, `hasSum_zero`, `isClosed_eq`, `le_of_tendsto`, `squeeze_zero`, `summable_of_sum_le`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 462 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
