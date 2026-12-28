---
note: "Dominated-Subsequence"
lean_digest: "sha256:2482e67613d53cbbd8248bd3ddf37c4c1cd189c6975950787230c3bfda7131c8"
---

<!-- generated:start -->
# Proof of Dominated subsequences of convergent sequences in Lp

The record of the Lean proof of [[Dominated-Subsequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated`, in `AnalysisBase.Lp.DominatedSubsequence`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_le_add`, `add_sub_assoc`, `add_sub_cancel_left`, `pow_ne_zero`
- Mathlib.Analysis (5): `ENNReal.tsum_geometric_two`, `Real.norm_eq_abs`, `norm_add_le`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.MeasureTheory (12): `MeasureTheory.Lp.coeFn_tsum`, `MeasureTheory.Lp.enorm_toLp`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.memLp_congr_ae`, `MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top`
- Mathlib.Order (10): `Filter.Tendsto.eventually`, `Filter.extraction_forall_of_eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_lt`, `LT.lt.le`, `Ne.lt_top`, `bot_lt_iff_ne_bot`, `le_rfl`, `ne_of_lt`
- Mathlib.Topology (6): `ENNReal.le_tsum`, `ENNReal.tsum_le_tsum`, `Summable.le_tsum`, `Summable.tendsto_atTop_zero`, `gt_mem_nhds`, `tsum_congr`

The proof also uses 109 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
