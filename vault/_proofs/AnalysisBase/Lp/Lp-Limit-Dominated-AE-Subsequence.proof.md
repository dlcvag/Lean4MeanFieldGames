---
note: "Lp-Limit-Dominated-AE-Subsequence"
lean_digest: "sha256:f9c7717362536a0192b72b7c50b7dde2b4e80be9cc5bfa492efaa3884db0d485"
---

<!-- generated:start -->
# Proof of Dominated almost-everywhere convergent subsequence of an $L^p$-convergent sequence

The record of the Lean proof of [[Lp-Limit-Dominated-AE-Subsequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lp_limit_dominated_ae_subsequence`, in `AnalysisBase.Lp.ConvergenceTheorems`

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

- Mathlib.Algebra (7): `abs_add_le`, `add_le_add_right`, `add_zero`, `inv_inv`, `le_abs_self`, `mul_one`, `pow_one`
- Mathlib.Analysis (3): `ENNReal.tsum_geometric`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (4): `ENNReal.inv_pos`, `ENNReal.ofNat_ne_top`, `ENNReal.one_sub_inv_two`, `ENNReal.pow_pos`
- Mathlib.MeasureTheory (12): `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.hasSum_coeFn_tsum`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.abs`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_norm`
- Mathlib.Order (9): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_max_left`, `le_max_right`, `le_rfl`, `ne_top_of_le_ne_top`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (5): `ENNReal.tsum_le_tsum`, `HasSum.summable`, `Summable.tendsto_atTop_zero`, `eventually_le_nhds`, `le_hasSum`

The proof also uses 170 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
