---
note: "Interval-Sobolev-Zero-Dual"
lean_digest: "sha256:b1cff18c7be341a6f7c0d17d0e6a07cff1015311ebd97b1a8bde5d8c7c94baa7"
---

<!-- generated:start -->
# Proof of Dual representation of $W_0^{1,p}(I)$

The record of the Lean proof of [[Interval-Sobolev-Zero-Dual]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation`, in `AnalysisBase.Sobolev.IntervalDual`
- `AnalysisBase.Sobolev.existsUnique_intervalSobolevZero_functional`, in `AnalysisBase.Sobolev.IntervalDual`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Interval-Sobolev-Spaces]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Real.ringHom_apply`, `abs_add_le`, `add_le_add`, `add_zero`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `map_add`, `mul_add`, `mul_le_mul_of_nonneg_right`, `one_mul`, `smul_zero`, `zero_add`
- Mathlib.Analysis (11): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `Real.norm_eq_abs`, `WithLp.norm_toLp_fst`, `WithLp.norm_toLp_snd`, `WithLp.ofLp_injective`, `WithLp.prod_norm_eq_of_L1`, `exists_extension_norm_eq`, `norm_add_le`, `norm_nonneg`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (7): `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.integrable_mul`
- Mathlib.Order (6): `LE.le.trans`, `le_antisymm`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `max_le`
- Mathlib.Topology (2): `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
