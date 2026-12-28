---
note: "Relative-Entropy-Interpolation"
lean_digest: "sha256:c1f69c6a02b01a80ecfbfc1571a2edbdfd5e459e0b31b6094342ec75c6f01af6"
---

<!-- generated:start -->
# Proof of Interpolation between relative entropy and integrability of the reference density

The record of the Lean proof of [[Relative-Entropy-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.relativeEntropy_interpolation_le`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `div_mul_cancel₀`, `div_pos`, `mul_assoc`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `sub_pos`, `sub_pos_of_lt`
- Mathlib.Analysis (7): `Continuous.rpow_const`, `Real.geom_mean_le_arith_mean2_weighted`, `Real.mul_rpow`, `Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.zero_rpow`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (9): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_mono`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (8): `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`
- Mathlib.Topology (4): `Continuous.comp`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `isCompact_univ_pi`

The proof also uses 223 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
