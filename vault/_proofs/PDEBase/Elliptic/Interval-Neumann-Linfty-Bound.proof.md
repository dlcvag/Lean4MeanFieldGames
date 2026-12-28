---
note: "Interval-Neumann-Linfty-Bound"
lean_digest: "sha256:b927eda113b054f664686525be1509443195b1a83f98535db005207e0cee47fc"
---

<!-- generated:start -->
# Proof of L-infinity bound for the Neumann problem on (0, 1)

The record of the Lean proof of [[Interval-Neumann-Linfty-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_neumann_linfty_bound`, in `PDEBase.Elliptic.IntervalMaximumPrinciple`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Interval-Neumann-Maximum-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `abs_le`, `inv_zero`, `one_mul`
- Mathlib.Analysis (2): `ENNReal.rpow_zero`, `Real.enorm_eq_ofReal_abs`
- Mathlib.Basic (3): `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.MeasureTheory (8): `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.memLp_top_of_bound`, `measurableSet_Ioo`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `le_refl`

The proof also uses 88 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
