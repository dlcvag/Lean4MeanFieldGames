---
note: "Perron-Static-Uniqueness"
lean_digest: "sha256:8889c471cec9844c5297da9e084c2ce097c39c975e8ad295d787543a0e875a21"
---

<!-- generated:start -->
# Proof of The Perron solution of the static equation is unique

The record of the Lean proof of [[Perron-Static-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.perronStatic_unique_lipschitz`, in `PDEBase.HamiltonJacobi.PerronStaticUnique`
- `PDEBase.HamiltonJacobi.perronStatic_unique_bounded_continuous`, in `PDEBase.HamiltonJacobi.PerronStaticUnique`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Perron-Static-Subsolutions]]
- [[Perron-Static-Supremum]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Perron-Static-Viscosity-Solution]]
- [[Static-Viscosity-Lipschitz-Coercive]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Static-Viscosity-Uniqueness-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (6): `LinearIsometryEquiv.norm_map`, `LipschitzWith.ae_differentiableAt`, `dist_zero_right`, `gradient.eq_1`, `isBounded_iff_forall_norm_le`, `norm_fderiv_le_of_lipschitz`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.Measure.dense_of_ae`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `lt_of_not_ge`
- Mathlib.Topology (8): `Bornology.IsBounded.subset`, `Continuous.abs`, `Dense.closure_eq`, `IsClosed.closure_eq`, `LipschitzWith.continuous`, `Metric.isBounded_Icc`, `continuous_const`, `isClosed_le`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
