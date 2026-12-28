---
note: "Static-Viscosity-Lipschitz-Coercive"
lean_digest: "sha256:5dd32ba8c1ca0d8ca09a325cc91546401f962c54b5a4a20fe9eea03447201ce8"
---

<!-- generated:start -->
# Proof of Bounded viscosity solutions of a coercive static equation are Lipschitz

The record of the Lean proof of [[Static-Viscosity-Lipschitz-Coercive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.staticViscosity_lipschitzWith_of_coercive`, in `PDEBase.HamiltonJacobi.StaticLipschitz`
- `PDEBase.HamiltonJacobi.staticViscosity_lipschitz_of_coercive`, in `PDEBase.HamiltonJacobi.StaticLipschitz`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Sup-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_zero`, `neg_neg_of_pos`, `neg_zero`, `zero_add`
- Mathlib.Analysis (4): `Real.norm_eq_abs`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (11): `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `ciInf_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (4): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 166 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
