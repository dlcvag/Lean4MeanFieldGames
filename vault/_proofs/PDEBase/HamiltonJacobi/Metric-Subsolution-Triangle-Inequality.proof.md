---
note: "Metric-Subsolution-Triangle-Inequality"
lean_digest: "sha256:c7f5205594e134280df79b6ed22d72cdee8f1663c7e6bbc1f9560789b7ff2414"
---

<!-- generated:start -->
# Proof of Triangle inequality for the metric function m_mu

The record of the Lean proof of [[Metric-Subsolution-Triangle-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.metricSubsolution_triangle`, in `PDEBase.HamiltonJacobi.MetricSubsolutions`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Metric-Subsolution-Function]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subdifferential-Within]]
- [[Mathlib-Convex-On]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Maximal-Subsolution-Lipschitz]]
- [[Maximal-Subsolution-Global-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `neg_neg_of_pos`, `sub_add_cancel`, `sub_self`, `sub_zero`
- Mathlib.Analysis (5): `Real.norm_eq_abs`, `dist_sub_eq_dist_add_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Order (10): `Filter.Ici_mem_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `ciInf_le`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (3): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `lipschitzWith_iff_dist_le_mul`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
