---
note: "Quasi-Fejer-Liminf"
lean_digest: "sha256:bf943a3f12912d1d8c33b79b22dc2a5e75aad5eda02a38553f8580f55adcff51"
---

<!-- generated:start -->
# Proof of Quasi-Fejer lemma with liminf conclusion

The record of the Lean proof of [[Quasi-Fejer-Liminf]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.quasi_fejer`, in `AnalysisBase.FunctionalAnalysis.QuasiFejer`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Quasi-Fejer-Summability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `le_of_forall_pos_le_add`, `one_pos`, `zero_add`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.Frequently.mono`, `Filter.IsCoboundedUnder.of_frequently_le`, `Filter.isBoundedUnder_of`, `Filter.le_liminf_of_le`, `Filter.liminf_le_of_frequently_le`, `LT.lt.le`, `le_antisymm`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
