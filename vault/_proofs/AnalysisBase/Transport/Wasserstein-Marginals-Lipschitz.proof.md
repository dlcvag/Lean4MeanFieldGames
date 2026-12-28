---
note: "Wasserstein-Marginals-Lipschitz"
lean_digest: "sha256:2eb17c568ce8b1108559deed8dd0a8584e766e9bc448adc9c9262fba6d83e9ab"
---

<!-- generated:start -->
# Proof of The marginal maps on the Wasserstein space are 1-Lipschitz

The record of the Lean proof of [[Wasserstein-Marginals-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Transport.lipschitzWith_marginalFst`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.lipschitzWith_marginalSnd`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.marginalFst_pairLaw`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.marginalSnd_pairLaw`, in `AnalysisBase.Transport.LawOfL2`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Law-Of-L2-Random-Variable]]
- [[Wasserstein-Marginal-Maps]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `WithLp.measurable_ofLp`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.MeasureTheory (10): `AEMeasurable.map_map_of_aemeasurable`, `Measurable.aemeasurable`, `Measurable.comp`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.ProbabilityMeasure.toMeasure_injective`, `MeasureTheory.ProbabilityMeasure.toMeasure_map`, `measurable_edist_right`, `measurable_fst`, `measurable_snd`
- TauCeti.MeasureTheory (4): `TauCeti.WassersteinSpace.coe_map`, `TauCeti.WassersteinSpace.ext`, `TauCeti.WassersteinSpace.lipschitzWith_map`, `TauCeti.exists_coe_eq_map_of_memLp`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
