---
type: "theorem"
title: "Density of a Subspace via Trivial Annihilator"
summary: "A linear subspace of a real normed space is dense if and only if its annihilator in the continuous dual is trivial."
tags: ["analysis", "functional-analysis", "hahn-banach", "annihilators"]
aliases: ["Brezis Corollary 1.8"]
lean: ["AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Annihilators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space and let $F$ be a linear subspace of $E$. Then $F$ is dense in $E$ if and only if its annihilator

$$F^\perp = \{f \in E' \mid \forall x \in F,\; \langle f, x \rangle = 0\}$$

in the continuous dual $E'$ is the zero subspace $\{0\}$.

## Why it matters

This is the standard Hahn–Banach density criterion used throughout functional analysis and PDEs to prove that a subspace of test functions or smooth functions is dense in a Banach space.

## Proof idea

By the biorthogonal closure identity $(F^\perp)^\perp = \overline{F}$, density $\overline{F} = E$ is equivalent to $(F^\perp)^\perp = E$, which holds if and only if every $f \in F^\perp$ vanishes on all of $E$, i.e., $F^\perp = \{0\}$.

## Fidelity

This is Brezis (2011), Corollary 1.8 and Remark 5, printed p. 8. The Lean statement expresses $F^\perp$ via Mathlib's `F.orthogonalBilin (topDualPairing ℝ E).flip` in `StrongDual ℝ E` and density as `Dense (F : Set E)`. Vacuity check: holds for any real normed space $E$ and subspace $F$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`

**Lean:** `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

```lean
AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Submodule ℝ E) :
  Dense ↑F ↔ Submodule.orthogonalBilin (topDualPairing ℝ E).flip F = ⊥
```

**Proof record:** [[Dense-Subspace-Iff-Annihilator-Trivial.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
