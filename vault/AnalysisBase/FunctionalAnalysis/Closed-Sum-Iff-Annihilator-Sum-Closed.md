---
type: "theorem"
title: "Closedness of a Sum of Closed Subspaces via Annihilators"
summary: "For two closed subspaces G and L of a real Banach space, G + L is closed if and only if G^perp + L^perp is closed, if and only if G + L = (G^perp cap L^perp)^perp, if and only if G^perp + L^perp = (G cap L)^perp."
tags: ["analysis", "functional-analysis", "annihilators", "banach-spaces"]
aliases: ["Brezis Theorem 2.16"]
lean: ["AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Annihilators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $G$ and $L$ be closed linear subspaces of $E$. Then the following four properties are equivalent:
- $G + L$ is closed in $E$;
- $G^\perp + L^\perp$ is closed in the continuous dual $E'$;
- $G + L = (G^\perp \cap L^\perp)^\perp$;
- $G^\perp + L^\perp = (G \cap L)^\perp$.

## Why it matters

This is the subspace counterpart of the closed-range theorem, characterizing when the sum of two closed subspaces in a Banach space is closed via the corresponding dual sum in $E'$.

## Proof idea

Equivalence of the first and third conditions is immediate from $(G^\perp \cap L^\perp)^\perp = \overline{G + L}$. If $G + L$ is closed, the open mapping theorem gives bounded decompositions $z = x + y$ ($x \in G$, $y \in L$), allowing any $f \in (G \cap L)^\perp$ to be split into $G^\perp + L^\perp$ via Hahn–Banach. Conversely, if $G^\perp + L^\perp$ is closed, a Baire-category / open-mapping argument in the dual shows $(G \cap L)^\perp$ and bounded decomposition on the primal side, yielding closedness of $G + L$.

## Fidelity

This is Brezis (2011), Theorem 2.16, printed p. 41. The four-way equivalence is stated in Lean as a conjunction of three `↔` equivalences anchored at `IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)`. Completeness of $E$ is given by `[CompleteSpace E]`. Vacuity check: holds for any closed subspaces $G, L$ of any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`

**Lean:** `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

```lean
AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
  (hG : IsClosed ↑G) (hL : IsClosed ↑L) :
  (IsClosed ↑(G ⊔ L) ↔
      IsClosed
        ↑(Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊔
            Submodule.orthogonalBilin (topDualPairing ℝ E).flip L)) ∧
    (IsClosed ↑(G ⊔ L) ↔
        G ⊔ L =
          Submodule.orthogonalBilin (topDualPairing ℝ E)
            (Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊓
              Submodule.orthogonalBilin (topDualPairing ℝ E).flip L)) ∧
      (IsClosed ↑(G ⊔ L) ↔
        Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊔
            Submodule.orthogonalBilin (topDualPairing ℝ E).flip L =
          Submodule.orthogonalBilin (topDualPairing ℝ E).flip (G ⊓ L))
```

**Proof record:** [[Closed-Sum-Iff-Annihilator-Sum-Closed.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
