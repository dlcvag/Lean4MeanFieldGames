---
type: "theorem"
title: "Annihilators of Sums and Intersections of Closed Subspaces"
summary: "Relates the annihilators and pre-annihilators of sums and intersections of two closed subspaces of a real normed space."
tags: ["analysis", "functional-analysis", "annihilators"]
aliases: ["Brezis Proposition 2.14", "Brezis Corollary 2.15"]
lean: ["AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Annihilators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space and let $G$ and $L$ be closed linear subspaces of $E$. Then:
- $(G^\perp + L^\perp)^\perp = G \cap L$;
- $(G + L)^\perp = G^\perp \cap L^\perp$;
- $G^\perp + L^\perp \subseteq (G \cap L)^\perp$;
- $(G^\perp \cap L^\perp)^\perp = \overline{G + L}$, where $\overline{G + L}$ is the norm closure of $G + L$ in $E$.

## Why it matters

These four identities provide the basic duality calculus for sums and intersections of closed subspaces, and are the direct input to Brezis's closed-sum theorem.

## Proof idea

The algebraic identities $(G + L)^\perp = G^\perp \cap L^\perp$ and $G^\perp + L^\perp \subseteq (G \cap L)^\perp$ hold directly from the definition of annihilators. Applying the biorthogonal closure theorem $(M^\perp)^\perp = \overline{M}$ together with closedness of $G$ and $L$ yields $(G^\perp + L^\perp)^\perp = (G^\perp)^\perp \cap (L^\perp)^\perp = G \cap L$ and $(G^\perp \cap L^\perp)^\perp = ((G + L)^\perp)^\perp = \overline{G + L}$.

## Fidelity

This combines Brezis (2011), Proposition 2.14 and Corollary 2.15, printed p. 40. The Lean statement uses lattice join `⊔` for subspace sums, meet `⊓` for intersections, and `Submodule.orthogonalBilin` with `topDualPairing ℝ E` for annihilators. Vacuity check: holds for any closed subspaces $G, L$ of any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`

**Lean:** `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

```lean
AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (G L : Submodule ℝ E) (hG : IsClosed ↑G)
  (hL : IsClosed ↑L) :
  Submodule.orthogonalBilin (topDualPairing ℝ E)
        (Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊔
          Submodule.orthogonalBilin (topDualPairing ℝ E).flip L) =
      G ⊓ L ∧
    Submodule.orthogonalBilin (topDualPairing ℝ E).flip (G ⊔ L) =
        Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊓
          Submodule.orthogonalBilin (topDualPairing ℝ E).flip L ∧
      Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊔
            Submodule.orthogonalBilin (topDualPairing ℝ E).flip L ≤
          Submodule.orthogonalBilin (topDualPairing ℝ E).flip (G ⊓ L) ∧
        Submodule.orthogonalBilin (topDualPairing ℝ E)
            (Submodule.orthogonalBilin (topDualPairing ℝ E).flip G ⊓
              Submodule.orthogonalBilin (topDualPairing ℝ E).flip L) =
          (G ⊔ L).topologicalClosure
```

**Proof record:** [[Annihilator-Sum-Intersection.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
