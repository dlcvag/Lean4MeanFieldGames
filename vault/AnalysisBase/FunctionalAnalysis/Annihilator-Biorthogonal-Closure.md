---
type: "theorem"
title: "Biorthogonal Closure of Subspaces and Dual Subspaces"
summary: "For a subspace M of E, (M^perp)^perp equals the norm closure of M; for a subspace N of E', (N^perp)^perp contains the norm closure of N and equals its weak-* closure."
tags: ["analysis", "functional-analysis", "hahn-banach", "annihilators", "weak-star"]
aliases: ["Brezis Proposition 1.9", "Brezis Remark 6"]
lean: ["AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Annihilators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $M$ be a linear subspace of $E$, and let $N$ be a linear subspace of the continuous dual $E'$. Write $M^\perp = \{f \in E' \mid \forall x \in M,\; \langle f, x \rangle = 0\}$ and $N^\perp = \{x \in E \mid \forall f \in N,\; \langle f, x \rangle = 0\}$. Then:
- $(M^\perp)^\perp = \overline{M}$, where $\overline{M}$ is the norm closure of $M$ in $E$;
- $\overline{N} \subseteq (N^\perp)^\perp$, where $\overline{N}$ is the norm closure of $N$ in $E'$;
- $(N^\perp)^\perp$ equals the weak-* closure of $N$ in $E'$ (that is, the preimage under the canonical map $E' \to (E', \sigma(E', E))$ of the topological closure of the image of $N$ in the weak-* topology).

## Why it matters

Biorthogonal closure links algebraic annihilation to topological closure in both the norm topology on $E$ and the weak-* topology on $E'$, forming the backbone of closed-range and adjoint theory.

## Proof idea

For $(M^\perp)^\perp = \overline{M}$, the inclusion $\overline{M} \subseteq (M^\perp)^\perp$ follows from closedness of pre-annihilators, and the reverse inclusion separates any $x \notin \overline{M}$ from $\overline{M}$ via geometric Hahn–Banach. For $N \subseteq E'$, norm closedness of annihilators gives $\overline{N} \subseteq (N^\perp)^\perp$, while weak-* closedness of annihilators and geometric Hahn–Banach in the locally convex space $(E', \sigma(E', E))$ (whose dual is $E$) give equality with the weak-* closure.

## Fidelity

This combines Brezis (2011), Proposition 1.9 and Remark 6, printed pp. 9–10. Annihilators and pre-annihilators are expressed with Mathlib's `Submodule.orthogonalBilin` and `topDualPairing ℝ E`, and the weak-* closure in `StrongDual ℝ E` is written via `StrongDual.toWeakDual.toLinearMap`. Vacuity check: holds for arbitrary subspaces $M$ and $N$ in any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`

**Lean:** `AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

```lean
AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Submodule ℝ E) (N : Submodule ℝ (StrongDual ℝ E)) :
  Submodule.orthogonalBilin (topDualPairing ℝ E)
        (Submodule.orthogonalBilin (topDualPairing ℝ E).flip M) =
      M.topologicalClosure ∧
    N.topologicalClosure ≤
        Submodule.orthogonalBilin (topDualPairing ℝ E).flip
          (Submodule.orthogonalBilin (topDualPairing ℝ E) N) ∧
      Submodule.orthogonalBilin (topDualPairing ℝ E).flip
          (Submodule.orthogonalBilin (topDualPairing ℝ E) N) =
        Submodule.comap (↑StrongDual.toWeakDual)
          (Submodule.map (↑StrongDual.toWeakDual) N).topologicalClosure
```

**Proof record:** [[Annihilator-Biorthogonal-Closure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
