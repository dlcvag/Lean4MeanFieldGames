---
type: "theorem"
title: "Closed Range Theorem for Bounded Linear Operators"
summary: "For a bounded linear operator A between real Banach spaces, R(A) is closed if and only if R(A*) is closed, if and only if R(A) = N(A*)^perp, if and only if R(A*) = N(A)^perp."
tags: ["analysis", "functional-analysis", "banach-spaces", "closed-range"]
aliases: ["Brezis Theorem 2.19", "Banach Closed Range Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.closed_range_theorem"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces and let $A : E \to F$ be a continuous linear operator with Banach adjoint $A^* : F' \to E'$ given by precomposition $(A^* v)(x) = v(A x)$. Then the following four properties are equivalent:
- $R(A)$ is closed in $F$;
- $R(A^*)$ is closed in $E'$;
- $R(A) = N(A^*)^\perp$;
- $R(A^*) = N(A)^\perp$.

## Why it matters

Banach's closed range theorem is the core solvability criterion for linear operator equations $A u = f$ and adjoint equations $A^* v = g$ in Banach spaces, characterizing when compatibility conditions ($f \in N(A^*)^\perp$) are both necessary and sufficient.

## Proof idea

Since $N(A^*)^\perp = \overline{R(A)}$, the first and third conditions are equivalent. If $R(A)$ is closed, the open mapping theorem gives bounded preimages in $E$, allowing any $f \in N(A)^\perp$ to factor through $A$ and extend to $F'$ via Hahn–Banach, proving $R(A^*) = N(A)^\perp$ (which is closed). Conversely, if $R(A^*)$ is closed, an open-mapping / Baire-category argument on $R(A^*)$ shows $A$ maps the unit ball of $E$ onto a neighborhood of $0$ in $\overline{R(A)}$, forcing $R(A) = \overline{R(A)}$.

## Fidelity

This is Brezis (2011), Theorem 2.19, printed p. 46, specialized from densely defined closed unbounded operators to continuous linear operators `A : E →L[ℝ] F` between real Banach spaces, with Banach adjoint `(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`. The four-way equivalence is formulated as three `↔` equivalences anchored at `IsClosed (A.range : Set F)`. Vacuity check: holds for any bounded linear operator between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange`

**Lean:** `AnalysisBase.FunctionalAnalysis.closed_range_theorem`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

```lean
AnalysisBase.FunctionalAnalysis.closed_range_theorem.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F) :
  (IsClosed ↑(↑A).range ↔ IsClosed ↑(↑(ContinuousLinearMap.precomp ℝ A)).range) ∧
    (IsClosed ↑(↑A).range ↔
        (↑A).range =
          Submodule.orthogonalBilin (topDualPairing ℝ F) (↑(ContinuousLinearMap.precomp ℝ A)).ker) ∧
      (IsClosed ↑(↑A).range ↔
        (↑(ContinuousLinearMap.precomp ℝ A)).range =
          Submodule.orthogonalBilin (topDualPairing ℝ E).flip (↑A).ker)
```

**Proof record:** [[Closed-Range-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
