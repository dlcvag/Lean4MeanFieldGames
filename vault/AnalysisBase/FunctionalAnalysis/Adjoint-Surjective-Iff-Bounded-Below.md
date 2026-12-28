---
type: "theorem"
title: "Surjectivity of the Adjoint via Lower Bounds on the Operator"
summary: "The Banach adjoint A* of a bounded linear operator A between real Banach spaces is surjective if and only if A is bounded below, if and only if A is injective with closed range."
tags: ["analysis", "functional-analysis", "banach-spaces", "closed-range"]
aliases: ["Brezis Theorem 2.21"]
lean: ["AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces and let $A : E \to F$ be a continuous linear operator with Banach adjoint $A^* : F' \to E'$ given by $(A^* v)(x) = v(A x)$. Then the following three properties are equivalent:
- $A^*$ is surjective;
- there exists $C > 0$ such that $\|u\|_E \le C \|A u\|_F$ for all $u \in E$;
- $N(A) = \{0\}$ and $R(A)$ is closed in $F$.

## Why it matters

This dualizes the surjectivity criterion: solving $A^* v = g$ for every $g \in E'$ is equivalent to an a priori coercivity-type bound $\|u\| \le C \|A u\|$ on the primal operator $A$.

## Proof idea

By the closed range theorem, $R(A^*) = E'$ implies $R(A^*)$ is closed, so $R(A)$ is closed and $N(A)^\perp = E'$, forcing $N(A) = \{0\}$; conversely, $N(A) = \{0\}$ and $R(A)$ closed imply $R(A^*) = N(A)^\perp = E'$. By the open mapping theorem, $N(A) = \{0\}$ and $R(A)$ closed are equivalent to $A$ being bounded below.

## Fidelity

This is Brezis (2011), Theorem 2.21, printed pp. 47–48, specialized from densely defined closed unbounded operators to continuous linear operators `A : E →L[ℝ] F` between real Banach spaces. Vacuity check: holds for any bounded linear operator between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange`

**Lean:** `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

```lean
AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F) :
  (Function.Surjective ⇑(ContinuousLinearMap.precomp ℝ A) ↔ ∃ C > 0, ∀ (u : E), ‖u‖ ≤ C * ‖A u‖) ∧
    (Function.Surjective ⇑(ContinuousLinearMap.precomp ℝ A) ↔ (↑A).ker = ⊥ ∧ IsClosed ↑(↑A).range)
```

**Proof record:** [[Adjoint-Surjective-Iff-Bounded-Below.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
