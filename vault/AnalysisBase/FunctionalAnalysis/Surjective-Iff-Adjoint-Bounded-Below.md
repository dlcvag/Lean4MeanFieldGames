---
type: "theorem"
title: "Surjectivity of a Bounded Operator via Lower Bounds on Its Adjoint"
summary: "A bounded linear operator A between real Banach spaces is surjective if and only if its adjoint A* is bounded below, if and only if A* is injective with closed range."
tags: ["analysis", "functional-analysis", "banach-spaces", "closed-range"]
aliases: ["Brezis Theorem 2.20"]
lean: ["AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces and let $A : E \to F$ be a continuous linear operator with Banach adjoint $A^* : F' \to E'$ given by $(A^* v)(x) = v(A x)$. Then the following three properties are equivalent:
- $A$ is surjective;
- there exists $C > 0$ such that $\|v\|_{F'} \le C \|A^* v\|_{E'}$ for all $v \in F'$;
- $N(A^*) = \{0\}$ and $R(A^*)$ is closed in $E'$.

## Why it matters

This reduces proving surjectivity of a linear PDE or functional operator $A$ to establishing a single a priori lower-bound estimate $\|v\| \le C \|A^* v\|$ for its adjoint.

## Proof idea

By the closed range theorem and $N(A^*) = R(A)^\perp$, surjectivity $R(A) = F$ is equivalent to $N(A^*) = \{0\}$ and $R(A^*)$ closed. For any bounded operator between Banach spaces (here $A^* : F' \to E'$), injectivity together with closed range is equivalent by the open mapping theorem to being bounded below ($\|v\| \le C \|A^* v\|$).

## Fidelity

This is Brezis (2011), Theorem 2.20, printed p. 47, specialized from densely defined closed unbounded operators to continuous linear operators `A : E →L[ℝ] F` between real Banach spaces. Vacuity check: holds for any bounded linear operator between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange`

**Lean:** `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

```lean
AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (A : E →L[ℝ] F) :
  (Function.Surjective ⇑A ↔
      ∃ C > 0, ∀ (v : StrongDual ℝ F), ‖v‖ ≤ C * ‖(ContinuousLinearMap.precomp ℝ A) v‖) ∧
    (Function.Surjective ⇑A ↔
      (↑(ContinuousLinearMap.precomp ℝ A)).ker = ⊥ ∧
        IsClosed ↑(↑(ContinuousLinearMap.precomp ℝ A)).range)
```

**Proof record:** [[Surjective-Iff-Adjoint-Bounded-Below.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
