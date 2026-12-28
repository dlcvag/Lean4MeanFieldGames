---
type: "definition"
title: "Banach-space adjoint of an unbounded linear operator"
summary: "Defines the dual-space adjoint $A^* : D(A^*) \\subseteq F^* \\to E^*$ of an unbounded linear operator $A : D(A) \\subseteq E \\to F$ between real normed spaces."
tags: ["analysis", "functional-analysis", "unbounded-operators", "duality"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.banachAdjoint", "AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_domain_iff", "AnalysisBase.FunctionalAnalysis.banachAdjoint_apply_eq_and_unique", "AnalysisBase.FunctionalAnalysis.toPMap_banachAdjoint_eq_precomp"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ and $F$ be real normed spaces and let $A : D(A) \subseteq E \to F$ be a partially defined linear operator. The **Banach-space adjoint** $A^* : D(A^*) \subseteq F^* \to E^*$ is the partially defined linear operator whose domain is
$$
D(A^*) = \bigl\{v \in F^* : \exists c \ge 0,\; \forall u \in D(A),\; \lvert v(A u) \rvert \le c \Vert u \Vert_E\bigr\}.
$$
When $D(A)$ is dense in $E$, for every $v \in D(A^*)$ the functional $A^* v \in E^*$ is the unique continuous linear functional on $E$ satisfying
$$
(A^* v)(u) = v(A u) \qquad \text{for all } u \in D(A).
$$
Moreover, if $T : E \to F$ is a continuous linear operator restricted to a dense subspace $p \subseteq E$, then its Banach-space adjoint coincides on all of $F^*$ with the bounded transpose $T^* = T.\mathrm{precomp}$, and $\Vert T^* \Vert = \Vert T \Vert$.

The adjoint is the source's only when $D(A)$ is dense: then $A^*v$ is determined by the identity above. When $D(A)$ is not dense, the Lean definition still has the domain $D(A^*)$ above but sets $A^*v=0$, which is a convention and not an adjoint in the source's sense. Every statement in the library about the values of $A^*$ assumes that $D(A)$ is dense.

## Why it matters

Mathlib defines `LinearPMap.adjoint` only on inner product spaces via Riesz representation; `banachAdjoint` supplies the general Banach-space dual adjoint needed for closed-range theorems, reflexive biduality $A^{**} = A$, and unbounded operators on $L^p$ spaces.

## Proof idea

For $v \in D(A^*)$, the linear functional $u \mapsto v(Au)$ on $D(A)$ is uniformly continuous and extends uniquely by density to a continuous linear functional on $E$ (using completeness of $\mathbb{R}$). Outside the densely-defined regime, `banachAdjoint` returns $0$ on `toFun`, matching Mathlib's `LinearPMap.adjoint` convention.

## Fidelity

This is Brezis (2011), Section 2.6, Definition of the adjoint $A^*$ and Remarks 14 & 16, printed pp. 43–45. Completeness of $E$ and $F$ is not needed (as Brezis notes in Remark 14, p. 44) and is omitted.

Vacuity check: every theorem characterizing `banachAdjoint A` explicitly assumes `Dense (A.domain : Set E)` so the non-dense `0` branch is never used; bounded linear operators restricted to dense subspaces witness non-vacuity.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.banachAdjoint`, in `AnalysisBase.Spec.FunctionalAnalysis.UnboundedAdjoint`

```lean
AnalysisBase.FunctionalAnalysis.banachAdjoint.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : E →ₗ.[ℝ] F) : StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
