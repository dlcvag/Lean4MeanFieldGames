---
type: "theorem"
title: "Trace of a positive semidefinite map against a negative semidefinite one"
summary: "If A is positive semidefinite and B negative semidefinite, then tr(AB) is at most 0, with no commutation assumed."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg"]
challenge: "Challenges.AnalysisBase.Convex.HessianTraceInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space and $A,B:E\to E$ linear with $A$ positive semidefinite and $-B$ positive semidefinite. Then $\operatorname{tr}(A\circ B)\le0$. No commutation of $A$ and $B$ is assumed.

## Why it matters

It is the sign of the trace of the product of a Hessian-type matrix with a matrix of the opposite sign, used for one-sided divergence bounds along a drift.

## Proof idea

Use an orthonormal eigenbasis $b_i$ of $A$ with eigenvalues $\mu_i\ge0$. Then $\operatorname{tr}(AB)=\sum_i\langle b_i,AB b_i\rangle=\sum_i\mu_i\langle b_i,Bb_i\rangle\le0$.

## Fidelity

A project lemma: no printed source states this result, so the note lists no sources; it is a standard fact of linear algebra, recorded for the library's trace estimates. Hypotheses use Mathlib's `LinearMap.IsPositive`, so symmetry of both maps is part of them, as in the usual definition of positive and negative semidefinite matrices. Both maps are linear maps on the space, with the composition `A ∘ₗ B`. The statement is not vacuous: $A=B=0$ gives $0\le0$, and for $A=\mathrm{id}$, $B=-\mathrm{id}$ it gives $-\dim E\le0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.HessianTraceInequalities`

**Lean:** `AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg`, in `AnalysisBase.Convex.HessianTraceInequalities`

```lean
AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E} (hA : A.IsPositive)
  (hB : (-B).IsPositive) : (LinearMap.trace ℝ E) (A ∘ₗ B) ≤ 0
```

**Proof record:** [[Trace-Comp-Nonpos.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
