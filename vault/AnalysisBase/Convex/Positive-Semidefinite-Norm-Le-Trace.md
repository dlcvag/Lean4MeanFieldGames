---
type: "theorem"
title: "Operator norm of a positive semidefinite map is at most its trace"
summary: "A positive semidefinite map on a finite-dimensional real inner product space has operator norm at most its trace."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.opNorm_le_trace_of_isPositive"]
challenge: "Challenges.AnalysisBase.Convex.HessianTraceInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space and $P:E\to E$ a linear map that is positive semidefinite (symmetric with $\langle Pv,v\rangle\ge0$). Then $\|P\|\le\operatorname{tr}P$.

## Why it matters

It bounds the full Hessian of a convex function by its Laplacian, which turns semiconcavity bounds on the Laplacian into bounds on the whole second derivative.

## Proof idea

Take an orthonormal eigenbasis $b_i$ with eigenvalues $\mu_i\ge0$. Then $\operatorname{tr}P=\sum\mu_i=:T$, $\mu_i\le T$, and $\|Pv\|^2=\sum_i\mu_i^2\langle b_i,v\rangle^2\le T^2\|v\|^2$.

## Fidelity

A project lemma: no printed source states this result, so the note lists no sources; it is a standard fact of linear algebra, recorded for the library's trace estimates. The statement uses Mathlib's `LinearMap.IsPositive` and `LinearMap.trace`, and the operator norm of the associated continuous linear map; in finite dimension every linear map is continuous. The case $E=0$ gives $0\le0$. Mathlib has `IsPositive.trace_nonneg` but not this bound.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.HessianTraceInequalities`

**Lean:** `AnalysisBase.Convex.opNorm_le_trace_of_isPositive`, in `AnalysisBase.Convex.HessianTraceInequalities`

```lean
AnalysisBase.Convex.opNorm_le_trace_of_isPositive.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : E →L[ℝ] E} (hP : (↑P).IsPositive) :
  ‖P‖ ≤ (LinearMap.trace ℝ E) ↑P
```

**Proof record:** [[Positive-Semidefinite-Norm-Le-Trace.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
