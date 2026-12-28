---
type: "theorem"
title: "Trace of a product with a positive semidefinite matrix is controlled by the trace of its square"
summary: "For K positive semidefinite and R symmetric, (tr KR)^2 is at most d tr((KR)^2)."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d"]
challenge: "Challenges.AnalysisBase.Convex.TraceSquareInequalities"
task: "CONVEX-PSD-TRACE-SQUARE-INEQUALITIES"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$ and let $K,R$ be real $d\times d$ matrices with $K$ positive semidefinite and $R$ symmetric. Then
$$(\operatorname{tr}(KR))^2\le d\,\operatorname{tr}\bigl((KR)(KR)\bigr).$$

## Why it matters

It is the Cauchy-Schwarz step behind McCann-type conditions on the Hessian of a displacement; see [[McCann-Matrix-Trace-Bound]].

## Proof idea

Diagonalize $K=U\,\mathrm{diag}(\lambda)\,U^{\top}$ and put $R'=U^{\top}RU$, which is symmetric. Then $\operatorname{tr}(KR)=\sum_i\lambda_iR'_{ii}$ and $\operatorname{tr}((KR)^2)=\sum_{i,j}\lambda_i\lambda_jR'^2_{ij}\ge\sum_i\lambda_i^2R'^2_{ii}$ since $\lambda\ge0$. Cauchy-Schwarz over $d$ terms finishes.

## Fidelity

A project lemma: no printed source states it in this form. Both hypotheses are used as Mathlib defines them: positive semidefinite means Hermitian with a nonnegative quadratic form, and symmetric means equal to the transpose. $K$ need not commute with $R$. The statement is not vacuous: $K=R=I$ gives $d^2\le d\cdot d$, with equality, and $d=0$ gives $0\le0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.TraceSquareInequalities`

**Lean:** `AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d`, in `AnalysisBase.Convex.TraceSquareInequalities`

```lean
AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d {d : ℕ} {K R : Matrix (Fin d) (Fin d) ℝ}
  (hK : K.PosSemidef) (hR : R.IsSymm) : (K * R).trace ^ 2 ≤ ↑d * (K * R * (K * R)).trace
```

**Proof record:** [[Trace-Product-Square-Dimension-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
