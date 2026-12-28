---
type: "theorem"
title: "McCann's pointwise matrix trace bound"
summary: "If (1-1/d) P <= m P' and P >= 0, then P tr((KR)^2) + (mP' - P)(tr KR)^2 >= 0 for K positive semidefinite and R symmetric."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.mccann_matrix_trace_nonneg"]
challenge: "Challenges.AnalysisBase.Convex.TraceSquareInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, let $K,R$ be real $d\times d$ matrices with $K$ positive semidefinite and $R$ symmetric, and let $m,P,P'$ be real numbers with $P\ge0$ and $(1-1/d)P\le mP'$. Then
$$P\operatorname{tr}\bigl((KR)^2\bigr)+(mP'-P)\bigl(\operatorname{tr}(KR)\bigr)^2\ge0.$$
It uses [[Trace-Product-Square-Dimension-Bound]].

## Why it matters

It is the pointwise algebraic core of McCann's displacement-convexity criterion for functionals $\int U(m)$, where $P=rU'(r)-U(r)$ is the pressure and $mP'\ge(1-1/d)P$ is McCann's condition.

## Proof idea

By [[Trace-Product-Square-Dimension-Bound]], $\operatorname{tr}((KR)^2)\ge(\operatorname{tr}KR)^2/d$, and $P\ge0$ lets one replace the first term by $P(\operatorname{tr}KR)^2/d$. The sum is then at least $(mP'-(1-1/d)P)(\operatorname{tr}KR)^2\ge0$.

## Fidelity

The condition is McCann's, stated here as a pointwise inequality between real numbers $m,P,P'$ so that no regularity of $U$ is needed; no printed source states this matrix form, which is a project lemma. The hypothesis $1\le d$ is needed so that $1/d$ is meaningful. The statement is not vacuous: $K=R=I$, $P=1$, $mP'=1$ gives $d+0\ge0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.TraceSquareInequalities`

**Lean:** `AnalysisBase.Convex.mccann_matrix_trace_nonneg`, in `AnalysisBase.Convex.TraceSquareInequalities`

```lean
AnalysisBase.Convex.mccann_matrix_trace_nonneg {d : ℕ} (hd : 1 ≤ d) {K R : Matrix (Fin d) (Fin d) ℝ}
  (hK : K.PosSemidef) (hR : R.IsSymm) {m P P' : ℝ} (hP0 : 0 ≤ P)
  (hMcCann : (1 - 1 / ↑d) * P ≤ m * P') :
  0 ≤ P * (K * R * (K * R)).trace + (m * P' - P) * (K * R).trace ^ 2
```

**Proof record:** [[McCann-Matrix-Trace-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
