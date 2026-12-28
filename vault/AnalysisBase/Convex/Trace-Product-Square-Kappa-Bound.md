---
type: "theorem"
title: "Lower bound on the trace of (KR)^2 when K dominates a multiple of the identity"
summary: "If K - kappa I is positive semidefinite with kappa >= 0 and R is symmetric, then kappa^2 tr(R^2) <= tr((KR)^2)."
tags: ["analysis", "linear-algebra", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq"]
challenge: "Challenges.AnalysisBase.Convex.TraceSquareInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $\kappa\ge0$ and let $K,R$ be real $d\times d$ matrices with $K-\kappa I$ positive semidefinite and $R$ symmetric. Then
$$\kappa^2\operatorname{tr}(R^2)\le\operatorname{tr}\bigl((KR)(KR)\bigr).$$

## Why it matters

It is the quantitative form of strict positivity of a diffusion or metric matrix $K\ge\kappa I$: the quadratic term $\operatorname{tr}((KR)^2)$ is coercive in $R$. Compare [[Trace-Product-Square-Dimension-Bound]].

## Proof idea

Diagonalize $K=U\,\mathrm{diag}(\lambda)\,U^{\top}$; the hypothesis gives $\lambda_i\ge\kappa\ge0$. With $R'=U^{\top}RU$ one has $\operatorname{tr}(R^2)=\sum_{i,j}R'^2_{ij}$ and $\operatorname{tr}((KR)^2)=\sum_{i,j}\lambda_i\lambda_jR'^2_{ij}\ge\kappa^2\sum_{i,j}R'^2_{ij}$.

## Fidelity

A project lemma: no printed source states it in this form. The sign condition $\kappa\ge0$ is needed and is a hypothesis; positive semidefiniteness of $K-\kappa I$ includes its symmetry. The statement is not vacuous: $K=\kappa I$ gives equality, and $\kappa=0$ gives $0\le\operatorname{tr}((KR)^2)$ for $K\succeq0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.TraceSquareInequalities`

**Lean:** `AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq`, in `AnalysisBase.Convex.TraceSquareInequalities`

```lean
AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
  {K R : Matrix (Fin d) (Fin d) ℝ} (hK : (K - κ • 1).PosSemidef) (hR : R.IsSymm) :
  κ ^ 2 * (R * R).trace ≤ (K * R * (K * R)).trace
```

**Proof record:** [[Trace-Product-Square-Kappa-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
