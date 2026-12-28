---
type: "theorem"
title: "Uniform Convexity of Quotient Spaces"
summary: "The quotient of a uniformly convex real normed space by a closed linear subspace is uniformly convex."
tags: ["analysis", "functional-analysis", "quotient-spaces", "uniform-convexity"]
aliases: ["Brezis Proposition 11.12"]
lean: ["AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Quotients"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a uniformly convex real normed space and let $M \subseteq E$ be a closed linear subspace. Then the quotient space $E / M$ is uniformly convex.

## Why it matters

Quotients of uniformly convex spaces (such as $L^p$ and $W^{1,p}$ modulo constants for $1 < p < \infty$) remain uniformly convex, preserving uniqueness of nearest points and strong convergence from weak convergence plus norm convergence.

## Proof idea

Given $\varepsilon > 0$, choose $\delta > 0$ from the uniform convexity of $E$ for $\varepsilon / 2$. For cosets $q_1, q_2 \in E / M$ of norm at most $1$ with $\|q_1 - q_2\| \ge \varepsilon$, pick representatives $x_1, x_2 \in E$ with norms close to $1$, scale them into the closed unit ball of $E$, and apply uniform convexity in $E$ to bound $\|(q_1 + q_2) / 2\| \le 1 - \delta'$ for $\delta' = \min(1, \delta / 2)$.

## Fidelity

This is Brezis (2011), Proposition 11.12, printed p. 355. Uniform convexity is Mathlib's `UniformConvexSpace`, and completeness of $E$ is not needed because near-minimizing representatives suffice in the quotient norm. Vacuity check: holds for any uniformly convex real normed space $E$ and closed subspace $M$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Quotients`

**Lean:** `AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient`, in `AnalysisBase.FunctionalAnalysis.Quotients`

```lean
AnalysisBase.FunctionalAnalysis.uniformConvexSpace_quotient.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] (M : Submodule ℝ E)
  (hM : IsClosed ↑M) : UniformConvexSpace (E ⧸ M)
```

**Proof record:** [[Uniformly-Convex-Quotient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
