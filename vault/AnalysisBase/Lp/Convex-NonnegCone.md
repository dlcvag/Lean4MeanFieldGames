---
type: "theorem"
title: "Convexity of the almost-everywhere nonnegative cone in Lp"
summary: "For any measure space and exponent in the extended nonnegative reals, the set of almost-everywhere nonnegative functions in Lp is convex."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.convex_nonnegCone"]
challenge: "Challenges.AnalysisBase.Lp.NonnegCone"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space and let $p \in [0, \infty]$. Then the set
$$
\{f \in L^p(\mu) : 0 \le f \text{ }\mu\text{-almost everywhere}\}
$$
is a convex subset of the real vector space $L^p(\mu)$.

## Why it matters

Together with [[IsClosed-NonnegCone]], it implies that the nonnegative cone of $L^p(\mu)$ is weakly sequentially closed ([[Ae-Nonneg-Of-Weakly-Tendsto]]), ensuring that weak limits of nonnegative densities remain nonnegative.

## Proof idea

For $f_1, f_2$ in the cone and $a, b \ge 0$ with $a + b = 1$, any representative of $a f_1 + b f_2$ in $L^p(\mu)$ agrees $\mu$-almost everywhere with $a f_1(x) + b f_2(x)$, which is $\mu$-almost everywhere nonnegative on the intersection of the full-measure sets where $f_1, f_2 \ge 0$.

## Fidelity

This result is standard and new to this project with no single source. In Lean, elements of `Lp ℝ p μ` are `AEEqFun` equivalence classes coerced to functions `α → ℝ`, and `p : ℝ≥0∞` ranges over the full interval $[0, \infty]$ with no `1 ≤ p` assumption (in Mathlib, `Lp ℝ p μ` is an $\mathbb{R}$-submodule of the almost-everywhere equivalence classes of strongly measurable functions for all $p$). For $p=0$ the space `Lp ℝ 0 μ` is not the zero subgroup: since `eLpNorm f 0 μ = 0` for every $f$, it contains every class of almost-everywhere strongly measurable functions, so the cone is then the nonnegative classes among all of them (for $\mu$ the unit Dirac mass, the constant $1$ is a nonzero element of the cone); the convexity statement and its proof hold for every $p$ including $p=0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NonnegCone`

**Lean:** `AnalysisBase.Lp.convex_nonnegCone`, in `AnalysisBase.Lp.NonnegCone`

```lean
AnalysisBase.Lp.convex_nonnegCone.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {p : ENNReal} : Convex ℝ {f | 0 ≤ᵐ[μ] ↑↑f}
```

**Proof record:** [[Convex-NonnegCone.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
