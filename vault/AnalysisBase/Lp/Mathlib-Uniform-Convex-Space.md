---
type: "definition"
title: "Uniformly convex normed space"
summary: "Seminormed group in which the unit sphere has a strictly positive modulus of convexity."
tags: ["analysis", "functional-analysis", "lp"]
aliases: []
lean: ["UniformConvexSpace"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a seminormed additive commutative group. The space $E$ is uniformly convex (*UniformConvexSpace* $E$) if for every $\varepsilon > 0$ there exists $\delta > 0$ such that for all unit vectors $x, y \in E$ with $\|x\| = 1$ and $\|y\| = 1$,
$$
\|x - y\| \ge \varepsilon \implies \|x + y\| \le 2 - \delta.
$$

## Why it matters

Used in [[Lp-Uniformly-Convex-Two]] and [[Lp-Uniformly-Convex]] to record the uniform convexity of $L^p(\alpha, \mu; \mathbb{R})$ for $1 < p < \infty$ deduced from [[Clarkson-First-Inequality]] and [[Clarkson-Second-Inequality]], which in turn implies reflexivity via the Milman–Pettis theorem.

## Behaviour

- Stated on the unit sphere ($\|x\| = 1$ and $\|y\| = 1$); when $E$ is a real normed space (`NormedSpace ℝ E`), Mathlib proves that this is equivalent to the closed-unit-ball formulation ($\|x\| \le 1$, $\|y\| \le 1$, $\|x - y\| \ge \varepsilon \implies \|x + y\| \le 2 - \delta$).
- If $E = \{0\}$ is the trivial space, no vectors satisfy $\|x\| = 1$, so `UniformConvexSpace E` holds vacuously.

## Fidelity

Matches Clarkson's definition of uniform convexity of a normed space (typically stated equivalently with $\|(x + y)/2\| \le 1 - \delta/2$ for $\|x\| \le 1$, $\|y\| \le 1$, and $\|x - y\| \ge \varepsilon$).

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `UniformConvexSpace`, in `Mathlib.Analysis.Convex.Uniform`

```lean
UniformConvexSpace.{u_1} (E : Type u_1) [SeminormedAddCommGroup E] : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
