---
type: "definition"
title: "Convex function on a subset"
summary: "Convexity of a function with respect to a subset and scalar semiring."
tags: ["analysis", "convexity"]
aliases: []
lean: ["ConvexOn"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K}$ be an ordered semiring acting on an additive commutative monoid $E$ and on a partially ordered additive commutative monoid $\beta$. A function $f : E \to \beta$ is convex on a subset $s \subseteq E$ (*ConvexOn* $\mathbb{K}\; s\; f$) if $s$ is a convex set over $\mathbb{K}$ and, for all $x, y \in s$ and all $a, b \in \mathbb{K}$ with $a \ge 0$, $b \ge 0$, and $a + b = 1$,
$$
f(a x + b y) \le a f(x) + b f(y).
$$

## Why it matters

Used in [[Vallee-Poussin]] and [[Vallee-Poussin-Converse]] to state the convexity of the superlinear test function $\Phi : [0, \infty) \to \mathbb{R}$ on $[0, \infty)$, and throughout the convex analysis and variational inequality chapters.

## Behaviour

- On the empty set $s = \emptyset$, `ConvexOn 𝕜 ∅ f` holds vacuously for every function $f$.
- Includes `Convex 𝕜 s` as part of the conjunction, so `ConvexOn 𝕜 s f` is false whenever the domain $s$ is not convex, regardless of how $f$ behaves.

## Fidelity

Matches the standard textbook definition of a function convex on a convex subset $s \subseteq E$, generalized to ordered modules over an ordered semiring $\mathbb{K}$ (typically $\mathbb{K} = \mathbb{R}$ and $\beta = \mathbb{R}$ or $[-\infty, \infty]$).

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `ConvexOn`, in `Mathlib.Analysis.Convex.Function`

```lean
ConvexOn.{u_1, u_2, u_5} (𝕜 : Type u_1) {E : Type u_2} {β : Type u_5} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 E] [SMul 𝕜 β] (s : Set E)
  (f : E → β) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
