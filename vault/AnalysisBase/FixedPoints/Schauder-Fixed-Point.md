---
type: "theorem"
title: "Schauder's fixed-point theorem"
summary: "Every continuous self-map of a nonempty compact convex subset of a real normed space has a fixed point."
tags: ["analysis", "fixed-points"]
aliases: []
lean: ["AnalysisBase.FixedPoints.schauder_fixed_point"]
challenge: "Challenges.AnalysisBase.FixedPoints.Schauder"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, and let $K \subseteq X$ be a nonempty, compact, convex subset. Let $A : X \to X$ be continuous on $K$ and satisfy $A(K) \subseteq K$. Then there exists $u \in K$ such that $A(u) = u$.

## Why it matters

Schauder's fixed-point theorem is the infinite-dimensional generalization of Brouwer's fixed-point theorem and the core compactness tool for proving existence of solutions to nonlinear PDEs and mean-field game systems.

## Proof idea

For each $k \in \mathbb{N}$, apply [[Schauder-Projection]] with $\varepsilon = 1 / (k + 1)$ to obtain a finite subset $s_k \subseteq K$ and a continuous map $P_k : K \to \operatorname{conv}(s_k) \subseteq K$ with $\|P_k(v) - v\| < \varepsilon$ on $K$. On the finite-dimensional compact convex set $\operatorname{conv}(s_k)$, Brouwer's fixed-point theorem yields $u_k \in \operatorname{conv}(s_k) \subseteq K$ with $P_k(A(u_k)) = u_k$, hence $\|A(u_k) - u_k\| < 1 / (k + 1)$. By compactness of $K$, a subsequence converges to $u \in K$, and continuity of $A$ on $K$ gives $A(u) = u$.

## Fidelity

This formalizes Evans (2010), Section 9.2.2, Theorem 3 (Schauder's Fixed Point Theorem), printed p. 538. Three points differ slightly from the book's prose:

- $K$ is explicitly assumed nonempty (`K.Nonempty`), ruling out the vacuous empty-set counterexample where $\emptyset$ is compact and convex but contains no fixed point.
- Ambient completeness of $X$ is omitted since compactness of $K$ suffices.
- The self-map $A : K \to K$ is stated as an ambient function $A : X \to X$ with `ContinuousOn A K` and `Set.MapsTo A K K`, which is equivalent on nonempty $K$.

Vacuity check: all hypotheses are standard Mathlib predicates and are satisfied by any continuous self-map of a nonempty compact convex set.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FixedPoints.Schauder`

**Lean:** `AnalysisBase.FixedPoints.schauder_fixed_point`, in `AnalysisBase.FixedPoints.Schauder`

```lean
AnalysisBase.FixedPoints.schauder_fixed_point.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
  (hK_convex : Convex ℝ K) {A : X → X} (hA_cont : ContinuousOn A K) (hA_maps : Set.MapsTo A K K) :
  ∃ u ∈ K, A u = u
```

**Proof record:** [[Schauder-Fixed-Point.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
