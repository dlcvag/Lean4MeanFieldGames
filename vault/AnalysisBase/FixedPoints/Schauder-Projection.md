---
type: "theorem"
title: "Schauder projection on a compact subset of a normed space"
summary: "Every nonempty compact subset of a real normed space admits an arbitrarily accurate continuous approximation mapping into the convex hull of a finite subset."
tags: ["analysis", "fixed-points"]
aliases: []
lean: ["AnalysisBase.FixedPoints.schauder_projection"]
challenge: "Challenges.AnalysisBase.FixedPoints.Schauder"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space, let $K \subseteq X$ be a nonempty compact subset, and let $\varepsilon > 0$. Then there exist a nonempty finite subset $s \subseteq K$ and a map $P : X \to X$ that is continuous on $K$ such that $P(K) \subseteq \operatorname{conv}(s)$ and $\|P(u) - u\| < \varepsilon$ for every $u \in K$.

## Why it matters

The Schauder projection reduces fixed-point problems on infinite-dimensional compact convex sets to finite-dimensional simplices, where Brouwer's fixed-point theorem applies.

## Proof idea

Cover the compact set $K$ by finitely many open balls $B(y_i, \varepsilon)$ centered at points $y_i \in K$ ($i \in s$). Define the continuous weights $w_i(u) = \max(\varepsilon - \|u - y_i\|, 0)$, whose sum is strictly positive on $K$, and set $P(u) = \sum_{i \in s} \bigl(w_i(u) / \sum_{j \in s} w_j(u)\bigr) y_i$. Then $P$ is continuous on $K$, takes values in $\operatorname{conv}(s)$, and satisfies $\|P(u) - u\| < \varepsilon$ on $K$.

## Fidelity

This formalizes Step 1 of the proof of Theorem 3 (Schauder's Fixed Point Theorem) in Evans (2010), Section 9.2.2, printed p. 538. Ambient completeness of $X$ is not needed and is omitted; the nonempty hypothesis on $K$ is stated explicitly.

Vacuity check: all hypotheses are standard Mathlib predicates (`K.Nonempty`, `IsCompact K`, `0 < ε`) and are satisfied by any nonempty compact set in a real normed space, with no hidden division-by-zero or vacuous derivative/integral issues.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FixedPoints.Schauder`

**Lean:** `AnalysisBase.FixedPoints.schauder_projection`, in `AnalysisBase.FixedPoints.Schauder`

```lean
AnalysisBase.FixedPoints.schauder_projection.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) {ε : ℝ}
  (hε : 0 < ε) :
  ∃ s P,
    s.Nonempty ∧
      ↑s ⊆ K ∧ ContinuousOn P K ∧ Set.MapsTo P K ((convexHull ℝ) ↑s) ∧ ∀ u ∈ K, ‖P u - u‖ < ε
```

**Proof record:** [[Schauder-Projection.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
