---
type: "theorem"
title: "Schaefer's fixed-point theorem"
summary: "A continuous compact nonlinear self-map of a real Banach space has a fixed point whenever the set of solutions to u = t A(u) for t in [0, 1] is bounded."
tags: ["analysis", "fixed-points"]
aliases: []
lean: ["AnalysisBase.FixedPoints.schaefer_fixed_point"]
challenge: "Challenges.AnalysisBase.FixedPoints.Schaefer"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real Banach space, and let $A : X \to X$ be continuous. Suppose that for every bounded subset $s \subseteq X$, the closure $\overline{A(s)}$ is compact in $X$, and that the set
$$
\{u \in X \mid \exists t \in [0, 1],\; u = t A(u)\}
$$
is bounded in $X$. Then there exists $u \in X$ such that $A(u) = u$.

## Why it matters

Schaefer's fixed-point theorem converts an a priori bound on a one-parameter homotopy family into existence of a fixed point without requiring one to construct an invariant compact convex set explicitly.

## Proof idea

Apply [[Schaefer-Fixed-Point-Convex]] to the closed convex subset $K = X$, which contains $0$.

## Fidelity

This formalizes Evans (2010), Section 9.2.2, Theorem 4 (Schaefer's Fixed Point Theorem), printed p. 539. Evans defines a nonlinear mapping $A : X \to X$ to be compact if $(A(u_k))$ has a convergent subsequence for every bounded sequence $(u_k)$; in a normed space this is equivalent to requiring $\overline{A(s)}$ to be compact for every bounded $s \subseteq X$ (proved in `Schaefer.lean` as `isCompact_closure_image_of_isBounded_iff_subseq`).

Vacuity check: all hypotheses are standard Mathlib predicates, avoiding the linear-only `IsCompactOperator` pitfall. Any continuous compact map with bounded homotopy set (e.g. a constant map) satisfies the hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FixedPoints.Schaefer`

**Lean:** `AnalysisBase.FixedPoints.schaefer_fixed_point`, in `AnalysisBase.FixedPoints.Schaefer`

```lean
AnalysisBase.FixedPoints.schaefer_fixed_point.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {A : X → X} (hA_cont : Continuous A)
  (hA_compact : ∀ (s : Set X), Bornology.IsBounded s → IsCompact (closure (A '' s)))
  (h_bdd : Bornology.IsBounded {u | ∃ t ∈ Set.Icc 0 1, u = t • A u}) : ∃ u, A u = u
```

**Proof record:** [[Schaefer-Fixed-Point.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
