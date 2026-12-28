---
type: "theorem"
title: "Schaefer's fixed-point theorem on a closed convex set"
summary: "A continuous compact nonlinear self-map of a closed convex subset containing zero in a real Banach space has a fixed point whenever the homotopy set is bounded."
tags: ["analysis", "fixed-points"]
aliases: []
lean: ["AnalysisBase.FixedPoints.schaefer_fixed_point_convex"]
challenge: "Challenges.AnalysisBase.FixedPoints.Schaefer"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real Banach space, and let $K \subseteq X$ be a closed convex subset with $0 \in K$. Let $A : X \to X$ be continuous on $K$ and satisfy $A(K) \subseteq K$. Suppose that for every bounded subset $s \subseteq K$, the closure $\overline{A(s)}$ is compact in $X$, and that the set
$$
\{u \in K \mid \exists t \in [0, 1],\; u = t A(u)\}
$$
is bounded in $X$. Then there exists $u \in K$ such that $A(u) = u$.

## Why it matters

This convex-set form of Schaefer's fixed-point theorem preserves cone or positivity constraints (such as $u \ge 0$ in a Banach space) during the Leray–Schauder homotopy, avoiding the need to extend $A$ outside $K$.

## Proof idea

Choose $M > 0$ strictly larger than every norm in the homotopy set, and define the radial truncation $\tilde{A}(u) = A(u)$ if $\|A(u)\| \le M$ and $\tilde{A}(u) = (M / \|A(u)\|) A(u)$ if $\|A(u)\| > M$. Since $0 \in K$ and $K$ is convex, $\tilde{A}$ maps $K$ into $K \cap \overline{B}(0, M)$. The closed convex hull $\tilde{K}$ of $\tilde{A}(K \cap \overline{B}(0, M))$ is compact (by Mazur's theorem in the Banach space $X$), nonempty, convex, and contained in $K$ (since $K$ is closed and convex). Applying [[Schauder-Fixed-Point]] to $\tilde{A}$ on $\tilde{K}$ yields $u \in \tilde{K}$ with $\tilde{A}(u) = u$. If $\|A(u)\| > M$, then $u = (M / \|A(u)\|) A(u)$ lies in the homotopy set with $\|u\| = M$, contradicting the choice of $M$; hence $\|A(u)\| \le M$ and $A(u) = u$.

## Fidelity

This formalizes the convex-set Schaefer theorem in Evans (2010), Section 9.2.2, printed p. 540 ("A fixed point theorem for convex sets"). Evans omits closedness of $K$ in the informal statement, which is needed when compactness means precompactness in the ambient Banach space $X$ (counterexample without closedness: $X = \mathbb{R}$, $K = [0, 1)$, $A(u) = \frac{1}{2}(u + 1)$). The Lean statement makes `IsClosed K` explicit.

Vacuity check: all hypotheses are standard Mathlib predicates and are satisfied by any continuous compact self-map of a closed convex set containing $0$ with bounded homotopy set.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FixedPoints.Schaefer`

**Lean:** `AnalysisBase.FixedPoints.schaefer_fixed_point_convex`, in `AnalysisBase.FixedPoints.Schaefer`

```lean
AnalysisBase.FixedPoints.schaefer_fixed_point_convex.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {K : Set X} (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
  (hK_zero : 0 ∈ K) {A : X → X} (hA_cont : ContinuousOn A K) (hA_maps : Set.MapsTo A K K)
  (hA_compact : ∀ s ⊆ K, Bornology.IsBounded s → IsCompact (closure (A '' s)))
  (h_bdd : Bornology.IsBounded {u | u ∈ K ∧ ∃ t ∈ Set.Icc 0 1, u = t • A u}) : ∃ u ∈ K, A u = u
```

**Proof record:** [[Schaefer-Fixed-Point-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
