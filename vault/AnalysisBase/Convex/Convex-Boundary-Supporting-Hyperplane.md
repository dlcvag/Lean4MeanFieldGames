---
type: "theorem"
title: "Supporting hyperplane at a boundary point of a convex set"
summary: "Every boundary point of a convex set with nonempty interior in a real normed space admits a closed supporting hyperplane."
tags: ["analysis", "convex-analysis", "hahn-banach"]
aliases: []
lean: ["AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier"]
challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $A \subseteq E$ be a convex subset with nonempty interior, and let $u \in \partial A$ be a boundary point of $A$.
Then there exists a nonzero continuous linear functional $p \in E^*$ such that
$$
p(y) \le p(u) \qquad \text{for all } y \in A
$$
and $\sup_{y \in A} p(y) = p(u)$.

## Why it matters

Supporting hyperplanes at boundary points of convex sets with nonempty interior are the geometric backbone of convex duality, subdifferential existence at interior points, and normal-cone constructions.

## Proof idea

Since $u \in \partial A = \overline{A} \setminus \operatorname{int} A$, geometric Hahn–Banach separation gives a nonzero $p \in E^*$ with $p(y) \le p(u)$ for all $y \in A$, hence $\sup_{y \in A} p(y) \le p(u)$. Continuity of $p$ and $u \in \overline{A}$ imply $p(u) \in \overline{p(A)} \subseteq (-\infty, \sup_{y \in A} p(y)]$, yielding equality.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §1.2, Corollary I.1.3, printed p. 5.

Because a boundary point $u \in \partial A$ of a non-closed convex set need not belong to $A$ itself (e.g., $A = (0, 1)$ and $u = 0$), Lean expresses the supporting-hyperplane condition via `∀ y ∈ A, p y ≤ p u` together with `sSup (p '' A) = p u`; when $u \in A$ (in particular when $A$ is closed), $u$ attains the maximum of $p$ on $A$.

Vacuity check: `hint : (interior A).Nonempty` ensures `A` and `p '' A` are nonempty, and `∀ y ∈ A, p y ≤ p u` ensures `p '' A` is bounded above, so `sSup (p '' A)` is a genuine supremum in $\mathbb{R}$ and never falls back to the empty/unbounded default $0$. No project-specific definition enters the statement.

**Scope: the normed case of the source.** Ekeland and Témam state Corollary I.1.3 for a real topological vector space $V$ (printed pp. 4 to 5). This note proves only the case in which $E$ is a real normed space and $p$ is a norm-continuous linear functional. It does not cover the topological vector spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.EkelandTemamComplements`

**Lean:** `AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier`, in `AnalysisBase.Convex.EkelandTemamComplements`

```lean
AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Convex ℝ A)
  (hint : (interior A).Nonempty) {u : E} (hu : u ∈ frontier A) :
  ∃ p, p ≠ 0 ∧ (∀ y ∈ A, p y ≤ p u) ∧ sSup (⇑p '' A) = p u
```

**Proof record:** [[Convex-Boundary-Supporting-Hyperplane.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
