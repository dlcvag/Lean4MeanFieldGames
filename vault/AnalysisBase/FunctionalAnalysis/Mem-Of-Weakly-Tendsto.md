---
type: "theorem"
title: "Weak sequential closedness of norm-closed convex sets"
summary: "In a real normed space, the weak limit of any sequence in a norm-closed convex set belongs to that set."
tags: ["analysis", "functional-analysis", "project-lemma"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space with continuous dual $E'$, let $K \subseteq E$ be convex and closed in the norm topology, let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $E$ with $u_n \in K$ for all $n \in \mathbb{N}$, and let $x \in E$ satisfy $f(u_n) \to f(x)$ as $n \to \infty$ for every $f \in E'$. Then $x \in K$.

## Why it matters

Constraint sets in variational inequalities and PDE formulations—such as closed balls, affine subspaces, and nonnegative cones—are convex and norm-closed, so weak limits of approximate solutions stay inside the constraint set without needing strong convergence.

## Proof idea

Apply [[Mazur-Tail]] to obtain a sequence $y_n \in \operatorname{conv}\{u_k : k \ge n\}$ converging to $x$ in norm. Because every $u_k$ lies in $K$ and $K$ is convex, each $y_n$ belongs to $K$, and norm-closedness of $K$ yields $x \in K$.

## Fidelity

This result is standard (corresponding to the sequential consequence of Mazur's theorem) and new to this project with no single source. Completeness of $E$ is not assumed, since [[Mazur-Tail]] relies only on Hahn–Banach in normed spaces; weak convergence is expressed via testing against `StrongDual ℝ E`.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct`

**Lean:** `AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakProduct`

```lean
AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (hK_closed : IsClosed K) {u : ℕ → E}
  (hu : ∀ (n : ℕ), u n ∈ K) {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) :
  x ∈ K
```

**Proof record:** [[Mem-Of-Weakly-Tendsto.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
