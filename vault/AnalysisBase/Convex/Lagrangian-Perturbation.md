---
type: "definition"
title: "Perturbation function associated with a Lagrangian"
summary: "Given a real-valued Lagrangian on A × B, defines the extended-real perturbation function by taking the supremum over B of the shifted Lagrangian on A and plus infinity outside A."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangianPerturbation"]
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a type, let $Y$ be a real normed space with continuous dual $Y^*$, let $A \subseteq V$ and $B \subseteq Y^*$ be subsets, and let $L : V \to Y^* \to \mathbb{R}$.
The perturbation function associated with $(A, B, L)$ is the map $\Phi : V \to Y \to \overline{\mathbb{R}}$ defined for $u \in V$ and $p \in Y$ by
$$
\Phi(u, p) := \begin{cases} \sup_{p^* \in B} \bigl(p^*(p) + L(u, p^*)\bigr) & \text{if } u \in A, \\ +\infty & \text{if } u \notin A, \end{cases}
$$
where the supremum is taken in $\overline{\mathbb{R}}$.

## Why it matters

This construction reverses the passage from a perturbation function to its Lagrangian, showing how minimax duality for a Lagrangian on $A \times B$ fits into Ekeland–Témam's general perturbation duality framework ([[Lagrangian-Perturbation-Duality-Equivalence]]).

## Proof idea

This is a definition; its convexity, lower semicontinuity, duality equivalence, and continuity at zero are proved in the same module.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.1, eqs. (4.1)–(4.2), printed p. 182.

Following Chapter VI (p. 166), $L$ is real-valued on $A \times B$ (represented as a total function `V → StrongDual ℝ Y → ℝ` whose values outside $A \times B$ are ignored), avoiding indeterminate $\overline{\mathbb{R}}$ arithmetic inside $p^*(p) + L(u, p^*)$. Equation (4.2) omits the subscript $p^* \in B$ under $\sup$ by typo, which Lean includes explicitly. When $B = \emptyset$ and $u \in A$, the empty supremum in `EReal` is `⊥`, handled faithfully in the companion lemmas via real epigraphs.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.lagrangianPerturbation`, in `AnalysisBase.Spec.Convex.Lagrangian`

```lean
AnalysisBase.Convex.lagrangianPerturbation.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Set V) (B : Set (StrongDual ℝ Y))
  (L : V → StrongDual ℝ Y → ℝ) (u : V) (p : Y) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
