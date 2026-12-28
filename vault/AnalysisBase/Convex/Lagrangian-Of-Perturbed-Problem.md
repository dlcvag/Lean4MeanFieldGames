---
type: "definition"
title: "Lagrangian of a perturbed problem"
summary: "The Lagrangian of a perturbation function Φ on V × Y, defined by L(u, p*) = −sup over p of (⟨p*, p⟩ − Φ(u, p))."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangian"]
sources: ["Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $Y^*$ be the continuous dual of $Y$, and let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be a perturbation function with values in the extended reals $\overline{\mathbb{R}} = [-\infty, +\infty]$. The **Lagrangian** of $\Phi$ is the map $L : V \times Y^* \to \overline{\mathbb{R}}$ defined for $u \in V$ and $p^* \in Y^*$ by
$$
L(u, p^*) := -\sup_{p \in Y} \bigl( \langle p^*, p \rangle - \Phi(u, p) \bigr),
$$
where the supremum is taken in $\overline{\mathbb{R}}$. Equivalently, $L(u, p^*) = -\Phi_u^*(p^*)$, where $\Phi_u^*$ is the [[Fenchel-Conjugate|Fenchel conjugate]] of $\Phi_u = \Phi(u, \cdot)$.

## Why it matters

The Lagrangian connects perturbation duality with minimax duality: its saddle points are exactly the pairs of primal and dual solutions with no duality gap ([[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal]]), and its concavity in the dual variable is [[Lagrangian-Concave-And-Upper-Semicontinuous]].

## Proof idea

This is a definition.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §3, Definition 3.1, printed pp. 54–55.

The term $\langle p^*, p \rangle$ is real, so $\langle p^*, p \rangle - \Phi(u, p)$ is never an indeterminate form: it is $-\infty$ where $\Phi(u, p) = +\infty$ and $+\infty$ where $\Phi(u, p) = -\infty$. The Lean definition writes the supremum directly rather than through the conjugate, so it does not depend on the definition of the Fenchel conjugate. The definition was moved unchanged from `AnalysisBase.Convex.Lagrangian` to `AnalysisBase.Spec.Convex.Lagrangian` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.lagrangian`, in `AnalysisBase.Spec.Convex.Lagrangian`

```lean
AnalysisBase.Convex.lagrangian.{u_1, u_2} {V : Type u_1} {Y : Type u_2} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Φ : V × Y → EReal) (u : V)
  (pstar : StrongDual ℝ Y) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
