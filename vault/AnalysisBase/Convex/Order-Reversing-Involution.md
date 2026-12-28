---
type: "definition"
title: "Order-reversing involution of Cvx"
summary: "A map that sends Cvx(R^n) to itself, is its own inverse on it, and reverses the pointwise order."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.IsOrderReversingInvolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $n \in \mathbb{N}$ and let $T$ map functions $\mathbb{R}^n \to [-\infty, +\infty]$ to functions $\mathbb{R}^n \to [-\infty, +\infty]$. Then $T$ is an **order-reversing involution** of $\mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]) if for all $\phi, \psi \in \mathrm{Cvx}(\mathbb{R}^n)$:

1. $T\phi \in \mathrm{Cvx}(\mathbb{R}^n)$;
2. $T(T\phi) = \phi$;
3. if $\phi \le \psi$ pointwise, then $T\psi \le T\phi$ pointwise.

## Why it matters

These are the two properties of the Legendre transform that Theorem C.1 shows characterize it ([[Legendre-Transform-Characterization]]).

## Behaviour

Only the values of $T$ on $\mathrm{Cvx}(\mathbb{R}^n)$ matter. The Legendre transform $\phi \mapsto \phi^*$ is one, by the Fenchel–Moreau theorem, and so is $\phi \mapsto \phi^*(Bx + v_0) + v_0 \cdot x + c_0$ for an invertible symmetric $B$. The identity map is an involution that preserves the order, so it is not one unless the class has one element, which never happens.

## Fidelity

Tran (2021), Theorem C.1, `appendix-L-characterization.tex`, lines 38–42, where $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ is assumed to satisfy $T(T\phi) = \phi$ and $\phi \ge \psi \Rightarrow T\phi \le T\psi$. Moved unchanged into `AnalysisBase.Spec.Convex.LegendreCharacterization` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Differences: the book's $T$ is a map of $\mathrm{Cvx}(\mathbb{R}^n)$ to itself; the Lean $T$ is defined on all functions, and condition 1 says it maps the class into itself. The class is the corrected one of [[Legendre-Characterization-Class]].

Vacuity check: satisfiable (the Legendre transform) and not always true (the identity). No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.IsOrderReversingInvolution`, in `AnalysisBase.Spec.Convex.LegendreCharacterization`

```lean
AnalysisBase.Convex.IsOrderReversingInvolution {n : ℕ}
  (T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
