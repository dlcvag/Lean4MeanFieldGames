---
type: "definition"
title: "The order-$k$ Taylor polynomial of a function on a normed space"
summary: "For a function u between real normed spaces, the order-k Taylor polynomial at x₀ is the sum over j ≤ k of (1/j!) times the j-th Fréchet derivative of u at x₀ applied j times to x - x₀."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: ["Taylor polynomial"]
lean: ["AnalysisBase.Holder.taylorPoly"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ and $F$ be real normed spaces, $u : E \to F$ a function, $x_0 \in E$ and $k \in \mathbb{N}$. The Taylor polynomial of order $k$ of $u$ at $x_0$ is the function $T_k u(x_0; \cdot) : E \to F$ given by
$$T_k u(x_0; x) = \sum_{j=0}^{k} \frac{1}{j!}\, D^j u(x_0)[x - x_0, \dots, x - x_0],$$
where $D^j u(x_0)$ is the $j$-th Fréchet derivative of $u$ at $x_0$, a continuous $j$-linear map from $E^j$ to $F$, evaluated with all $j$ arguments equal to $x - x_0$, and $D^0 u(x_0) = u(x_0)$. No smoothness of $u$ is assumed: $D^j u(x_0)$ is the derivative at $x_0$ of $x \mapsto D^{j-1}u(x)$, and is taken to be $0$ if that map isn't differentiable at $x_0$.

## Why it matters

It's the object whose remainder is estimated in [[Taylor-Poly-Remainder-Bound]] and [[Taylor-Poly-Remainder-Holder]], and whose change of variables is in [[Taylor-Poly-Comp-Affine]]. Mathlib has the one-variable Taylor polynomial but none for functions on a normed space.

## Proof idea

A definition: there is nothing to prove. Its basic properties are in [[Taylor-Poly-Iterated-FDeriv]].

## Fidelity

This is the usual Taylor polynomial. The Lean definition uses the diagonal values $D^j u(x_0)[h]^j$ and not the full multilinear maps, which is the same polynomial because only the diagonal is evaluated. The convention that a missing derivative is $0$ is Mathlib's. Where $u$ isn't $k$ times differentiable at $x_0$, some coefficients may be this junk value, and the polynomial then carries no Taylor information. The results that use it assume the smoothness they need. The note has no printed source for the definition in this form, so it is tagged as a project lemma.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Holder.taylorPoly`, in `AnalysisBase.Spec.Holder.Taylor`

```lean
AnalysisBase.Holder.taylorPoly.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (u : E → F) (x₀ x : E) : F
```

## Lean dependencies

None with notes.
<!-- generated:end -->
