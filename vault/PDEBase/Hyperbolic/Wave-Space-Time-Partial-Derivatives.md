---
type: "definition"
title: "Partial derivatives within a space-time domain"
summary: "For u on ℝ × ℝ and a set s, the spatial and temporal partial derivatives of u within s, as values of the Fréchet derivative within s on (1, 0) and (0, 1)."
tags: ["pde", "hyperbolic", "wave-equation", "calculus"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDx", "PDEBase.Hyperbolic.waveDt"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be a function of the space-time point $p = (x, t)$, and let $s \subseteq \mathbb{R} \times \mathbb{R}$. Write $Du_s(p)$ for the Fréchet derivative of $u$ within $s$ at $p$, a linear map $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$. The **spatial partial derivative** and the **temporal partial derivative** of $u$ within $s$ at $p$ are
$$
u_x(p) := Du_s(p)(1, 0), \qquad u_t(p) := Du_s(p)(0, 1).
$$
Where $u$ is not differentiable within $s$ at $p$, the derivative within $s$ is taken to be $0$, and so are $u_x(p)$ and $u_t(p)$.

These are the classical partial derivatives when the derivative of $u$ within $s$ at $p$ is unique, as at every point of a convex set with nonempty interior, such as a closed rectangle or half-plane. On a thin set it need not be: on the line $s=\{(x,0)\}$ the function $u(x,t)=x$ has every linear map $(h,k)\mapsto h+ck$ as a derivative within $s$, and the definition then uses one chosen by Lean, so $u_t(p)$ is not determined by $u$. The wave statements in the library use it only on closed rectangles $[a,b]\times[0,T]$ with $a < b$ and $T > 0$, and on the half-plane $\mathbb{R}\times[0,\infty)$.

## Why it matters

These partial derivatives state energy conservation and finite speed of propagation for the one-dimensional wave equation up to the boundary of a closed space-time domain ([[Wave-Uniqueness-Interval]], [[Wave-Finite-Propagation-One-Dimensional]]). On the initial line $t = 0$ of the domain $\{t \ge 0\}$, $u_t$ is the one-sided derivative from nonnegative times.

## Proof idea

This is a definition.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed. (2010), §2.4.3, printed pp. 82–84, uses $u_t$ and $u_x$ for classical partial derivatives of a $C^2$ solution. Here they are taken within the domain, so that regularity up to its boundary is explicit; the theorems that use them assume $u$ is $C^2$ on a domain where derivatives within it are unique, so the value $0$ off the regularity regime is never used. The definitions were moved unchanged from `PDEBase.Hyperbolic.WaveEnergy` to `PDEBase.Spec.Hyperbolic.Wave` on 23 November 2026.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Hyperbolic.waveDx`, in `PDEBase.Spec.Hyperbolic.Wave`

```lean
PDEBase.Hyperbolic.waveDx (u : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
