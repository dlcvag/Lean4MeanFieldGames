---
type: "definition"
title: "Periodic Tonelli Lagrangian"
summary: "L(y, v) is C^2, periodic in y with respect to Z^n, and theta I <= D^2_vv L <= theta^{-1} I for some theta > 0."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.IsPeriodicTonelli", "PDEBase.Control.IsPeriodicTonelli.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, on the Euclidean space $\mathbb{R}^n$ of [[Velocity-Path]], and $\theta \in \mathbb{R}$. Then $L$ is a **periodic Tonelli Lagrangian** with constant $\theta$ if

1. $\theta > 0$;
2. for every $v$, the function $y \mapsto L(y, v)$ is $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]);
3. $L$ is $C^2$ on $\mathbb{R}^n \times \mathbb{R}^n$;
4. for all $y, v, w$, $\theta |w|^2 \le D^2_{vv} L(y, v)(w, w) \le \theta^{-1} |w|^2$.

## Why it matters

It is the standing assumption of Appendix D, under which the action has minimizers ([[Periodic-Action-Minimizer-Initial-Cost]]) and they are $C^2$ ([[Periodic-Action-Minimizer-Regularity]]), and of the weak KAM theory of Chapter 7.

## Behaviour

The two-sided bound on the Hessian in $v$ gives the quadratic bounds $\frac{\theta}{4}|v|^2 - K \le L(y, v) \le \theta^{-1}|v|^2 + K$ and $|D_v L(y, v)| \le C(1 + |v|)$, and convexity of $L$ in $v$. The standard example is $L(y, v) = \frac12 |v|^2 - V(y)$ with $V$ periodic and $C^2$, with $\theta = 1$.

## Fidelity

Tran (2021), Appendix D, display `eq: L Tonelli`, `appendix-minimizers.tex`, lines 19–25. Moved unchanged from `PDEBase.Control.PeriodicActionCompactness` to `PDEBase.Spec.Control.PeriodicTonelli` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Difference: the book's $L$ is defined on $\mathbb{T}^n \times \mathbb{R}^n$; here it is a function on $\mathbb{R}^n \times \mathbb{R}^n$ that is $\mathbb{Z}^n$-periodic in the position, the same object. $D^2_{vv} L(y, v)(w, w)$ is the second Fréchet derivative of $v \mapsto L(y, v)$ applied to $(w, w)$; since $L$ is $C^2$, no junk value arises. The bound $D^2_{vv} L \le \theta^{-1} I$ is in the sense of quadratic forms, as in the book.

Vacuity check: satisfiable (the example above) and not always true ($L = |v|^4$ fails the upper bound).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.IsPeriodicTonelli`, in `PDEBase.Spec.Control.PeriodicTonelli`

```lean
PDEBase.Control.IsPeriodicTonelli {n : ℕ} (L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ)
  (θ : ℝ) : Prop
```

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Velocity-Path]]
<!-- generated:end -->
