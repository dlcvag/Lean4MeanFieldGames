---
type: "definition"
title: "Position and velocity gradients of a Lagrangian"
summary: "For L(x, v) on R^d x R^d, D_x L(x, v) is the gradient of y mapsto L(y, v) at x, and D_v L(x, v) the gradient of w mapsto L(x, w) at v."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.DxL", "PDEBase.Control.DvL"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

For $L : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, on the Euclidean space $\mathbb{R}^d$ of [[Velocity-Path]], and $x, v \in \mathbb{R}^d$,
$$
D_x L(x, v) = \nabla_y L(y, v)\big|_{y = x}, \qquad D_v L(x, v) = \nabla_w L(x, w)\big|_{w = v},
$$
the gradients in $\mathbb{R}^d$ of the partial maps.

## Why it matters

They appear in the Euler–Lagrange equation $\frac{d}{dt} D_v L(\gamma, \gamma') = D_x L(\gamma, \gamma')$ and in Hamilton's system ([[Periodic-Action-Minimizer-Regularity]]), and $D_v L$ defines the momentum and, through its inverse, the Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]).

## Behaviour

These are Mathlib's `gradient`, which is the gradient where the partial map is differentiable and $0$ where it is not. Every theorem using them assumes $L$ at least $C^1$, so the junk value is never reached there.

## Fidelity

Tran (2021), Appendix D, `appendix-minimizers.tex`, lines 27–30 and 216–230, where $D_v L$ and $D_x L$ are the usual partial gradients of $L \in C^2$. Moved unchanged from `PDEBase.Control.FirstVariation` to `PDEBase.Spec.Control.Action` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: the junk value at non-differentiable points is discussed above; it is excluded by the regularity hypotheses of every theorem.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.DxL`, in `PDEBase.Spec.Control.Action`

```lean
PDEBase.Control.DxL {d : ℕ} (L : PDEBase.Control.Euc d → PDEBase.Control.Euc d → ℝ)
  (x v : PDEBase.Control.Euc d) : PDEBase.Control.Euc d
```

## Lean dependencies

- [[Velocity-Path]]
<!-- generated:end -->
