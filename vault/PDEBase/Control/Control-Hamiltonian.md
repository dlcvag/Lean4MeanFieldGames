---
type: "definition"
title: "Hamiltonian of an optimal control problem"
summary: "The Hamiltonian H(x, p) = sup over controls v of (-b(x, v) . p - f(x, v)) of a control problem with dynamics b and running cost f."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.controlHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a set, and let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ and $f : \mathbb{R}^n \times V \to \mathbb{R}$. The **control Hamiltonian** is the function $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ given by
$$
H(x, p) = \sup_{v \in V} \bigl( -b(x, v) \cdot p - f(x, v) \bigr),
$$
the supremum of a family of real numbers indexed by $V$.

The supremum is a real number when the family is bounded above and $V$ is nonempty. Otherwise Lean's supremum of real numbers gives the value $0$, which is not the supremum. When $V$ is nonempty and $b$ and $f$ are bounded, the family is bounded above, and every theorem that uses this definition assumes this.

## Why it matters

It is the Hamiltonian of the static equation $\lambda u + H(x, Du) = 0$ solved by the discounted value function of the control problem ([[Discounted-Value-Viscosity-Solution]]). Its continuity, convexity in $p$ and the Lipschitz structure conditions are [[Control-Hamiltonian-Properties]].

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Section 2.1, the equation labelled `H optimal control`, `chapter2-HJ.tex`, lines 150–153, which is part of the statement of Theorem 2.3.
2. Differences from the book: the book takes $V$ a compact metric space and $b$, $f$ continuous and bounded, so that the supremum is a maximum and is finite. The definition takes any set $V$ and any $b$, $f$; the theorems that use it assume $V$ nonempty and $b$, $f$ bounded. The dot product is the inner product of $\mathbb{R}^n$, written $b(x,v) \cdot p$.
3. The definition was moved unchanged from `PDEBase.Control.ControlHamiltonian` to `PDEBase.Spec.Control.ControlHamiltonian` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Section 2.1.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.controlHamiltonian`, in `PDEBase.Spec.Control.ControlHamiltonian`

```lean
PDEBase.Control.controlHamiltonian.{u_1} {n : ℕ} {V : Type u_1}
  (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n))
  (f : EuclideanSpace ℝ (Fin n) → V → ℝ) (x p : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
