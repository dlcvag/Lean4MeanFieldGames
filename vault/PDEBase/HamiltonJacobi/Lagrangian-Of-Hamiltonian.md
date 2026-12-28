---
type: "definition"
title: "Legendre transform of a Hamiltonian in the momentum variable"
summary: "The Lagrangian L(x, v) = sup over p of (p . v - H(x, p)), the Legendre transform of H(x, .) for each x, as a real number, with Lean's value 0 where the supremum is infinite."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lagrangianOfHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. Its **Legendre transform** is $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$,
$$
L(x, v) = \sup_{p \in \mathbb{R}^n} \bigl( p \cdot v - H(x, p) \bigr),
$$
computed as the [[Fenchel-Conjugate]] of $p \mapsto H(x, p)$ at the linear functional $p \mapsto v \cdot p$, an extended real number, and then converted to a real number. Where the supremum is $+\infty$ the conversion gives $0$, which is Lean's convention and not the value of the supremum; the supremum is never $-\infty$.

When $p \mapsto H(x, p)$ is convex and [[Superlinear-Growth|superlinear]], the supremum is finite and attained, and $L(x, v)$ is its value ([[Legendre-Transform-Duality]]).

## Why it matters

$L$ is the Lagrangian of the optimal-control formula for $u_t + H(x, Du) = 0$ ([[Cauchy-Value-Function]], [[Cauchy-Value-Viscosity-Solution]]), and of the Hopf–Lax formula when $H$ does not depend on $x$ ([[Hopf-Lax-Quadratic-Hamiltonian]]). Its properties under the book's assumptions on $H$ are [[Legendre-Transform-Duality]] and [[Lagrangian-Inherited-Properties]].

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Definition 2.13, `chapter2-HJ.tex`, lines 488–493.
2. Differences from the book: the book defines $L$ as a supremum and notes in Remark 2.14 that its finiteness must be checked, which Theorem 2.16 does under the standing assumption `Legendre transform H` (lines 466–472). The Lean value is a real number for every $H$, equal to the supremum when the supremum is finite and to $0$ when it is $+\infty$. Every theorem that uses it assumes $H(x, \cdot)$ convex and superlinear, or the book's uniform version of this, under which the supremum is finite. The book's notation $H^*$ is the same object.
3. The definition was moved unchanged from `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian` to `PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian` on 10 December 2026 (`docs/SPEC_CHANGES.md`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Definition 2.13.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian`

```lean
PDEBase.HamiltonJacobi.lagrangianOfHamiltonian {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
