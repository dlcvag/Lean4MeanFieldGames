---
type: "definition"
title: "Hamiltonian of class C^k with derivatives bounded on bounded sets of momenta"
summary: "H : ℝⁿ × ℝⁿ → ℝ is C^k, and H with all its derivatives up to order k is bounded on ℝⁿ × B(0, R) for every R: the hypothesis on H of the viscous Hamilton–Jacobi results of Chapter 1 of Tran's book, with k = 3."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.Eucl", "PDEBase.Parabolic.hamF", "PDEBase.Parabolic.IsBoundedHamiltonian", "PDEBase.Parabolic.IsBoundedHamiltonian.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Write $\mathbb{R}^n$ for the Euclidean space of dimension $n$. For $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$, written $H(x, p)$ with $x$ the position and $p$ the momentum, $\hat H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $\hat H(x, p) = H(x, p)$, is the same function on the product space.

Let $k \in \mathbb{N}$. The Hamiltonian $H$ is a **bounded Hamiltonian of order $k$** if

1. $\hat H$ is $C^k$ on $\mathbb{R}^n \times \mathbb{R}^n$, and
2. for every $R \in \mathbb{R}$ there is $C$ such that $\lVert D^j \hat H(x, p) \rVert \le C$ for all $x \in \mathbb{R}^n$, all $p$ with $\lvert p \rvert \le R$ and all $j \le k$.

Here $D^j \hat H$ is the $j$-th Fréchet derivative of $\hat H$ in both variables together, with its operator norm, and $D^0 \hat H = \hat H$.

## Why it matters

It is the one place where the hypothesis on $H$ of the viscous results of Chapter 1 is stated, so that it can be weakened there later (section 14 of `docs/TRAN2021_PLAN.md`). The statements use $k = 3$: [[Viscous-HJ-Bernstein-Gradient-Bound]] (Theorem 1.25), [[Static-Vanishing-Viscosity]] (Corollary 1.28) and [[Static-Viscous-Rate]] (Theorem 1.42); with [[Bernstein-Coercivity]] it gives the classical solutions of the viscous equations.

## Behaviour

Every $H$ that is $C^k$ and does not depend on $x$ is a bounded Hamiltonian of order $k$: its derivatives are continuous on the compact balls $\lvert p \rvert \le R$ (`isBoundedHamiltonian_pdep`, for $k = 3$). So is $H(x, p) = \tfrac12 \lvert p \rvert^2 + V(x)$ with $V$ smooth and bounded with all its derivatives. The quadratic $H(x, p) = \lvert x \rvert^2$ is not, since it is unbounded in $x$ on $\mathbb{R}^n \times B(0, R)$. The definition involves no junk value: the derivatives are taken of a function assumed $C^k$, at orders $j \le k$.

## Fidelity

In Lean, $\mathbb{R}^n$ is `Eucl n`, $\hat H$ is `hamF H`, the hypothesis is `IsBoundedHamiltonian k H`, and $D^j\hat H$ is `iteratedFDeriv ℝ j (hamF H)`.

Tran (2021), the hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, lines 1287–1293) and `con:H-static` (lines 1423–1429), first and second lines: $H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)$ and $H, D_pH \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for each $R > 0$.

- **Stronger than the book.** With $k = 3$, as every statement uses it, the hypothesis is $H \in C^3$ (the book: $C^2$), and it bounds every derivative up to order $3$ on $\mathbb{R}^n \times B(0, R)$, including $D_xH$ and the second derivatives, which the book does not bound. It implies the book's condition: $\hat H$ and $D\hat H$ have bounded derivatives there, so $H$ and $D_pH$ are bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ (the ball is convex). The owner chose this on 30 November 2026, alternative 3 of section 14 of `docs/TRAN2021_PLAN.md`: the library has no Hölder (Schauder) theory, which the book's $C^2$ would need for the third derivatives of the solution, and that theory is to replace $C^3$ later.
- The ball is closed, $\lvert p \rvert \le R$, where the book's $B(0, R)$ is open; since $R$ is arbitrary the two conditions are the same.
- `Eucl` and `hamF` are notation: `Eucl n` is reducibly `EuclideanSpace ℝ (Fin n)`, and `hamF H` uncurries $H$.
- The three definitions were moved unchanged from `PDEBase.Parabolic.ViscousHJLocalForcing` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.Eucl`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.Eucl (n : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
