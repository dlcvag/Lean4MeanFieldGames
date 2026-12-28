---
type: "definition"
title: "Classical periodic solution of the regularized Cauchy problem"
summary: "w solves ε w_t + H(x, Dw) = ε⁴ Δw classically on ℝ^n × (0, 1], is periodic in x, bounded with bounded gradient, continuous up to t = 0, and w(·, 0) = g: the book's eq:C1 and eq:C2."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam"]
aliases: ["eq:C1 of Tran", "eq:C2 of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsRegularizedCauchySolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $\varepsilon \in \mathbb{R}$, and $g : \mathbb{R}^n \to \mathbb{R}$. A function $w : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ is a **classical periodic solution of the regularized Cauchy problem**
$$
\varepsilon w_t + H(x, Dw) = \varepsilon^4 \Delta w \quad \text{in } \mathbb{R}^n \times (0, 1], \qquad w(x, 0) = g(x),
$$
if

- $w$ is a [[Viscous-HJ-Bounded-Classical-Solution]] on $\mathbb{R}^n \times [0, 1]$ of $w_t + 0 \cdot w + \varepsilon^{-1} H(x, Dw) = \varepsilon^3 \Delta w$, that is, with viscosity $\varepsilon^3$, no discount and Hamiltonian $\varepsilon^{-1}H$: $C^2$ in $x$ and $C^1$ in $t$ for $0 < t \le 1$, continuous on $\mathbb{R}^n \times [0, 1]$, bounded with bounded spatial gradient, and solving that equation on $\mathbb{R}^n \times (0, 1]$;
- $x \mapsto w(x, t)$ is $\mathbb{Z}^n$-periodic for every $t \in [0, 1]$, in the sense of [[Smooth-Periodic-Function]];
- $w(x, 0) = g(x)$ for every $x$.

For $\varepsilon \neq 0$ the first condition is the displayed equation divided by $\varepsilon$, so the conditions say exactly that $w$ solves the displayed problem. For $\varepsilon = 0$ they do not: Lean's convention $0^{-1} = 0$ turns the equation into $w_t = 0$, which is not $H(x, Dw) = 0$ (for $H(x, p) = \lvert p\rvert^2/2 + 1$, $g = 0$ and $w = 0$ the conditions hold while $H(x, Dw) = 1$). The book takes $\varepsilon > 0$, and every statement that uses the predicate assumes $\varepsilon > 0$.

## Why it matters

The book replaces the first-order problem $\varepsilon w_t + H(x, Dw) = 0$, whose solution starting from a cell solution $u$ is $u$ itself when $\overline{H}(0) = 0$, by this uniformly parabolic one, which has a smooth solution. With datum $u^{\varepsilon^4}$ ([[Mollifier-Regularization]]) it is `eq:C1`, and with datum $u$ it is `eq:C2`. Its solutions exist ([[Regularized-Cauchy-Existence]]), are Lipschitz uniformly in $\varepsilon$ ([[Regularized-Cauchy-Gradient-Bound]]) and stay $C\varepsilon$-close to $u$ ([[Regularized-Cauchy-Closeness]]); the [[Backward-Adjoint-Kernel]] is the adjoint of its linearization.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the problems `eq:C1` and `eq:C2`, `chapter-weakkam.tex`, lines 1186–1201, on $\mathbb{T}^n \times (0, 1)$.
2. Differences from the book:
   - The equation is divided by $\varepsilon$, which for $\varepsilon > 0$ is the same equation (for $\varepsilon = 0$ it is not, as the Statement says), to use the library's class of bounded classical solutions with bounded gradient, in which the Cauchy problem is well posed. The equation is asked on $(0, 1]$, including $t = 1$ with a one-sided time derivative, where the book writes $(0, 1)$; the book's solution is smooth up to $t = 1$, and its estimates are on $\mathbb{T}^n \times [0, 1]$.
   - The datum $g$ is a parameter: $u^{\varepsilon^4}$ for `eq:C1`, $u$ for `eq:C2`.
   - Functions on $\mathbb{T}^n \times [0, 1]$ are functions on $\mathbb{R}^n \times \mathbb{R}$, periodic in $x$; values at times outside $[0, 1]$ are not constrained.
3. Regularity: the derivatives in the equation are the true ones, since $w$ is $C^2$ in $x$ and $C^1$ in $t$ on $(0, 1]$.
4. Satisfiable: for $H(x, p) = \lvert p\rvert^2$, $g = 0$ and $w = 0$; for the Hamiltonians of the targets, [[Regularized-Cauchy-Existence]].
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsRegularizedCauchySolution`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.IsRegularizedCauchySolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
  (g : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
