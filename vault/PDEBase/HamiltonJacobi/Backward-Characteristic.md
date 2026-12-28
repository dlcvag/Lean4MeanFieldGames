---
type: "definition"
title: "Backward characteristic of a solution of the cell problem"
summary: "A C^1 curve xi on (-infinity, 0] with xi(0) = x along which p . xi + v(xi) increases exactly by the action of L(xi, xi) + c."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsBackwardCharacteristic"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, with [[Lagrangian-Of-Hamiltonian|Lagrangian]] $L$, let $p, x \in \mathbb{R}^n$, $c \in \mathbb{R}$ and $v : \mathbb{R}^n \to \mathbb{R}$. A curve $\xi : \mathbb{R} \to \mathbb{R}^n$ is a **backward characteristic** of $v$ from $x$ (at $p$ and level $c$) if

1. $\xi$ is $C^1$ on $(-\infty, 0]$ and $\xi(0) = x$;
2. for every $t < 0$, the supremum $L(\xi(t), \xi'(t)) = \sup_{q} \big(q \cdot \xi'(t) - H(\xi(t), q)\big)$ is finite;
3. for all $t_2 < t_1 \le 0$, the function $t \mapsto L(\xi(t), \xi'(t))$ is integrable on $[t_2, t_1]$ and
$$p \cdot \xi(t_1) + v(\xi(t_1)) - p \cdot \xi(t_2) - v(\xi(t_2)) = \int_{t_2}^{t_1} \big(L(\xi(t), \xi'(t)) + c\big)\, dt.$$

## Why it matters

When $v$ solves the cell problem at $p$ and $c = \overline{H}(p)$, these are the calibrated curves along which $v$ is attained by the action; the action inequality ([[Action-Inequality-Lipschitz-Curves]]) holds along every Lipschitz curve, with equality along backward characteristics. Their average velocity $\xi(t)/t$ approaches $D\overline{H}(p)$ ([[Backward-Characteristic-Rate]]), which controls the rate of convergence in homogenization ([[Optimal-Rate-From-Characteristics]]).

## Behaviour

For a [[Tonelli-Hamiltonian]] that is periodic, every continuous periodic solution of the cell problem has a backward characteristic from every point (Theorem 6.11 of the book), with $\lvert \xi' \rvert$ bounded. For $H(y, p) = \frac12 \lvert p \rvert^2$, $v = 0$ and $c = \frac12 \lvert p \rvert^2$, the line $\xi(t) = x + tp$ is one.

## Fidelity

Tran (2021), Theorem 6.11 (`thm: backward characteristics E-p`), `chapter-convextorus.tex`, lines 645–658, where the curve and display `char` are defined inside the theorem, with $c = \overline{H}(p)$ and $v$ a solution of the cell problem. The definition leaves $c$ and $v$ free; the theorems that use it take $c = \overline{H}(p)$ and $v$ a cell solution. Differences: the book's curve is defined on $(-\infty, 0]$; here it is a function on $\mathbb{R}$ of which only the values on $(-\infty, 0]$ matter. $\xi'$ is Mathlib's derivative, which equals the true derivative at every $t < 0$; at $t = 0$ it may differ, which does not change the integrals. The finiteness in item 2 and the integrability in item 3 are not written in the book, where $H$ satisfies `eq: H Tonelli`, so that $L$ is finite and continuous and both are automatic for a $C^1$ curve. Here $H$ is arbitrary, and the formal $L$ (`lagrangianOfHamiltonian`) is real-valued, with an infinite supremum sent to $0$: without item 2, for $H = 0$, $p = c = 0$, $v = 0$ the curve $\xi(t) = t$ would count, with zero action, although its true action is infinite. Item 2 makes the formal action the true one, and item 3 keeps the integral from being Mathlib's junk value $0$. Every theorem that uses the notion assumes `eq: H Tonelli`, where items 2 and 3 hold for every $C^1$ curve.

Vacuity check: the predicate is satisfiable (the example above) and not always true (for that example, the constant curve fails when $p \ne 0$).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsBackwardCharacteristic`, in `PDEBase.Spec.HamiltonJacobi.Characteristics`

```lean
PDEBase.HamiltonJacobi.IsBackwardCharacteristic {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
  (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
  (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
