---
type: "definition"
title: "Discounted Lagrangian action and value function"
summary: "The discounted action of an admissible velocity, the integral over (0, infinity) of exp(-lambda s) L(gamma(s), -omega(s)) along the path of omega from x, and the value function u(x), the infimum of the action over admissible velocities."
tags: ["pde", "control", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.Control.DiscountedLagrangianAdmissible", "PDEBase.Control.discountedLagrangianAction", "PDEBase.Control.discountedLagrangianValue"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, let $\lambda \in \mathbb{R}$ and let $x \in \mathbb{R}^n$. For a velocity $\omega : \mathbb{R} \to \mathbb{R}^n$ write $\gamma_\omega(s) = x + \int_0^s \omega(\sigma)\, d\sigma$ for its [[Velocity-Path|path]] from $x$ at time $0$.

The velocity $\omega$ is **admissible** if

1. $\omega$ is integrable on $[0, T]$ for every $T \ge 0$, and
2. $s \mapsto e^{-\lambda s} L(\gamma_\omega(s), -\omega(s))$ is integrable on $(0, \infty)$.

The **discounted action** of $\omega$ is
$$
J(x, \omega) = \int_0^\infty e^{-\lambda s} L\bigl(\gamma_\omega(s), -\omega(s)\bigr)\, ds,
$$
and the **discounted value function** is
$$
u(x) = \inf \{ J(x, \omega) : \omega \text{ admissible} \},
$$
the real infimum of a set of real numbers, with Lean's value $0$ when that set is empty (for example $L \equiv 1$ and $\lambda = 0$, where no velocity is admissible) and when it is not bounded below. For $\lambda > 0$ and $L$ bounded below the set is nonempty and bounded below ([[Discounted-Lagrangian-Value-Bounds]]), so the infimum is genuine.

## Why it matters

This is the Lagrangian representation of the solution of the static equation $\lambda u + H(x, Du) = 0$, with $L$ the Legendre transform of $H$ ([[Lagrangian-Of-Hamiltonian]]). It is the case of the discounted control problem with control set $\mathbb{R}^n$, $b(x, v) = v$ and $f(x, v) = L(x, -v)$. It satisfies the dynamic programming principle ([[Discounted-Lagrangian-Value-DPP]]), is bounded and Lipschitz ([[Discounted-Lagrangian-Value-Lipschitz]]), and solves the equation ([[Discounted-Lagrangian-Value-Viscosity-Solution]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), Theorem 2.18, `chapter2-HJ.tex`, display `optimal control formula static L`, lines 662–665, with Remark 2.19 (lines 670–685) for the control reading $V = \mathbb{R}^n$, $b(x, v) = v$, $f(x, v) = L(x, -v)$.
2. Differences from the book:
   - The book takes the infimum over paths $\gamma$ with $\gamma(0) = x$ and $\gamma' \in L^1([0, T])$ for every $T$. The definition takes it over velocities $\omega$ integrable on every $[0, T]$ and the path they generate; these are the locally absolutely continuous paths from $x$. Read literally, with $\gamma'$ only an almost-everywhere derivative in $L^1$, the book's class would admit paths such as the Cantor function; the Lean uses the absolutely continuous reading, as in [[Cauchy-Value-Function]] (finding `TRAN-DEF-2-22-AC`, row 87 of `paper_registry/misprints/Tran2021.md`).
   - Admissibility also asks that the discounted integrand be integrable on $(0, \infty)$. Without it a path of infinite cost, which has the value $+\infty$ in the book's extended infimum, would receive Lean's value $0$ for a non-integrable integral. When $\lambda > 0$ and $L$ is bounded below, the zero velocity is admissible with finite action. If moreover the discounted integrand is measurable along every locally absolutely continuous path, as it is for continuous $L$ (the book's case, where $L$ is the Legendre transform of $H$), every path that is not admissible has action $+\infty$, since the negative part of the integrand is integrable, so excluding it doesn't change the infimum. Measurability cannot be dropped: for $A \subset (0, 1)$ not Lebesgue measurable, $L(z, v) = 1_A(z)$ (in dimension one), $\lambda = 1$, $x = 0$ and $\omega \equiv 1$, the integrand $e^{-s} 1_A(s)$ is bounded by an integrable function and yet has no integral at all, finite or infinite, so such a velocity is excluded without having infinite cost. Then the value is the infimum over the admissible velocities only.
   - The sign convention is the book's: the cost is $L(\gamma, -\gamma')$.
3. Vacuity check: for $L = 0$ every locally integrable velocity is admissible and $u = 0$. Junk values: the action is a genuine integral only on admissible velocities, and the infimum is genuine under the bounds above. For $\lambda \le 0$ the set of actions may be empty, and for $L$ unbounded below it may be unbounded below; Lean's $\inf$ is then $0$ in both cases, which is not the extended-real infimum ($+\infty$ for the empty set); no result here uses these cases.
4. Misprints: row 87 of `paper_registry/misprints/Tran2021.md` (the $L^1$ reading of the admissible paths).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Control.DiscountedLagrangianAdmissible`, in `PDEBase.Spec.Control.DiscountedLagrangianValue`

```lean
PDEBase.Control.DiscountedLagrangianAdmissible {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
  (x : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
