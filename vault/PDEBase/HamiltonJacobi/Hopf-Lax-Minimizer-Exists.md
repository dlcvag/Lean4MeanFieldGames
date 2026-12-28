---
type: "theorem"
title: "Attainment of the minimum in the Hopf–Lax formula"
summary: "For a convex superlinear Lagrangian and a Lipschitz initial datum, the infimum defining the Hopf–Lax formula at positive time is attained as a minimum."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_isLeast"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxValue"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \to \mathbb{R}$ be convex on $\mathbb{R}^n$ and [[Superlinear-Growth|superlinear]] in the sense that
$$
\lim_{\lvert q \rvert \to \infty} \frac{L(q)}{\lvert q \rvert} = +\infty,
$$
and let $g : \mathbb{R}^n \to \mathbb{R}$ be $K$-Lipschitz for some real constant $K \ge 0$. For every $x \in \mathbb{R}^n$ and every $t > 0$, let
$$
u(x, t) = \inf_{y \in \mathbb{R}^n} \left\{ t L\!\left(\frac{x - y}{t}\right) + g(y) \right\}
$$
be the [[Hopf-Lax-Function|Hopf–Lax function]]. Then $u(x, t)$ is the least element of the set
$$
\left\{ t L\!\left(\frac{x - y}{t}\right) + g(y) \;\middle|\; y \in \mathbb{R}^n \right\};
$$
in particular, $u(x, t) \le t L((x - y) / t) + g(y)$ for all $y \in \mathbb{R}^n$, and there exists $y_0 \in \mathbb{R}^n$ such that $u(x, t) = t L((x - y_0) / t) + g(y_0)$.

## Why it matters

Attainment of the minimum in the Hopf–Lax formula upgrades the defining infimum to a genuine minimum, producing an optimal starting point $y_0$ for the straight-line minimizing curve in [[Hopf-Lax-Value-Function]]. It also rules out degenerate infimum behavior and is used throughout the regularity and dynamic-programming theory of Hopf–Lax solutions.

## Proof idea

By convexity and superlinearity of $L$, there is a constant $M$ such that $L(q) \ge (K + 1)\lvert q \rvert - M$ for all $q \in \mathbb{R}^n$. Combining this with the $K$-Lipschitz bound on $g$ yields the coercive lower bound $t L((x - y) / t) + g(y) \ge g(x) - t M + \lvert x - y \rvert$, which forces any minimizer to lie inside a closed ball around $x$ of radius $r = \max(0, t L(0) + t M)$. Since a finite-valued convex function on $\mathbb{R}^n$ is continuous, the objective $y \mapsto t L((x - y) / t) + g(y)$ is continuous and therefore attains a minimum $y_0$ on that compact ball; by coercivity this minimum is global, so it equals the Hopf–Lax infimum.

## Fidelity

This is Evans, *Partial Differential Equations*, second edition, §3.3.2, Theorem 4, equation (21) and Step 3 of the proof, printed pp. 123–124 (PDF pp. 139–140). Evans's standing assumptions in §3.3.2 (p. 122) assume $L$ is smooth and $n \ge 1$; the Lean theorem drops smoothness of $L$ (relying only on convexity on $\mathbb{R}^n$, which implies continuity) and allows $n = 0$ as well as $n \ge 1$.

Vacuity checks: for $n \ge 1$, the hypotheses are non-vacuously satisfied (for example, $L(q) = \tfrac{1}{2}\lvert q \rvert^2$ and $g \equiv 0$). When $n = 0$, $\mathbb{R}^0$ is a single point and `Superlinear L` holds vacuously because `comap norm atTop` is `⊥`, while the conclusion still holds trivially for the singleton range. In `Superlinear`, division by $\lvert q \rvert$ at $q = 0$ does not affect the filter limit `comap norm atTop`, which eventually enforces $\lvert q \rvert > 0$. Because $t > 0$, `t⁻¹` is a genuine reciprocal and `hopfLax L g x t` agrees with `hopfLaxInf L g x t`. Stating `IsLeast` certifies both membership in the range and the global lower bound, so the conditional real infimum `iInf` in `hopfLax` cannot evaluate to the default value $0$.

The challenge `Challenges.PDEBase.HamiltonJacobi.HopfLaxValue` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxValue`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxValue`

```lean
PDEBase.HamiltonJacobi.hopfLax_isLeast {n : ℕ} {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
  (hL : ConvexOn ℝ Set.univ L) (hs : PDEBase.HamiltonJacobi.Superlinear L) (hg : LipschitzWith K g)
  (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
  IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (PDEBase.HamiltonJacobi.hopfLax L g x t)
```

**Proof record:** [[Hopf-Lax-Minimizer-Exists.proof]]

## Lean dependencies

- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
<!-- generated:end -->
