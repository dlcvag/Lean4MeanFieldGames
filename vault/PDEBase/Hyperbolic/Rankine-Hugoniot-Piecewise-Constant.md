---
type: "theorem"
title: "Rankine–Hugoniot condition for piecewise-constant waves"
summary: "A piecewise-constant wave jumping from u_l to u_r across x = x₀ + σ t is an integral solution of u_t + F(u)_x = 0 if and only if F(u_l) - F(u_r) = σ(u_l - u_r)."
tags: ["pde", "hyperbolic", "conservation-laws", "rankine-hugoniot"]
aliases: []
lean: ["PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff"]
challenge: "Challenges.PDEBase.Hyperbolic.RankineHugoniot"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $F, g : \mathbb{R} \to \mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and let $u_l, u_r, x_0, \sigma \in \mathbb{R}$. Suppose that $g(x) = u_l$ for all $x < x_0$, $g(x) = u_r$ for all $x > x_0$, and for all $t > 0$,
$$
u(x, t) = u_l \quad \text{whenever } x < x_0 + \sigma t, \qquad u(x, t) = u_r \quad \text{whenever } x > x_0 + \sigma t.
$$
Then $u$ is an [[Scalar-Conservation-Law-Integral-Solution|integral solution]] of $u_t + F(u)_x = 0$ with initial datum $g$ if and only if the Rankine–Hugoniot jump condition
$$
F(u_l) - F(u_r) = \sigma (u_l - u_r)
$$
holds.

## Why it matters

This characterizes exactly when a traveling jump discontinuity solves a scalar conservation law in the weak integral sense, determining the shock speed $\sigma = (F(u_l) - F(u_r)) / (u_l - u_r)$ when $u_l \ne u_r$. It is used directly to prove [[Riemann-Problem-Shock-Solution]].

## Proof idea

Because the shock line $\{(x, t) : x = x_0 + \sigma t\}$ in $\mathbb{R} \times (0, \infty)$ and the point $\{x_0\}$ in $\mathbb{R}$ have Lebesgue measure zero, replace $u$ and $g$ by their indicator-function representatives. For any compactly supported $C^1$ test function $v$ on $\mathbb{R} \times [0, \infty)$, change variables to $y = x - (x_0 + \sigma t)$ and apply Fubini's theorem and the fundamental theorem of calculus on each half-plane $y < 0$ and $y > 0$ to compute
$$
\int_{\mathbb{R} \times (0, \infty)} \bigl(u v_t + F(u) v_x\bigr)\,d(x, t) + \int_{\mathbb{R}} g(x) v(x, 0)\,dx
= \bigl(F(u_l) - F(u_r) - \sigma(u_l - u_r)\bigr) \int_0^\infty v(x_0 + \sigma t, t)\,dt.
$$
Sufficiency is immediate; for necessity, construct a nonnegative $C^1$ compactly supported test function $v$ with $\int_0^\infty v(x_0 + \sigma t, t)\,dt > 0$.

## Fidelity

This formalizes Evans (2010), §3.4.1, equations (10)–(12) and Example 1, printed pp. 138–140, specialized to piecewise-constant states separated by a straight shock line $x = x_0 + \sigma t$. Evans derives the Rankine–Hugoniot condition for general piecewise-$C^1$ solutions separated by a smooth curve $x = s(t)$; Lean proves the exact biconditional for constant states $u_l, u_r$ and a linear shock $x = x_0 + \sigma t$, requiring no smoothness or convexity on $F$ and leaving the measure-zero values on $x = x_0 + \sigma t$ and at $x = x_0$ completely unconstrained.

Vacuity check: the hypotheses are satisfiable (e.g., $F(z) = z^2 / 2$, $u_l = 1$, $u_r = 0$, $x_0 = 0$, $\sigma = 1/2$, with $g$ and $u$ piecewise constant). No derivatives, divisions, or unguarded integrals appear in the theorem signature outside [[Scalar-Conservation-Law-Integral-Solution]], which itself checks integrability explicitly.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.RankineHugoniot`

**Lean:** `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff`, in `PDEBase.Hyperbolic.RankineHugoniot`

```lean
PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff {F g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
  {u_l u_r x₀ σ : ℝ} (hg_l : ∀ x < x₀, g x = u_l) (hg_r : ∀ (x : ℝ), x₀ < x → g x = u_r)
  (hu_l : ∀ (x t : ℝ), 0 < t → x < x₀ + σ * t → u x t = u_l)
  (hu_r : ∀ (x t : ℝ), 0 < t → x₀ + σ * t < x → u x t = u_r) :
  PDEBase.Hyperbolic.IsIntegralSolution F g u ↔ F u_l - F u_r = σ * (u_l - u_r)
```

**Proof record:** [[Rankine-Hugoniot-Piecewise-Constant.proof]]

## Lean dependencies

- [[Scalar-Conservation-Law-Integral-Solution]]
<!-- generated:end -->
