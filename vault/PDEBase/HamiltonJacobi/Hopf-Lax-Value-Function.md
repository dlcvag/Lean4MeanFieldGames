---
type: "theorem"
title: "The Hopf–Lax formula is the variational value function"
summary: "For a convex superlinear Lagrangian and a Lipschitz initial datum, the Hopf–Lax formula equals the attained minimum of the augmented action over continuously differentiable curves ending at x."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_value_function"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxValue"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \to \mathbb{R}$ be convex on $\mathbb{R}^n$ and [[Superlinear-Growth|superlinear]] in the sense that
$$
\lim_{\lvert q \rvert \to \infty} \frac{L(q)}{\lvert q \rvert} = +\infty,
$$
and let $g : \mathbb{R}^n \to \mathbb{R}$ be $K$-Lipschitz for some real constant $K \ge 0$. Fix $x \in \mathbb{R}^n$ and $t > 0$, and let
$$
u(x, t) = \inf_{y \in \mathbb{R}^n} \left\{ t L\!\left(\frac{x - y}{t}\right) + g(y) \right\}
$$
be the [[Hopf-Lax-Function|Hopf–Lax function]]. Let $\mathcal{A}(x, t)$ denote the set of augmented action values
$$
\mathcal{A}(x, t) = \left\{ \int_0^t L(\dot{w}(s))\,ds + g(w(0)) \;\middle|\; w \in C^1([0, t]; \mathbb{R}^n),\ w(t) = x \right\},
$$
where $\dot{w}(s)$ denotes the derivative of $w$ within $[0, t]$ at $s$. Then all three of the following hold:
- For every curve $w \in C^1([0, t]; \mathbb{R}^n)$, the running cost $s \mapsto L(\dot{w}(s))$ is interval-integrable on $[0, t]$ with respect to Lebesgue measure.
- $u(x, t)$ is the least element of $\mathcal{A}(x, t)$.
- $\inf \mathcal{A}(x, t) = u(x, t)$.

## Why it matters

This theorem connects the explicit Hopf–Lax formula to the calculus-of-variations value function for first-order Hamilton–Jacobi equations. Together with the semigroup property and Lipschitz regularity of the Hopf–Lax function, it underpins the optimal-control interpretation of viscosity solutions and the representation of minimizers as straight lines.

## Proof idea

First, convexity of $L$ on $\mathbb{R}^n$ gives continuity of $L$, so $s \mapsto L(\dot{w}(s))$ is continuous on $[0, t]$ and hence interval-integrable for every $w \in C^1([0, t]; \mathbb{R}^n)$. For the lower bound, Jensen's inequality applied to the average of $\dot{w}$ over $(0, t)$ and the fundamental theorem of calculus give
$$
t L\!\left(\frac{w(t) - w(0)}{t}\right) \le \int_0^t L(\dot{w}(s))\,ds,
$$
so adding $g(w(0))$ and using $w(t) = x$ shows that every element of $\mathcal{A}(x, t)$ is at least $u(x, t)$. For attainment, [[Hopf-Lax-Minimizer-Exists]] provides a minimizer $y_0 \in \mathbb{R}^n$ of $y \mapsto t L((x - y) / t) + g(y)$; the straight-line curve $w_0(s) = y_0 + (s / t)(x - y_0)$ is $C^1$ on $[0, t]$ with $w_0(t) = x$, $w_0(0) = y_0$, and constant velocity $(x - y_0) / t$, so its augmented action equals $u(x, t)$. The `IsLeast` conclusion immediately yields the infimum identity.

## Fidelity

This is Evans, *Partial Differential Equations*, second edition, §3.3.2, Theorem 4 (*Hopf–Lax formula*), equations (17) and (21), printed pp. 123–124 (PDF pp. 139–140). As in [[Hopf-Lax-Minimizer-Exists]], Evans's standing assumptions in §3.3.2 (p. 122) assume $L$ is smooth and $n \ge 1$, whereas Lean assumes only convexity and superlinearity of $L$ on $\mathbb{R}^n$ and allows $n = 0$ as well as $n \ge 1$. Curves in $C^1([0, t]; \mathbb{R}^n)$ are formalized as `ContDiffOn ℝ 1 w (Set.Icc 0 t)` with within-derivative `derivWithin w (Set.Icc 0 t) s`. Compared with Evans's equations (17) and (21), the Lean theorem explicitly states interval integrability for every $C^1$ curve and asserts attainment (`IsLeast`) alongside the `sInf` equality.

Vacuity checks: for $n \ge 1$, the hypotheses are satisfied by $L(q) = \tfrac{1}{2}\lvert q \rvert^2$ and $g \equiv 0$; for $n = 0$, `Superlinear L` is vacuously true (`comap norm atTop = ⊥`) and the result holds trivially for constant curves on $\mathbb{R}^0$. Because $t > 0$, `[0, t]` has unique derivatives (`uniqueDiffOn_Icc ht`), so `derivWithin w (Set.Icc 0 t) s` is the genuine derivative on $[0, t]$ (matching `deriv w s` on $(0, t)$ and one-sided derivatives at the endpoints) rather than a default $0$, and it depends only on $w|_{[0, t]}$. The first conjunct guarantees `IntervalIntegrable` for every admissible curve, so the interval integral cannot evaluate to the non-integrable junk value $0$. The `IsLeast` conjunct guarantees that the set of augmented actions is nonempty and bounded below, so the conditional real infimum `sInf` cannot take the junk value $0$.

The challenge `Challenges.PDEBase.HamiltonJacobi.HopfLaxValue` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxValue`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_value_function`, in `PDEBase.HamiltonJacobi.HopfLaxValue`

```lean
PDEBase.HamiltonJacobi.hopfLax_value_function {n : ℕ} {L g : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : NNReal} (hL : ConvexOn ℝ Set.univ L) (hs : PDEBase.HamiltonJacobi.Superlinear L)
  (hg : LipschitzWith K g) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
  (∀ (w : ℝ → EuclideanSpace ℝ (Fin n)),
      ContDiffOn ℝ 1 w (Set.Icc 0 t) →
        IntervalIntegrable (fun s => L (derivWithin w (Set.Icc 0 t) s)) MeasureTheory.volume 0 t) ∧
    IsLeast
        {J |
          ∃ w,
            ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧
              w t = x ∧ J = (∫ (s : ℝ) in 0..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0)}
        (PDEBase.HamiltonJacobi.hopfLax L g x t) ∧
      sInf
          {J |
            ∃ w,
              ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧
                w t = x ∧ J = (∫ (s : ℝ) in 0..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0)} =
        PDEBase.HamiltonJacobi.hopfLax L g x t
```

**Proof record:** [[Hopf-Lax-Value-Function.proof]]

## Lean dependencies

- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
<!-- generated:end -->
