---
type: "definition"
title: "The integrability bounds of Theorem 1.5"
summary: "m in L^beta, Du in L^alpha, the negative part of u_t in L^beta', and the shifted energy bound."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.shiftedEnergy", "TimeDependentMFGChallenge.SolutionRegularity", "TimeDependentMFGChallenge.SolutionRegularity.mk"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T,\alpha,\beta\in\mathbb{R}$, $m$ a [[GU-Cylinder|space-time field]], $Du$ a space-time gradient field, and $\nu$ a finite signed measure with [[GU-Time-Derivative-Parts|parts]] $u_t^{\rm ac}$, $u_t^{\rm s}$. For $s\in\mathbb{R}$ and $y\in\mathbb{R}^d$, the **shifted energy** is the function
$$
E_{s,y}(t,x) = m\bigl(t-s,\ (\{x_i-y_i\})_{i}\bigr)\,\Vert Du(t,x)\Vert_\infty^{\alpha},
$$
where $\{\cdot\}$ is the fractional part, so the space shift is taken modulo the [[GU-Unit-Cube|unit cube]].

The data $(m,Du,\nu)$ satisfy the **integrability bounds** if:

1. $m\in L^\beta(Q)$;
2. each component $Du_i\in L^\alpha(Q)$;
3. $u_t^{\rm s}\ge0$ ([[GU-Time-Derivative-Parts]]), and $\max(-u_t^{\rm ac},0)\in L^{\beta'}(Q)$, with $\beta'=\beta/(\beta-1)$ ([[GU-Conjugate-Exponent]]);
4. there is $K\in\mathbb{R}$ such that for every $s\in[0,T]$ and every $y\in\mathbb{R}^d$, $E_{s,y}$ is integrable on $(s,T)\times[0,1)^d$ and $\int_{(s,T)\times[0,1)^d}E_{s,y}\,dz\le K$.

The paper uses these bounds only for $\alpha>1$ and $\beta>1$. The Lean predicate takes any real $T$, $\alpha$ and $\beta$, and reads each $L^p$ at the extended real $\max(p,0)$, which is $0$ when $p\le0$; at $\beta=1$ Lean's division by $0$ also gives $\beta'=0$. At an exponent $0$ a clause asks only almost-everywhere strong measurability, and for exponents below $1$ the spaces are not Lebesgue spaces in the paper's sense, so outside $\alpha,\beta>1$ the predicate is not the paper's condition. No statement uses it there: every statement that uses it takes its exponents from [[GU-Power-Growth-Assumption|basic power growth]], which assumes $\alpha>1$ and $\beta>1$.

## Why it matters

It is part of the conclusion of [[GU-Theorem-Weak-Exists]], a hypothesis of [[GU-Theorem-Weak-Is-Strong]], and defines the classes of [[GU-Value-Class]] and [[GU-Subsolution-Class]].

## Fidelity

These are `integrability.further.m`, `.du`, `.ut`, `.mdu` of Theorem 1.5, `main.tex`, l. 356–361, and (1.1)–(1.4) in the numbering of the design note. Differences:

- **Statement 3.** The paper says $(u_t)^-\in L^{\beta'}(Q)$. Read as a statement about the negative part of the measure $u_t$: its negative part is absolutely continuous with density in $L^{\beta'}$. The Lean takes this as: the singular part of $\nu$ is nonnegative and the negative part of the density is in $L^{\beta'}$. The measure's negative part is then $(u_t^{\rm ac})^-dz$, so the two readings agree.
- **Statement 4.** The paper has $\sup_{(s,y)\in\bar Q}\int_s^T\!\!\int_{\mathbb{T}^d}m(t-s,x-y)|Du(t,x)|^\alpha\,dxdt<\infty$. The Lean takes the supremum over *every* $s\in[0,T]$ and *every* $y\in\mathbb{R}^d$ (not an essential supremum, and $y$ over $\mathbb{R}^d$, which by periodicity of the shift covers the torus), requires each integral to be a convergent integral, and bounds them by a single $K$. Since $t\in(s,T)$, $t-s\in(0,T-s)\subset(0,T)$, so $m$ is evaluated inside the cylinder in time. With $s=0,y=0$ the integrand is $m\,\Vert Du\Vert^\alpha$. As a consequence of integrability being required, the integral is not $0$ by the convention for non-integrable functions.
- **Norm.** $\Vert Du\Vert_\infty$ replaces $|Du|$; $L^\alpha$ membership and the finiteness of the supremum are unaffected, with a different value.
- **Representatives.** $m$, $Du$ and $u_t^{\rm ac}$ are functions; statements are almost everywhere on $Q$. The shifted $m$ is also nonnegative almost everywhere when $m$ is, as in [[GU-Density]]; this note does not itself require $m\ge0$.

**Point for the author.**
- Is $(u_t)^-\in L^{\beta'}$ a statement about the measure, so that it entails $u_t^{\rm s}\ge0$? The proofs (l. 2061, 2141, 2613) suggest so.
- Is the supremum in (1.4) (l. 360) over every $(s,y)\in\bar Q$, or essential? The Lean takes every $(s,y)$, with $x-y$ modulo the torus.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.shiftedEnergy`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.shiftedEnergy {d : ℕ} (α : ℝ) (m : TimeDependentMFGChallenge.STField d)
  (Du : TimeDependentMFGChallenge.STGradient d) (s : ℝ) (y : TimeDependentMFGChallenge.Point d) :
  TimeDependentMFGChallenge.STField d
```

## Lean dependencies

- [[GU-Conjugate-Exponent]]
- [[GU-Cylinder]]
- [[GU-Time-Derivative-Parts]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
