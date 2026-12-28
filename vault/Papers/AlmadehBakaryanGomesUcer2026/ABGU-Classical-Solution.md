---
type: "definition"
title: "Classical solution of the ranking planning problem"
summary: "A twice continuously differentiable value function and a continuously differentiable nonnegative density solving Problem 1 with its planning and zero-flux conditions."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.IsClassicalMFP", "RankingMFPChallenge.IsClassicalMFP.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, $m_0,m_T:\mathbb{R}\to\mathbb{R}$, and let $u,m$ be functions on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, with [[ABGU-Partial-Derivatives|partial derivatives]] taken within $\bar\Omega$. The pair $(u,m)$ is a **classical solution of Problem 1** if:
- $u$ is twice continuously differentiable on $\bar\Omega$, and $m$ is continuously differentiable on $\bar\Omega$;
- $m\ge 0$ on $\bar\Omega$;
- (Hamilton–Jacobi equation) for every $(t,x)\in\Omega$,
$$-u_t(t,x) + H\bigl(x,u_x(t,x)\bigr) = \int_0^x m(t,y)\,dy;$$
- (transport equation) for every $(t,x)\in\Omega$, the function $y\mapsto m(t,y)\,D_pH\bigl(y,u_x(t,y)\bigr)$ is differentiable at $x$, and with $b$ its derivative there,
$$m_t(t,x) - b = 0;$$
- (planning conditions) $m(0,x)=m_0(x)$ and $m(T,x)=m_T(x)$ for every $x\in[0,1]$;
- (zero flux) for every $t\in(0,T)$,
$$m(t,0)\,D_pH\bigl(0,u_x(t,0)\bigr)=0 \quad\text{and}\quad m(t,1)\,D_pH\bigl(1,u_x(t,1)\bigr)=0 .$$

## Why it matters

It is the solution concept of [[ABGU-Theorem-Uniqueness-MFP]] and of both parts of the Linking Lemma, [[ABGU-Theorem-Linking-Potential-To-MFP]] and [[ABGU-Theorem-Linking-MFP-To-Potential]].

## Fidelity

This is Problem 1 (`main problem`), `main.tex`, l. 282–299, read with $(u,m)\in\mathcal{C}^2(\bar\Omega)\times\mathcal{C}^1(\bar\Omega)$ as in the Linking Lemma.

- **Regularity.** The paper's $\mathcal{C}^k(\bar\Omega)$ is `ContDiffOn` on the closed rectangle, with derivatives within it (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2).
- **The flux derivative.** The Lean asks for the $x$-derivative of the flux $m\,D_pH(x,u_x)$ to exist, with a witness, so that no derivative is $0$ by default. Under [[ABGU-Hamiltonian-Assumption|Assumption 1]] and the regularity above it exists.
- **Zero flux.** The paper writes $-m\,D_pH(x,u_x)=0$ on $(0,T)\times\{0,1\}$; the Lean drops the sign and states it for $t\in(0,T)$ at $x=0$ and $x=1$ (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 6).
- **Positivity.** The definition has $m\ge0$ only, as Problem 1 does. The theorems add $m>0$ on the closed rectangle as a separate hypothesis (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **$D_pH$** is an argument; it is tied to $H$ by Assumption 1 in the theorems.
- **Integral.** The integrand of the Hamilton–Jacobi equation is continuous in $y$ on $[0,1]$.

**Point for the author.** Is $m>0$ in Corollary 1.3 meant on the closed rectangle $\bar\Omega$, as drafted, or in $\Omega$ only?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.IsClassicalMFP`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.IsClassicalMFP (T : ℝ) (H DpH : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
  (u m : RankingMFPChallenge.SpaceTime → ℝ) : Prop
```

## Lean dependencies

- [[ABGU-Partial-Derivatives]]
- [[ABGU-Rectangle]]
<!-- generated:end -->
