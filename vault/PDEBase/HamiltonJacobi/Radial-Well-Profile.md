---
type: "definition"
title: "Radial profile with several wells and its monotone branches"
summary: "A profile phi on [0, infinity) alternately strictly increasing and decreasing between 0 = s_0 < ... < s_2m, with decreasing local minima and increasing local maxima and phi -> infinity; and monotone branches phi_0, ..., phi_2m that agree with phi on the pieces."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsRadialWellProfile", "PDEBase.HamiltonJacobi.IsRadialWellProfile.mk", "PDEBase.HamiltonJacobi.IsRadialWellBranches", "PDEBase.HamiltonJacobi.IsRadialWellBranches.mk"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $m \in \mathbb{N}$, $s : \mathbb{N} \to \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R}$.

1. $\varphi$ is a **radial profile with $m$ wells** at the points $s$ if $m \ge 1$, $0 = s_0 < s_1 < \dots < s_{2m}$, $\varphi$ is continuous on $[0, \infty)$, strictly increasing on $[s_{2i}, s_{2i+1}]$ for $i < m$ and on $[s_{2m}, \infty)$, strictly decreasing on $[s_{2i+1}, s_{2i+2}]$ for $i < m$, $\varphi(s_0) > \varphi(s_2) > \dots > \varphi(s_{2m})$, $\varphi(s_1) < \varphi(s_3) < \dots < \varphi(s_{2m-1})$, and $\varphi(r) \to \infty$ as $r \to \infty$.
2. A family $\varphi_0, \varphi_1, \dots$ of functions $\mathbb{R} \to \mathbb{R}$ is a family of **monotone branches** of $\varphi$ if, for $i \le m$, $\varphi_{2i}$ is continuous and strictly increasing on $[0, \infty)$, tends to $+\infty$, equals $\varphi$ on $[s_{2i}, s_{2i+1}]$ for $i < m$ and on $[s_{2m}, \infty)$ for $i = m$, and $\varphi_{2i+2} \le \varphi_{2i}$ on $[0, \infty)$ for $i < m$; and, for $i < m$, $\varphi_{2i+1}$ is continuous and strictly decreasing on $[0, \infty)$, tends to $-\infty$, equals $\varphi$ on $[s_{2i+1}, s_{2i+2}]$, and $\varphi_{2i+1} \le \varphi_{2i+3}$ on $[0, \infty)$ when $i + 1 < m$.

## Why it matters

These are the hypotheses of the decomposition of the effective Hamiltonian of $\varphi(\lvert p \rvert) - V(y)$ into those of monotone pieces ([[Effective-Hamiltonian-Radial-Wells]]). The profile of Lemma 4.34 ([[Effective-Hamiltonian-Two-Wells]]), increasing on $[0, 1]$, decreasing on $[1, 2]$ and increasing on $[2, \infty)$, is the case $m = 1$, with $s_1 = 1$ and $s_2 = 2$. The one-well Hamiltonian $(\lvert p \rvert^2 - 1)^2$ of the book's earlier case is not a profile here: its radial profile $(r^2 - 1)^2$ decreases at once to the right of $0$, while a profile must increase on $[0, s_1]$ with $s_1 > 0$.

## Behaviour

The local minima of $\varphi$ are at $s_0, s_2, \dots, s_{2m}$, and $\min_{[0,\infty)} \varphi = \varphi(s_{2m})$; the local maxima are at $s_1, \dots, s_{2m-1}$, and $\max_{[0, s_{2m}]} \varphi = \varphi(s_{2m-1})$. Branches exist for every profile, built from the last branch backwards: $\varphi_{2m}$ is $\varphi$ on $[s_{2m}, \infty)$, and below $s_{2m}$ any continuous increasing function with values under $\varphi(s_{2m})$; then each earlier increasing piece is extended beyond its interval by an increasing tail that dominates the next branch (for instance the running maximum of that branch plus a linear term), and below its interval by an increasing function lying above the next branch and below the piece's value at its left end (possible since the minima $\varphi(s_{2i})$ decrease), and the decreasing branches are built in the same way. Linear tails do not always work: for $\varphi(r) = 1 + r$ on $[0, 1]$, $4 - 2r$ on $[1, 2]$ and $e^{r - 2} - 1$ beyond $2$, a profile with $m = 1$, any linear extension of the first piece eventually lies below $\varphi_2 = \varphi$ on the tail, contradicting $\varphi_2 \le \varphi_0$. The values of $s$ beyond $2m$ and of the branches beyond index $2m$ play no role.

## Fidelity

Tran (2021), Section 4.6, the first general radial case: display `eq: H bar nonconvex general radial 1`, `chapter-periodic.tex`, lines 2044–2054, and the construction of the branches, lines 2058–2065. Differences: the book writes the monotonicity on open intervals; for a continuous $\varphi$ the closed intervals say the same. The book's $\varphi(s_{2m+1}) = \infty$ with $s_{2m+1} = \infty$ is the limit $\varphi(r) \to \infty$. The book's $m \in \mathbb{N}$ starts at $1$, since the base case of its induction is $m = 1$. The book's $\varphi_{2i}$ and $\varphi_{2i+1}$ are functions on $[0, \infty)$; here they are functions on $\mathbb{R}$ of which only the values on $[0, \infty)$ matter, as they are applied to $\lvert p \rvert$.

Vacuity check: both predicates can be met (piecewise linear $\varphi$ and branches) and are not always true ($\varphi = 0$ is not a profile). No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsRadialWellProfile`, in `PDEBase.Spec.HamiltonJacobi.RadialWells`

```lean
PDEBase.HamiltonJacobi.IsRadialWellProfile (m : ℕ) (s : ℕ → ℝ) (φ : ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
