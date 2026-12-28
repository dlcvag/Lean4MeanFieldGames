---
type: "theorem"
title: "Fréchet differentials of the Euclidean norm"
summary: "The subdifferential of the norm at 0 is the closed unit ball, the superdifferential there is empty (for n > 0), and away from 0 both equal the single unit vector in the direction of x."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.frechetSubdiff_norm_zero", "PDEBase.HamiltonJacobi.frechetSuperdiff_norm_zero", "PDEBase.HamiltonJacobi.frechetDifferentials_norm_of_ne_zero"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EikonalExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $u(x) = \|x\|$ be the Euclidean norm on $\mathbb{R}^n$. The sets $D^-u(x)$ and $D^+u(x)$ are the [[Frechet-Subdifferential]] and the [[Frechet-Superdifferential]] of $u$ at $x$.

1. $D^-u(0) = \{p \in \mathbb{R}^n : \|p\| \le 1\}$, the closed unit ball. This holds for every $n$.
2. If $n > 0$, then $D^+u(0) = \emptyset$.
3. If $x \ne 0$, then $D^+u(x) = D^-u(x) = \{x / \|x\|\}$. (Since $x \ne 0$ forces $n > 0$, no dimension condition is stated.)

## Why it matters

These are the computations behind the standard example that $\|x\|$ is a viscosity subsolution but not a supersolution of the eikonal equation ([[Norm-Eikonal-Viscosity]]). They show concretely how the one-sided differentials of a function with a kink are empty on one side and large on the other.

## Proof idea

For part 1, the subgradient inequality at $0$ reads $\|h\| \ge \langle p, h\rangle - \varepsilon\|h\|$ for small $h$; Cauchy–Schwarz gives it when $\|p\| \le 1$, and testing along $h = tp$ with $t \to 0^+$ shows it fails when $\|p\| > 1$. For part 2, testing the superdifferential inequality along a direction $h = te$ with $\langle p, e\rangle \le 0$ gives $\|h\| \le \varepsilon\|h\|$ for all small $\varepsilon$, impossible, and such a direction exists when $n > 0$. Part 3 follows because the norm is differentiable away from $0$ with gradient $x/\|x\|$, and at a point of differentiability both differentials equal the gradient.

## Fidelity

1. Tran (2021), Exercise 6 of Chapter 1 (the sixth `\begin{exe}`, label `Exercise 1.5`), `chapter1-HJ.tex`, lines 578–585, first part: compute $D^\pm u$ for $u(x) = |x|$ on $B_1(0)$.
2. Differences from the book:
   - The book asks for the sets on the open unit ball $B_1(0)$; the Lean computes them for $u(x) = \|x\|$ on all of $\mathbb{R}^n$. The differentials are local, and the ball is open, so on $B_1(0)$ the sets are the same.
   - The book states no dimension restriction. The Lean excludes $n = 0$ in part 2 only: in $\mathbb{R}^0$ the space is a point, every function is $0$, and $D^+u(0) = \{0\}$, not empty. Part 1 also holds for $n = 0$ (both sides are $\{0\}$). Part 3 is empty of content for $n = 0$ because no $x \ne 0$ exists.
   - The book's exercise has no answer printed; the Lean fixes the answer as stated above.
3. Vacuity check: each part is a set equality for a concrete function, so it cannot be vacuously true. In part 3 the hypothesis $x \ne 0$ is satisfiable exactly when $n > 0$, and the vector $\|x\|^{-1}x$ has norm $1$, so no division by $0$ occurs. The differentials are inequality-defined sets, so no `fderiv` junk value appears.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Exercise 6.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples`

**Lean:** `PDEBase.HamiltonJacobi.frechetSubdiff_norm_zero`, in `PDEBase.HamiltonJacobi.EikonalExamples`

```lean
PDEBase.HamiltonJacobi.frechetSubdiff_norm_zero {n : ℕ} :
  AnalysisBase.Convex.frechetSubdiff (fun x => ‖x‖) 0 = Metric.closedBall 0 1
```

**Proof record:** [[Norm-Frechet-Differentials.proof]]

## Lean dependencies

- [[Frechet-Subdifferential]]
- [[Frechet-Superdifferential]]
<!-- generated:end -->
