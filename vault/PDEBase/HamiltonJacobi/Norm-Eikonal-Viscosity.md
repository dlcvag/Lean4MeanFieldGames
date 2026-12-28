---
type: "theorem"
title: "The norm and its negative as test cases for the eikonal equation"
summary: "The norm is a viscosity subsolution of |Du| - 1 = 0 but not a supersolution, hence not a solution, in the unit ball, while minus the norm is a viscosity solution there when n > 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.norm_isStaticViscositySubsolution_eikonal", "PDEBase.HamiltonJacobi.norm_not_isStaticViscositySupersolution_eikonal", "PDEBase.HamiltonJacobi.norm_not_isStaticViscositySolution_eikonal", "PDEBase.HamiltonJacobi.neg_norm_isStaticViscositySolution_eikonal"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EikonalExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and consider the eikonal equation $\|Du\| - 1 = 0$, that is, the equation $F(x, r, p) = \|p\| - 1$, with $B = B(0, 1)$ the open unit ball.

1. The function $u(x) = \|x\|$ is a [[Static-Viscosity-Subsolution]] of the equation on all of $\mathbb{R}^n$ (for every $n$).
2. The function $u(x) = \|x\|$ is not a [[Static-Viscosity-Supersolution]] of the equation in $B$ (for every $n$).
3. Consequently $u(x) = \|x\|$ is not a [[Static-Viscosity-Solution]] of the equation in $B$ (for every $n$).
4. If $n > 0$, the function $u(x) = -\|x\|$ is a [[Static-Viscosity-Solution]] of the equation in $B$.

## Why it matters

It is the basic example that viscosity solutions select among the many almost-everywhere solutions of the eikonal equation: for $n \ge 1$ the two functions $\pm\|x\|$ both satisfy the equation almost everywhere in the ball (in dimension $n = 0$ the ball is the single point $0$, which has full measure, and the only gradient there is $0$, so $\|p\| = 1$ fails), but only $-\|x\|$ is a viscosity solution. It shows that being a subsolution does not imply being a supersolution, and illustrates the reflection principle ([[Static-Viscosity-Reflection]]).

## Proof idea

Using the differentials of the norm ([[Norm-Frechet-Differentials]]): at $x \ne 0$ the only element of either differential is a unit vector, so $\|p\| - 1 = 0$. At $0$ the superdifferential is empty (for $n > 0$), so the subsolution condition is empty, while for $n = 0$ it is $\{0\}$ and $\|0\| - 1 = -1 \le 0$. The supersolution test fails at $0$ because $0 \in D^-u(0)$ and $\|0\| - 1 = -1 < 0$. Part 4 uses reflection: $-\|x\|$ solves $\|p\| - 1 = 0$ if and only if $\|x\|$ solves $1 - \|p\| = 0$; the subsolution condition $1 - \|p\| \le 0$ holds because $D^+\|\cdot\|(0) = \emptyset$ and $\|p\| = 1$ elsewhere, and the supersolution condition $1 - \|p\| \ge 0$ holds because $\|p\| \le 1$ on $D^-\|\cdot\|(0)$ and $= 1$ elsewhere.

## Fidelity

1. Tran (2021), Exercise 6 of Chapter 1 (the sixth `\begin{exe}`, label `Exercise 1.5`), `chapter1-HJ.tex`, lines 578–585, second part: show that $u(x) = |x|$ is not a viscosity solution of $|Du| = 1$ in $B_1(0)$.
2. Differences from the book:
   - The book asks only that $\|x\|$ is not a viscosity solution. The Lean proves the sharper statement that it fails to be a supersolution, and adds that it is a subsolution (part 1, on all of $\mathbb{R}^n$) and that $-\|x\|$ is a solution (part 4). These last two are not in the book's exercise.
   - Sign convention. The equation $|Du| = 1$ is written as $F = \|p\| - 1 = 0$, with subsolutions $F \le 0$. With the opposite convention $F = 1 - \|p\|$ the roles of sub- and supersolution would be swapped.
   - Dimension. Parts 1, 2 and 3 hold for every $n$, including $n = 0$ (in $\mathbb{R}^0$ the ball is the single point $0$, $D^-u(0) = \{0\}$ and $-1 < 0$). Part 4 requires $n > 0$: for $n = 0$ the function $-\|x\| = 0$ has $D^-u(0) = \{0\}$ and $\|0\| - 1 = -1 < 0$, so it fails the supersolution condition; in positive dimension the empty superdifferential at $0$ does the work.
   - The Lean does not assume continuity of anything; both functions are continuous anyway.
3. Vacuity check: each part is about a specific function, so none is vacuous. Part 2 is the interesting negative: it exhibits $p = 0 \in D^-u(0)$ with $\|p\| - 1 = -1 < 0$, a real violated inequality and not a junk value. In part 4 the two conditions are not trivially true: at $x \ne 0$ they hold with the real value $\|p\| - 1 = 0$, and at $0$ the subsolution condition is tested on the whole closed ball $-D^-\|\cdot\|(0)$, where $\|p\| - 1 \le 0$ is a genuine inequality; only the supersolution condition at $0$ is vacuous, because $D^-(-\|\cdot\|)(0)$ is empty when $n > 0$, which is the intended behaviour at a concave kink. No integral, infimum, supremum or division with a junk value is involved.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Exercise 6.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples`

**Lean:** `PDEBase.HamiltonJacobi.norm_isStaticViscositySubsolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalExamples`

```lean
PDEBase.HamiltonJacobi.norm_isStaticViscositySubsolution_eikonal {n : ℕ} :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x x_1 p => ‖p‖ - 1) fun x => ‖x‖
```

**Proof record:** [[Norm-Eikonal-Viscosity.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
