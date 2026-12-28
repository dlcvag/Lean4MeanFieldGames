---
type: "theorem"
title: "The one-dimensional eikonal example"
summary: "The problem |u'| = 1 on (-1, 1) with u(±1) = 0 has no differentiable solution, 1 - |x| is a viscosity solution, and |x| - 1 is a viscosity subsolution but not a supersolution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.not_exists_classical_eikonal_1d", "PDEBase.HamiltonJacobi.one_sub_abs_isStaticViscositySolution_eikonal_1d", "PDEBase.HamiltonJacobi.abs_sub_one_isStaticViscositySubsolution_eikonal_1d", "PDEBase.HamiltonJacobi.abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EikonalExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $I = (-1, 1)$, and in dimension one let the equation be $\lvert u' \rvert - 1 = 0$, that is, $F(x, r, p) = \lvert p \rvert - 1$. For the viscosity statements the function is a function on $\mathbb{R}$ (identified with $\mathbb{R}^1$), the equation holds in $I$ and the test is made with the Fréchet differentials.

1. There is no function $u : \mathbb{R} \to \mathbb{R}$ that is continuous on $[-1, 1]$, differentiable at every point of $(-1, 1)$, satisfies $u(-1) = u(1) = 0$ and has $\lvert u'(x) \rvert = 1$ for every $x \in (-1, 1)$. Continuity of $u'$ is not assumed.
2. The function $u(x) = 1 - \lvert x \rvert$ is a [[Static-Viscosity-Solution]] of $\lvert u' \rvert - 1 = 0$ in $I$.
3. The function $u(x) = \lvert x \rvert - 1$ is a [[Static-Viscosity-Subsolution]] of the same equation in $I$.
4. The function $u(x) = \lvert x \rvert - 1$ is not a [[Static-Viscosity-Supersolution]] of the same equation in $I$.

## Why it matters

This is the model example of why classical solutions are too restrictive for first-order equations and why viscosity solutions select one almost-everywhere solution: a Rolle argument kills every differentiable candidate, while the concave tent $1 - \lvert x \rvert$ is a viscosity solution and its reflection $\lvert x \rvert - 1$, also an almost-everywhere solution with the same boundary values, is not.

## Proof idea

Part 1 is Rolle's theorem: $u$ is continuous on $[-1, 1]$ with equal endpoint values, so the derivative vanishes at some interior point, contradicting $\lvert u' \rvert = 1$. Parts 2 to 4 reduce to the norm examples ([[Norm-Eikonal-Viscosity]]) in dimension $n = 1$: on $\mathbb{R}^1$ the norm is the absolute value and the interval $I$ is the open unit ball. Adding a constant does not change the Fréchet differentials, so $1 - \lvert x \rvert = -\|x\| + 1$ is a solution because $-\|x\|$ is, and $\lvert x \rvert - 1 = \|x\| - 1$ inherits the subsolution and failed supersolution properties from $\|x\|$.

## Fidelity

1. Tran (2021), Example 1.4 (the one-dimensional eikonal equation), `chapter1-HJ.tex`, lines 205–225, Exercise 1(a) (the first `\begin{exe}`, label `Exercise 1.1`), lines 348–357, and Remark 2.35, `chapter2-HJ.tex`, lines 1280–1288.
2. Differences from the book:
   - The book's observation 1 says there is no classical ($C^1$) solution, and Exercise 1(a) asks to show it. Part 1 is stronger: it needs only differentiability at every interior point and continuity on the closed interval, not $C^1$. Its hypothesis of differentiability is not used in the proof, because the derivative of a non-differentiable function is $0$ in Lean and the equation $\lvert u'(x) \rvert = 1$ already excludes that; this does not weaken the statement.
   - Part 2 is in the book, but in Chapter 2: the commentary after Theorem 2.34 (Remark 2.35, `chapter2-HJ.tex`, lines 1280–1288) returns to this equation and says that $1 - \lvert x \rvert$ is its unique viscosity solution. The Lean docstring cites lines 1280–1288 with the file name `chapter1-HJ.tex`, which is a slip: the lines are those of `chapter2-HJ.tex`. Part 2 proves existence only; the uniqueness the book claims there is not formalized here. Example 1.4 itself is about almost-everywhere solutions and makes no viscosity claim.
   - Parts 3 and 4, on $\lvert x \rvert - 1$, are not in the book. Remark 2.35 shows a different function that is not a solution; these two statements are the formalization's own example of a function that is a subsolution and not a supersolution. Exercise 1(b), on subsolutions among the almost-everywhere solutions, is not formalized.
   - The boundary values $u(\pm 1) = 0$ appear only in part 1. Parts 2 to 4 are statements about the equation in $I$ and do not mention boundary values (the function $1 - \lvert x \rvert$ happens to vanish at $\pm 1$, whereas $\lvert x \rvert - 1$ does too).
   - The functions are defined on $\mathbb{R}^1 = $ `EuclideanSpace ℝ (Fin 1)` for parts 2 to 4, and on $\mathbb{R}$ for part 1.
3. Vacuity check: part 1 is a nonexistence statement, so its content is that the hypotheses are contradictory; each hypothesis alone is satisfiable (for example $u(x) = 1 - x^2$ is continuous, differentiable and vanishes at $\pm 1$, only the equation fails), so the conclusion is not an artefact of inconsistent hypotheses beyond the intended one. The derivative of the statement is `deriv`, which is $0$ at points of non-differentiability, but the condition $\lvert u' \rvert = 1$ excludes that junk value, so nothing silent happens. Parts 2 to 4 are statements about specific functions with real values: at $x \ne 0$ both differentials of $1 - \lvert x \rvert$ equal $\{\mp 1\}$ and $\lvert p \rvert - 1 = 0$, at $0$ the superdifferential is $[-1, 1]$ and the subdifferential is empty, and for $\lvert x \rvert - 1$ the subdifferential at $0$ is $[-1, 1] \ni 0$ with $\lvert 0 \rvert - 1 < 0$, which is the violated inequality for part 4.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 1.4 or Exercise 1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalExamples`

**Lean:** `PDEBase.HamiltonJacobi.not_exists_classical_eikonal_1d`, in `PDEBase.HamiltonJacobi.EikonalExamples`

```lean
PDEBase.HamiltonJacobi.not_exists_classical_eikonal_1d (u : ℝ → ℝ)
  (hu_cont : ContinuousOn u (Set.Icc (-1) 1))
  (_hu_diff : ∀ x ∈ Set.Ioo (-1) 1, DifferentiableAt ℝ u x) (hu_neg1 : u (-1) = 0) (hu_1 : u 1 = 0)
  (hu_eq : ∀ x ∈ Set.Ioo (-1) 1, |deriv u x| = 1) : False
```

**Proof record:** [[Eikonal-1D-Example.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
