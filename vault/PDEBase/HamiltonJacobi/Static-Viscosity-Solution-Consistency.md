---
type: "theorem"
title: "A static viscosity solution satisfies the equation where it is differentiable"
summary: "If u is a static viscosity subsolution (supersolution, solution) on Ω and differentiable at x in Ω, then F(x,u,∇u) ≤ 0 (≥ 0, = 0) at x."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt", "PDEBase.HamiltonJacobi.staticViscositySupersolution_nonneg_of_differentiableAt", "PDEBase.HamiltonJacobi.staticViscositySolution_eq_zero_of_differentiableAt"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$ be any set, $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, $u : \mathbb{R}^n \to \mathbb{R}$, and $x \in \Omega$ a point where $u$ is Fréchet differentiable. Then:
1. If $u$ is a [[Static-Viscosity-Subsolution]] on $\Omega$, then $F(x, u(x), \nabla u(x)) \le 0$.
2. If $u$ is a [[Static-Viscosity-Supersolution]] on $\Omega$, then $F(x, u(x), \nabla u(x)) \ge 0$.
3. If $u$ is a [[Static-Viscosity-Solution]] on $\Omega$, then $F(x, u(x), \nabla u(x)) = 0$.

No continuity of $u$ or $F$ and no openness of $\Omega$ is assumed.

## Why it matters

It shows that a viscosity solution is a classical solution wherever it happens to be differentiable, so the weak notion does not lose the equation at smooth points. Together with [[Static-Classical-Solution-Is-Viscosity-Solution]] it shows that for $C^1$ functions the two notions coincide.

## Proof idea

At a point of differentiability, $\nabla u(x)$ belongs to both $D^+u(x)$ and $D^-u(x)$ ([[Frechet-Differentials-Differentiability]]). Applying the definition at that vector gives the inequality in each case, and the equation follows from the two inequalities.

## Fidelity

Tran (2021), Exercise 1.4(a), `chapter1-HJ.tex`, lines 570–574 (the book leaves it as an exercise), via Definition 1.9 (lines 475–486) and Proposition 1.10(c) (lines 497–498), as the Lean docstring says. Differences:

- The book's setting has $\Omega$ open, $u \in C(\Omega)$ and $F$ continuous; none is needed in the Lean, so the statement is more general. For a non-open $\Omega$ the differentiability is that of $u$ as a function on $\mathbb{R}^n$.
- The book states the subsolution/supersolution refinements only implicitly (the exercise is about solutions); the Lean states all three.
- Exercise 1.4(b), the case $u \in C^1(\Omega)$, is contained in the solution case, since a $C^1$ function is differentiable at each point.

Vacuity check: the hypotheses are satisfiable, for example $u(x) = -\lvert x \rvert$ at $x \ne 0$ in $\mathbb{R}$ with $F = p^2 - 1$ (solution, gradient $\mp 1$, $F = 0$). The gradient is not a junk value, because differentiability at $x$ is a hypothesis. No integral, infimum, supremum or division occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosity`

**Lean:** `PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hsub : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F u) {x : EuclideanSpace ℝ (Fin n)}
  (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) : F x (u x) (gradient u x) ≤ 0
```

**Proof record:** [[Static-Viscosity-Solution-Consistency.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
