---
type: "theorem"
title: "Static viscosity solutions by test functions"
summary: "For continuous u on an open set, the differential-form static viscosity sub-, super- and solution notions are equivalent to testing against C¹ functions on Ω, globally C¹ functions, strict extrema only, and smooth functions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiffOn", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiffOn", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff_strictLocalMax", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff_strictLocalMin", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff_strictLocal", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff_infty", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff_infty", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff_infty", "PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn_infty", "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiffOn_infty", "PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiffOn_infty"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscosityTest"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Throughout, $n \in \mathbb{N}$, $\Omega \subseteq \mathbb{R}^n$ is open, $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ is a function, and $u : \mathbb{R}^n \to \mathbb{R}$ is continuous on $\Omega$. Write the test inequalities, for $\varphi : \mathbb{R}^n \to \mathbb{R}$ and $x_0 \in \Omega$,
$$
(\mathrm{Sub})\quad F(x_0, u(x_0), \nabla\varphi(x_0)) \le 0, \qquad (\mathrm{Sup})\quad F(x_0, u(x_0), \nabla\varphi(x_0)) \ge 0.
$$
For each class of test functions below there are three equivalences, for the [[Static-Viscosity-Subsolution]], the [[Static-Viscosity-Supersolution]] and the [[Static-Viscosity-Solution]] (the last being the conjunction of the two test conditions). "Local maximum" and "local minimum" refer to the function $y \mapsto u(y) - \varphi(y)$ at $x_0$, in a neighbourhood of $x_0$ in $\mathbb{R}^n$.

**Class 1: $C^1$ on the open set.** $u$ is a subsolution if and only if (Sub) holds for every $\varphi$ of class $C^1$ on $\Omega$ and every $x_0 \in \Omega$ at which $u - \varphi$ has a local maximum. $u$ is a supersolution if and only if (Sup) holds for every such $\varphi$ and every $x_0 \in \Omega$ at which $u - \varphi$ has a local minimum. $u$ is a solution if and only if both conditions hold. No hypothesis beyond the common ones is used: $F$ is arbitrary.

**Class 2: globally $C^1$.** The same three equivalences, with $\varphi$ ranging over functions of class $C^1$ on all of $\mathbb{R}^n$. Hypotheses as in Class 1, $F$ arbitrary.

**Class 3: globally $C^1$, strict extrema only.** The same, with $\varphi$ globally $C^1$, but the test is required only at strict local extrema: for the subsolution, (Sub) is required for every $x_0 \in \Omega$ such that $u(y) - \varphi(y) < u(x_0) - \varphi(x_0)$ for all $y \ne x_0$ in some neighbourhood of $x_0$ (a strict local maximum); for the supersolution, (Sup) is required when $u(x_0) - \varphi(x_0) < u(y) - \varphi(y)$ for all $y \ne x_0$ near $x_0$ (a strict local minimum). The solution case is the conjunction. Hypotheses as in Class 1, $F$ arbitrary.

**Class 4: smooth test functions.** Here one additionally assumes that $F$ is continuous as a function of $(x, r, p)$ on $\Omega \times \mathbb{R} \times \mathbb{R}^n$. Then the same three equivalences hold with $\varphi$ ranging over $C^\infty$ functions on all of $\mathbb{R}^n$, and also (as a separate set of three equivalences) with $\varphi$ ranging over functions that are $C^\infty$ only on $\Omega$.

So Classes 1 to 3 hold for arbitrary $F$, and only Class 4 needs the continuity of $F$ on $\Omega \times \mathbb{R} \times \mathbb{R}^n$. In every class $\Omega$ is open and $u$ is continuous on $\Omega$.

## Why it matters

The book defines viscosity solutions first by test functions and then by the differentials ([[Static-Viscosity-Subsolution]]) and says that the choice of smoothness and of strictness of the extremum is immaterial. This theorem makes that statement precise and gives the flexibility used in the comparison proofs: one may assume the test function is globally $C^1$, the touching strict, or the function smooth.

## Proof idea

Classes 1 and 2 follow from [[Frechet-Differentials-Touching]]: for $p \in D^+u(x_0)$ there is a touching function $\varphi$ (on $\Omega$, respectively globally) with $\nabla\varphi(x_0) = p$, so the test inequality applied to $\varphi$ gives $F(x_0, u(x_0), p) \le 0$; conversely a test function $\varphi$ touching from above has $\nabla\varphi(x_0) \in D^+u(x_0)$. For Class 3, a touching function is replaced by $\varphi + \lVert y - x_0 \rVert^2$ (resp. $\varphi - \lVert y - x_0 \rVert^2$ for minima), which makes the extremum strict and does not change the gradient at $x_0$. For Class 4, a globally $C^1$ test function with compactly supported modification is approximated uniformly, with convergent gradients, by mollification with smooth bumps; a strict maximum is perturbed to maximizers $z_k \to x_0$ of $u - \varphi_k$, the smooth test inequality is applied at $z_k$, and the limit is taken using continuity of $F$ and of $\nabla\varphi_k$. The supersolution case follows from the subsolution case applied to $-u$ and $-F$ with reflected arguments, and the version with $\varphi$ smooth only on $\Omega$ follows from the global one: a function that is $C^\infty$ on $\Omega$ is $C^1$ on $\Omega$ (so Class 1 gives one direction), and a globally $C^\infty$ function is $C^\infty$ on $\Omega$ (which gives the other).

## Fidelity

Tran (2021), Definition 1.9 (lines 475–486), by test functions via Theorem 1.8 (lines 403–407), and the remark following Definition 1.9 on the flexibility of the class of test functions, `chapter1-HJ.tex`, lines 377–386 (Exercises 1.2 and 1.3 and the sentence after them) and line 463 (the text says the equivalence of the two definitions is clear from Theorem 1.8). The book does not state these fifteen equivalences as one numbered result. Differences:

- The book has $u \in C(\Omega)$ and $F$ continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^n$, standing hypotheses of Definition 1.9. The Lean uses $u : \mathbb{R}^n \to \mathbb{R}$ continuous on $\Omega$, and requires continuity of $F$ only in Class 4 (so Classes 1 to 3 are more general than the book).
- The book refers to $C^1$, strictness and smoothness of the test function through earlier exercises (Exercises 1.2 and 1.3, cited at line 386) and says they are equivalent; the Lean proves four formulations: $C^1(\Omega)$, globally $C^1$, strict extrema, and $C^\infty$ (globally and on $\Omega$). The strictness formulation (Class 3) uses a globally $C^1$ test function.
- The Lean proves the equivalence of the differential form with test functions; the test-function form is not a Lean definition here, so it is stated by the right-hand side of each equivalence rather than by a project note.
- The solution case is stated as the conjunction of the sub and super test conditions, rather than with a separate statement of the book.

Vacuity check: the hypotheses are satisfiable, for example $\Omega$ an open ball, $F(x, r, p) = \lVert p \rVert^2 - 1$ (continuous) and $u = -\lvert x \rvert$ (continuous). The gradient $\nabla\varphi(x_0)$ is not a junk value: in Classes 1 and 4 (on $\Omega$) the function is $C^1$ resp. $C^\infty$ on the open set $\Omega$, which contains $x_0$, and in the global classes it is globally $C^1$ or $C^\infty$, so $\varphi$ is differentiable at $x_0$. No integral, infimum, supremum or division occurs in the statements. The right-hand sides are not vacuous: the test class contains, for example, $\varphi \equiv 0$ at a local maximum of $u$, which gives the inequality $F(x_0, u(x_0), 0) \le 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosityTest`

**Lean:** `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`

```lean
PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
  PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Ω F u ↔
    ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiffOn ℝ 1 φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ → F x₀ (u x₀) (gradient φ x₀) ≤ 0
```

**Proof record:** [[Static-Viscosity-Test-Function-Equivalence.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
