---
type: "definition"
title: "Solution of the cell problem"
summary: "A function v solves the cell problem H(y, p + Dv) = c if it is a static viscosity solution of that equation on all of R^n."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsCellSolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $p \in \mathbb{R}^n$, $c \in \mathbb{R}$ and $v : \mathbb{R}^n \to \mathbb{R}$. The function $v$ is a **solution of the cell problem**
$$
H(y, p + Dv(y)) = c \qquad \text{in } \mathbb{R}^n
$$
if $v$ is a [[Static-Viscosity-Solution]] on $\Omega = \mathbb{R}^n$ of $F(y, r, q) = 0$ with $F(y, r, q) = H(y, p + q) - c$. That is, for every $y$: $H(y, p + q) \le c$ for every Fréchet superdifferential $q$ of $v$ at $y$ ([[Static-Viscosity-Subsolution]]), and $H(y, p + q) \ge c$ for every Fréchet subdifferential $q$ of $v$ at $y$ ([[Static-Viscosity-Supersolution]]).

Continuity and periodicity of $v$ are not part of the predicate; they are added where needed, as in [[Cell-Constant]].

## Why it matters

This is the equation of the corrector in periodic homogenization. Asking for a continuous periodic solution gives a [[Cell-Constant]], and the unique cell constant is the [[Effective-Hamiltonian]].

## Behaviour

The equation does not involve the value $v(y)$, only its differentials, so $v + C$ is a solution whenever $v$ is. Where $v$ is differentiable at $y$ both differentials are $\{\nabla v(y)\}$ and the condition reads $H(y, p + \nabla v(y)) = c$. Example: for $H(y, q) = \lVert q \rVert^2$, $p = 0$ and $c = 0$, the constant $v = 0$ is a solution, since its differentials at every point are $\{0\}$; with $c = 1$ it is not.

## Fidelity

1. Tran (2021), the cell problem labelled `Lec31-Cell`, `chapter-periodic.tex`, line 228, as used in Theorem 4.3, lines 249–252.
2. Differences from the book:
   - The book writes the equation on the torus; the Lean writes it on $\mathbb{R}^n$, and periodicity of $v$ is asked separately where the book's statements need it.
   - The book defines viscosity solutions with $C^1$ test functions; the Lean uses the equivalent differential form with Fréchet sub- and superdifferentials of [[Static-Viscosity-Solution]] (the equivalence is [[Static-Viscosity-Test-Function-Equivalence]]). The static equation has a slot $r$ for the value of the unknown, which $F$ ignores.
3. Vacuity check: satisfiable, as in Behaviour, and not trivially true. The differentials are sets, empty where nothing touches, so no derivative takes a junk value. No integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns the cell problem.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsCellSolution`, in `PDEBase.Spec.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.IsCellSolution {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
  (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
