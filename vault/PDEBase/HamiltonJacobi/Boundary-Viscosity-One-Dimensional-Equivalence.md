---
type: "theorem"
title: "Definition E.1 in dimension one"
summary: "A function on R is a viscosity solution of a boundary value problem on a set U of R, with derivatives, exactly when its transport to R^1 is one in the sense of Definition E.1."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "boundary-value-problems", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $U \subseteq \mathbb{R}$, $F, B : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R}$. Identify $\mathbb{R}$ with $\mathbb{R}^1$ by $t \mapsto (t)$. Then the function $x \mapsto u(x_1)$ on $\mathbb{R}^1$ is a viscosity solution, in the sense of [[Boundary-Viscosity-Solution]], of the problem on the image of $U$ with $F(x_1, z, p_1)$ and $B(x_1, z, p_1)$, if and only if $u$ is a viscosity solution of the problem with $F$ and $B$ on $U$ in the sense of [[Boundary-Viscosity-Solution-One-Dimensional]].

## Why it matters

It justifies stating on $\mathbb{R}$ the examples of Appendix E that use Definition E.1, the Dirichlet example E.4(b) ([[Dirichlet-Viscosity-Example]]) and the Neumann example E.6(b) ([[Neumann-Viscosity-Example]]): each is then an example of Definition E.1 itself. Examples E.2(b) and E.2(c) use the state-constraint notion instead, which this statement does not cover.

## Proof idea

The identification is a linear isometry, so it carries closures, boundaries, strict extrema and $C^1$ functions to each other, and the derivative of $\varphi$ at $t$ is the single coordinate of the gradient of the transported function.

## Fidelity

No source prints this statement: it is a project lemma, which identifies two ways of writing Definition E.1 of Tran (2021) (`appendix-boundary-value.tex`, lines 35–58) when $n = 1$, one on $\mathbb{R}^1$ with gradients and one on $\mathbb{R}$ with derivatives. The book applies Definition E.1 directly on intervals of $\mathbb{R}$ and never compares the two. The statement is for the viscosity solution notion of Definition E.1, which Examples E.4(b) (Dirichlet) and E.6(b) (Neumann) use. It does not cover Examples E.2(b) and E.2(c), which use the state-constraint notion, a different definition: its subsolution test is made only at points of $U$, not at points of the boundary.

Vacuity check: an equivalence between two predicates, both satisfiable and not always true (the examples). The derivative and gradient are of $C^1$ test functions only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BoundaryViscosity`

**Lean:** `PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

```lean
PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff (U : Set ℝ) (F B : ℝ → ℝ → ℝ → ℝ)
  (u : ℝ → ℝ) :
  (PDEBase.HamiltonJacobi.IsBoundaryViscositySolution ((fun t => WithLp.toLp 2 fun x => t) '' U)
      (fun x z p => F (x.ofLp 0) z (p.ofLp 0)) (fun x z p => B (x.ofLp 0) z (p.ofLp 0)) fun x =>
      u (x.ofLp 0)) ↔
    PDEBase.HamiltonJacobi.IsBoundaryViscositySolution1D U F B u
```

**Proof record:** [[Boundary-Viscosity-One-Dimensional-Equivalence.proof]]

## Lean dependencies

- [[Boundary-Viscosity-Solution]]
- [[Boundary-Viscosity-Solution-One-Dimensional]]
<!-- generated:end -->
