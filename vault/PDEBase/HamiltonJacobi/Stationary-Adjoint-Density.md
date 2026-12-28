---
type: "definition"
title: "Stationary adjoint density of the viscous cell problem"
summary: "σ is continuous, periodic, nonnegative, of mass 1 on the torus, and solves -div(D_pH(x, Du) σ) - εΔσ = 0 weakly: the book's eq: adjoint 0 ep."
tags: ["pde", "hamilton-jacobi", "weak-kam", "adjoint-method"]
aliases: ["eq: adjoint 0 ep of Tran", "sigma^epsilon of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsStationaryAdjointDensity"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $\varepsilon \in \mathbb{R}$, and $u : \mathbb{R}^n \to \mathbb{R}$. A function $\sigma : \mathbb{R}^n \to \mathbb{R}$ is a **stationary adjoint density** for $H$, $\varepsilon$ and $u$ if

- $\sigma$ is continuous and $\mathbb{Z}^n$-periodic in the sense of [[Smooth-Periodic-Function]];
- $\sigma(x) \ge 0$ for every $x$;
- $\int_{(0,1]^n} \sigma(x)\,dx = 1$, the integral over the unit cell of [[Torus-Measure]];
- for every $C^2$, $\mathbb{Z}^n$-periodic $\varphi : \mathbb{R}^n \to \mathbb{R}$,
$$
\int_{(0,1]^n} \big( D_pH(x, Du(x)) \cdot D\varphi(x) - \varepsilon \Delta \varphi(x) \big)\, \sigma(x)\,dx = 0 ,
$$
where $D_pH(x, p)$ is the gradient of $p \mapsto H(x, p)$, $Du$ and $D\varphi$ are gradients, and $\Delta \varphi = \sum_{i=1}^n \partial_{ii} \varphi$.

The conditions make sense for every $H$ and $u$, but the last one is the adjoint equation of the linearization only when $u$ is differentiable and $H(x, \cdot)$ is differentiable at $Du(x)$, with $x \mapsto D_pH(x, Du(x))$ continuous: as for $H$ the Hamiltonian of a periodic Tonelli Lagrangian, which is $C^2$, and $u$ a $C^2$ [[Viscous-Cell-Solution]], the only case the statements use. Where a gradient does not exist it is Lean's value $0$, and the predicate has no meaning of its own: for $n = 1$, $\varepsilon = 1$, $H(x, p) = \lvert p\rvert$ and $u = 0$, the constant $\sigma = 1$ satisfies every condition although $D_pH(x, 0)$ does not exist.

## Why it matters

For such $H$ and $u$, the last condition is the weak form of the adjoint equation $-\operatorname{div}(D_pH(x, Du)\sigma) - \varepsilon\Delta\sigma = 0$ of the linearization of the [[Viscous-Cell-Solution]] equation at $u$. Pushing $\sigma\,dx$ forward by $x \mapsto (x, Du(x))$ gives the measures whose limits as $\varepsilon \to 0$ are Mather measures (Theorem 7.23), and it is the weight in the $L^2$ Lipschitz graph estimate [[Viscous-Cell-Hessian-Adjoint-Bound]].

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the equation `eq: adjoint 0 ep` and the normalization after it, `chapter-weakkam.tex`, lines 1039–1048.
2. Differences from the book:
   - The book writes the equation in strong form and says that it has a unique nonnegative solution of mass $1$. The definition uses the weak form, tested against $C^2$ periodic functions, which needs no derivative of $\sigma$ or of $D_pH(x, Du)$; the book's proof of Theorem 7.23 uses exactly this weak form (lines 1078–1083).
   - The book's $\sigma^\varepsilon$ is a smooth function on $\mathbb{T}^n$; here it is a continuous periodic function on $\mathbb{R}^n$, and $\int_{\mathbb{T}^n}$ is the integral over the cell $(0,1]^n$.
   - $D_pH$ is written as the gradient of $H$ in $p$ (the owner's decision 8 of 13 December 2026).
   - $u$ is a parameter; the statements take it to be a [[Viscous-Cell-Solution]].
3. Integrals: $\sigma$ is continuous and periodic, so it is integrable on the cell, and the mass condition is a true integral. For the Hamiltonians of the targets and $u$ a $C^2$ periodic function, the integrand of the weak form is continuous and periodic, hence integrable, so Lean's value $0$ for a non-integrable integral does not enter.
4. Satisfiable: for $H(x, p) = \lvert p\rvert^2$ and $u = 0$, the constant $\sigma = 1$ satisfies it, since $D_pH(x, 0) = 0$ and the integral of $\Delta\varphi$ over a period cell vanishes. For a [[Viscous-Cell-Solution]] of the targets, existence and uniqueness are [[Stationary-Adjoint-Density-Existence]].
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStationaryAdjointDensity`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.IsStationaryAdjointDensity {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
  (u σ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
