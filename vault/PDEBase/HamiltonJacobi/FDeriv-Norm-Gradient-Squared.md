---
type: "theorem"
title: "First Fréchet derivative of the squared gradient norm"
summary: "At a C^2 point in Euclidean space, the squared norm of the gradient has Fréchet derivative twice the Hessian applied to the gradient."
tags: ["pde", "hamilton-jacobi", "bochner-identity"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BochnerIdentity"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $u : \mathbb{R}^d \to \mathbb{R}$, and let $x \in \mathbb{R}^d$. Assume that $u$ is twice continuously differentiable at $x$. Then the function $y \mapsto \lVert \nabla u(y) \rVert^2$ is Fréchet differentiable at $x$, and its Fréchet derivative at $x$ is the continuous linear functional
$$
\xi \longmapsto 2 \, D^2 u(x)(\nabla u(x), \xi)
\qquad (\xi \in \mathbb{R}^d).
$$

## Why it matters

This pointwise differentiation formula is the first-order ingredient of Bochner's identity ([[Bochner-Identity-Euclidean]]) and Bernstein's identity ([[Bernstein-Identity-Stationary-HJ]]), where one differentiates the auxiliary function $v = \lVert \nabla u \rVert^2$ to obtain gradient bounds for Hamilton–Jacobi and mean-field game equations.

## Proof idea

Write $\lVert \nabla u(y) \rVert^2 = \sum_{j=1}^d (\partial_{x_j} u(y))^2$ in the standard orthonormal basis of $\mathbb{R}^d$. Since $u$ is $C^2$ at $x$, each partial derivative $y \mapsto Du(y)(e_j)$ is Fréchet differentiable at $x$ with derivative $\xi \mapsto D^2 u(x)(\xi, e_j)$. Apply the product rule to each square, sum over $j$, expand $\nabla u(x)$ in the standard basis, and invoke the symmetry of the second Fréchet derivative $D^2 u(x)$ (Schwarz's theorem).

## Fidelity

This formalizes the pointwise identity $Dv = 2 D^2 u \, Du$ for $v = \lvert Du \rvert^2$ used in the proof of Lemma 3.10 in Gomes, Pimentel, and Voskanyan (2016), Section 3.3, printed pp. 25–26. In the source, $u \in C^\infty(\mathbb{T}^d)$ is smooth and periodic, and the identity is written in vector-matrix notation; here it is stated locally on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for any $d \in \mathbb{N}$ under `ContDiffAt ℝ 2 u x`, asserting both differentiability and the value of the Fréchet derivative via `HasFDerivAt`.

Vacuity check: `ContDiffAt ℝ 2 u x` guarantees that $u$ is differentiable at $x$ (so `gradient u x` is genuine) and that `fderiv ℝ u` is differentiable at $x$ (so `fderiv ℝ (fderiv ℝ u) x` is the genuine Hessian, not a junk zero). The conclusion uses `HasFDerivAt`, so differentiability of $y \mapsto \lVert \nabla u(y) \rVert^2$ at $x$ is proved rather than assumed. There are no divisions or integrals, and the hypotheses are satisfiable for every $d \in \mathbb{N}$ (including $d = 0$, where both sides vanish). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BochnerIdentity`

**Lean:** `PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

```lean
PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
  {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
  HasFDerivAt (fun y => ‖gradient u y‖ ^ 2) (2 • (fderiv ℝ (fderiv ℝ u) x) (gradient u x)) x
```

**Proof record:** [[FDeriv-Norm-Gradient-Squared.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
