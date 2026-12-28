---
type: "theorem"
title: "Bochner's pointwise identity on Euclidean space"
summary: "At a C^3 point in Euclidean space, the Laplacian of the squared gradient norm equals twice the squared Frobenius norm of the Hessian plus twice the inner product of the gradient with the gradient of the Laplacian."
tags: ["pde", "hamilton-jacobi", "bochner-identity"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BochnerIdentity"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $u : \mathbb{R}^d \to \mathbb{R}$, and let $x \in \mathbb{R}^d$. Assume that $u$ is three times continuously differentiable at $x$. Writing $e_1, \dots, e_d$ for the standard orthonormal basis of $\mathbb{R}^d$, the Laplacian of $y \mapsto \lVert \nabla u(y) \rVert^2$ at $x$ satisfies
$$
\Delta\bigl(y \mapsto \lVert \nabla u(y) \rVert^2\bigr)(x)
= 2 \sum_{i=1}^d \sum_{j=1}^d \bigl(D^2 u(x)(e_i, e_j)\bigr)^2
  + 2 \langle \nabla u(x), \nabla(\Delta u)(x) \rangle.
$$

## Why it matters

Bochner's identity is the core differential computation behind the Bernstein method for gradient bounds in second-order elliptic and Hamilton–Jacobi equations. Combined with a stationary Hamilton–Jacobi equation, it yields [[Bernstein-Identity-Stationary-HJ]].

## Proof idea

Decompose $\lVert \nabla u(y) \rVert^2 = \sum_{j=1}^d (\partial_{x_j} u(y))^2$. Because $u$ is $C^3$ at $x$, each partial derivative $g_j(y) = Du(y)(e_j)$ is $C^2$ at $x$, so the Laplacian distributes over the finite sum and the product rule gives $\Delta(g_j^2)(x) = 2 \sum_{i=1}^d (\partial_{x_i} g_j(x))^2 + 2 g_j(x) \Delta g_j(x)$. Repeated use of the symmetry of second derivatives for $u$ and for each $g_i$ commutes $\Delta$ with $\partial_{x_j}$, giving $\Delta g_j(x) = \partial_{x_j}(\Delta u)(x)$, and summing over $j$ produces the inner product $2 \langle \nabla u(x), \nabla(\Delta u)(x) \rangle$.

## Fidelity

This formalizes the pointwise Euclidean Bochner identity $\Delta(\lvert Du \rvert^2) = 2 \lvert D^2 u \rvert^2 + 2 Du \cdot D(\Delta u)$ used in Gomes, Pimentel, and Voskanyan (2016), Section 3.3, Lemma 3.10 and eq. (3.19) in the proof of Theorem 3.11, printed pp. 25–26. In the source, $u \in C^\infty(\mathbb{T}^d)$ is smooth on the flat torus and Lemma 3.10 states integral inequalities on $\mathbb{T}^d$ derived from this computation; here only the local pointwise identity on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) is formalized, for any $d \in \mathbb{N}$ under `ContDiffAt ℝ 3 u x`. The squared Frobenius norm of the Hessian is written explicitly as the double sum of squared entries $D^2 u(x)(e_i, e_j)$.

Vacuity check: `ContDiffAt ℝ 3 u x` implies that $u$ is $C^3$ in a neighborhood of $x$, so $y \mapsto \lVert \nabla u(y) \rVert^2$ is $C^2$ at $x$, $\Delta u$ is $C^1$ at $x$, and $D^2 u(x)$ is genuine. Consequently, `Δ (fun y => ‖gradient u y‖ ^ 2) x`, `gradient u x`, `gradient (Δ u) x`, and `fderiv ℝ (fderiv ℝ u) x` are all genuine derivatives rather than junk zeros. There are no divisions or integrals, and the hypothesis is satisfiable for every $d \in \mathbb{N}$ (at $d = 0$ all sums and inner products vanish). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BochnerIdentity`

**Lean:** `PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

```lean
PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
  {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
  Laplacian.laplacian (fun y => ‖gradient u y‖ ^ 2) x =
    2 *
        ∑ i,
          ∑ j,
            ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) ^
              2 +
      2 * inner ℝ (gradient u x) (gradient (Laplacian.laplacian u) x)
```

**Proof record:** [[Bochner-Identity-Euclidean.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
