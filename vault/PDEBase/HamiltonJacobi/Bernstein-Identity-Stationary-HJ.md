---
type: "theorem"
title: "Bernstein's pointwise identity for the stationary quadratic Hamilton–Jacobi equation"
summary: "For a C^3 local solution of the stationary quadratic Hamilton–Jacobi equation, the squared gradient norm satisfies Bernstein's second-order identity."
tags: ["pde", "hamilton-jacobi", "bochner-identity", "bernstein-method"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj"]
challenge: "Challenges.PDEBase.HamiltonJacobi.BochnerIdentity"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $u, V : \mathbb{R}^d \to \mathbb{R}$, let $x, dV \in \mathbb{R}^d$, and let $\overline{H} \in \mathbb{R}$. Assume that $u$ is three times continuously differentiable at $x$, that $V$ has gradient $dV$ at $x$, and that the stationary quadratic Hamilton–Jacobi equation
$$
-\Delta u(y) + \frac{1}{2} \lVert \nabla u(y) \rVert^2 + V(y) = \overline{H}
$$
holds for all $y$ in a neighborhood of $x$. Writing $v(y) := \lVert \nabla u(y) \rVert^2$ and $e_1, \dots, e_d$ for the standard orthonormal basis of $\mathbb{R}^d$, we have
$$
-\Delta v(x)
+ 2 \sum_{i=1}^d \sum_{j=1}^d \bigl(D^2 u(x)(e_i, e_j)\bigr)^2
+ \langle \nabla u(x), \nabla v(x) \rangle
+ 2 \langle \nabla u(x), dV \rangle = 0.
$$

## Why it matters

This identity is the starting point of the Bernstein method for a priori Lipschitz estimates for stationary Hamilton–Jacobi equations and stationary mean-field game systems: at a maximum of $v = \lVert \nabla u \rVert^2$, one has $-\Delta v \ge 0$ and $\nabla v = 0$, allowing the Hessian term $2 \lvert D^2 u \rvert^2$ to control the potential gradient term $2 \langle \nabla u, \nabla V \rangle$.

## Proof idea

Rewrite the local Hamilton–Jacobi equation as $\Delta u(y) = \frac{1}{2} v(y) + V(y) - \overline{H}$ on a neighborhood of $x$. By [[FDeriv-Norm-Gradient-Squared]], $v$ is differentiable at $x$, and by hypothesis $V$ has gradient $dV$ at $x$, so $\nabla(\Delta u)(x) = \frac{1}{2} \nabla v(x) + dV$. Substituting this into Bochner's identity ([[Bochner-Identity-Euclidean]]) and rearranging gives the result.

## Fidelity

This formalizes equation (3.19) in Gomes, Pimentel, and Voskanyan (2016), Section 3.3 (Lemma 3.10 and proof of Theorem 3.11), printed pp. 25–26, which combines Bochner's identity with the stationary Hamilton–Jacobi equation (3.16). In the source, $u, V \in C^\infty(\mathbb{T}^d)$ are smooth periodic functions on the flat torus; here the identity is stated pointwise on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for any $d \in \mathbb{N}$, assuming only `ContDiffAt ℝ 3 u x`, `HasGradientAt V dV x`, and the PDE on a neighborhood `𝓝 x`. This local formulation applies directly on $\mathbb{R}^d$, open domains, and periodic lifts.

Vacuity check: `ContDiffAt ℝ 3 u x` ensures $u$ is $C^3$ on a neighborhood of $x$, so $\Delta u$ and $\nabla u$ in the local PDE hypothesis `hhj` are genuine near $x$, and at $x$ the derivatives `Δ v x`, `gradient v x`, `gradient u x`, and `fderiv ℝ (fderiv ℝ u) x` are all genuine. `HasGradientAt V dV x` guarantees that $V$ is differentiable at $x$ with genuine gradient $dV$. Division is only by the constant $2$, there are no integrals, and the hypotheses are satisfiable (for instance, for any smooth $u$ by setting $V := \overline{H} + \Delta u - \frac{1}{2}\lVert \nabla u \rVert^2$). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.BochnerIdentity`

**Lean:** `PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

```lean
PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj {d : ℕ} {u V : EuclideanSpace ℝ (Fin d) → ℝ}
  {x dV : EuclideanSpace ℝ (Fin d)} {Hbar : ℝ} (hu : ContDiffAt ℝ 3 u x) (hV : HasGradientAt V dV x)
  (hhj :
    ∀ᶠ (y : EuclideanSpace ℝ (Fin d)) in nhds x,
      -Laplacian.laplacian u y + ‖gradient u y‖ ^ 2 / 2 + V y = Hbar) :
  -Laplacian.laplacian (fun y => ‖gradient u y‖ ^ 2) x +
          2 *
            ∑ i,
              ∑ j,
                ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single i 1))
                    (EuclideanSpace.single j 1) ^
                  2 +
        inner ℝ (gradient u x) (gradient (fun y => ‖gradient u y‖ ^ 2) x) +
      2 * inner ℝ (gradient u x) dV =
    0
```

**Proof record:** [[Bernstein-Identity-Stationary-HJ.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
