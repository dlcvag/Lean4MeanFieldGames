---
type: "theorem"
title: "Gradient and Laplacian of the negative logarithm"
summary: "For a positive C^2 function w on Euclidean space, u = -log w has gradient -w^{-1} grad w and Laplacian -Delta w / w + ||grad u||^2."
tags: ["pde", "hamilton-jacobi", "hopf-cole"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.laplacian_neg_log"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfCole"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $w : \mathbb{R}^d \to \mathbb{R}$, and let $x \in \mathbb{R}^d$. Assume that $w(x) > 0$ and that $w$ is twice continuously differentiable at $x$. Set $u(y) := -\ln w(y)$. Then $u$ has gradient $-w(x)^{-1} \nabla w(x)$ at $x$, and its Laplacian at $x$ satisfies
$$
\Delta u(x) = -\frac{\Delta w(x)}{w(x)} + \lVert \nabla u(x) \rVert^2.
$$

## Why it matters

This spatial chain-rule identity is the algebraic core of the Hopf–Cole transformation: it turns the quadratic gradient nonlinearity $\lVert \nabla u \rVert^2$ into the second-order term of a linear operator on $w = e^{-u}$, and is used directly in [[Hopf-Cole-Pointwise-Equivalence]] and [[Hopf-Cole-Fokker-Planck-Equivalence]].

## Proof idea

Since $w$ is $C^2$ at $x$ and $w(x) > 0$, $w$ stays strictly positive on a neighborhood of $x$. The chain rule for $\ln$ gives $Du(y) = -w(y)^{-1} Dw(y)$ near $x$, which immediately gives the gradient of $u$ at $x$. Differentiating $y \mapsto -w(y)^{-1} Dw(y)$ at $x$ by the product rule yields $D^2 u(x) = -w(x)^{-1} D^2 w(x) + w(x)^{-2} Dw(x) \otimes Dw(x)$; taking the trace over the standard orthonormal basis produces $-\Delta w(x)/w(x) + \lVert \nabla u(x) \rVert^2$.

## Fidelity

This isolates the spatial chain-rule computation for the logarithmic Hopf–Cole transformation $u = -\ln w$ used in the proof of Theorem 5.14 in Gomes, Pimentel, and Voskanyan (2016), Section 5.5, printed p. 58. In the source, the computation is carried out inline for smooth positive solutions of the Fokker–Planck equation on $\mathbb{T}^d \times [0, T]$; here it is stated as a standalone pointwise identity on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for any $d \in \mathbb{N}$ under `0 < w x` and `ContDiffAt ℝ 2 w x`.

Vacuity check: `ContDiffAt ℝ 2 w x` and `0 < w x` imply $w > 0$ on a neighborhood of $x$, so `Real.log (w y)` is the genuine natural logarithm near $x$ and $y \mapsto -\ln w(y)$ is $C^2$ at $x$. Thus `gradient w x`, `gradient (fun y => -Real.log (w y)) x`, `Δ w x`, and `Δ (fun y => -Real.log (w y)) x` are all genuine derivatives, and division by $w(x)$ is non-vacuous since $w(x) > 0$. The first conjunct uses `HasGradientAt`, proving differentiability as well as the gradient formula. The hypotheses are satisfiable (e.g., $w \equiv 1$). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfCole`

**Lean:** `PDEBase.HamiltonJacobi.laplacian_neg_log`, in `PDEBase.HamiltonJacobi.HopfCole`

```lean
PDEBase.HamiltonJacobi.laplacian_neg_log {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
  {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < w x) (hw : ContDiffAt ℝ 2 w x) :
  HasGradientAt (fun y => -Real.log (w y)) (-(w x)⁻¹ • gradient w x) x ∧
    Laplacian.laplacian (fun y => -Real.log (w y)) x =
      -Laplacian.laplacian w x / w x + ‖gradient (fun y => -Real.log (w y)) x‖ ^ 2
```

**Proof record:** [[Laplacian-Neg-Log.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
