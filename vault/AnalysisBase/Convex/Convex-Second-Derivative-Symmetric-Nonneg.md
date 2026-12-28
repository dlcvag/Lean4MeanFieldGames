---
type: "theorem"
title: "Symmetry and positive semidefiniteness of the Hessian of a $C^2$ convex function"
summary: "At every point of $\\mathbb{R}^n$, the second Fréchet derivative of a $C^2$ convex function is symmetric and positive semidefinite."
tags: ["analysis", "convexity", "differentiability", "hessian"]
aliases: []
lean: ["AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn"]
challenge: "Challenges.AnalysisBase.Convex.ConvexGradientBound"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $f : \mathbb{R}^n \to \mathbb{R}$ be convex and $C^2$ on $\mathbb{R}^n$, and let $x \in \mathbb{R}^n$. Then the second Fréchet derivative $D^2 f(x)$ satisfies:

1. $D^2 f(x)(v, w) = D^2 f(x)(w, v)$ for all $v, w \in \mathbb{R}^n$;
2. $D^2 f(x)(v, v) \ge 0$ for all $v \in \mathbb{R}^n$.

## Why it matters

Establishes the classical second-order convexity condition $D^2 f(x) \succeq 0$ for smooth convex functions on $\mathbb{R}^n$, used for mollified convex approximations and elliptic/Hamilton–Jacobi PDEs.

## Proof idea

Symmetry follows directly from Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`). For positive semidefiniteness, restrict $f$ to the line $g(t) = f(x + t v)$; convexity of $g$ implies monotonicity of $g'(t) = Df(x + t v)(v)$, and differentiating at $t = 0$ gives $g''(0) = D^2 f(x)(v, v) \ge 0$.

## Fidelity

This is Evans and Gariepy (2015), Chapter 6, Section 6.3, Theorem 6.7(iii), printed p. 267 (proof Step 8, p. 270). Under `ContDiff ℝ 2 f`, `fderiv ℝ (fderiv ℝ f) x` is the genuine continuous bilinear Hessian form at every $x \in \mathbb{R}^n$.

Vacuity check: `ContDiff ℝ 2 f` guarantees genuine twice Fréchet differentiability everywhere; satisfied by quadratic forms such as $f(x) = \Vert x \Vert^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConvexGradientBound`

**Lean:** `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn`, in `AnalysisBase.Convex.ConvexGradientBound`

```lean
AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ConvexOn ℝ Set.univ f) (hsmooth : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
  (∀ (v w : EuclideanSpace ℝ (Fin n)),
      ((fderiv ℝ (fderiv ℝ f) x) v) w = ((fderiv ℝ (fderiv ℝ f) x) w) v) ∧
    ∀ (v : EuclideanSpace ℝ (Fin n)), 0 ≤ ((fderiv ℝ (fderiv ℝ f) x) v) v
```

**Proof record:** [[Convex-Second-Derivative-Symmetric-Nonneg.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
