---
type: "definition"
title: "Euclidean spatial Laplacian"
summary: "Sum of iterated coordinate partial derivatives, each taken as 0 where it does not exist; the classical Laplacian on C² functions."
tags: ["mfg", "uniqueness", "calculus"]
aliases: []
lean: ["MFG.Uniqueness.spatialLaplacian"]
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number and let $u : \mathbb{R}^d \to \mathbb{R}$ be an arbitrary function, where $\mathbb{R}^d$ carries its Euclidean structure. For a function $f : \mathbb{R}^d \to \mathbb{R}$ and $i \in \{1, \dots, d\}$, write $\partial_i f(y)$ for the derivative of $f$ at $y$ applied to the $i$-th standard basis vector $e_i$ when $f$ is (Fréchet) differentiable at $y$, and set $\partial_i f(y) := 0$ when $f$ is not differentiable at $y$; this is the [[Smooth-Periodic-Function|coordinate partial derivative]]. The totalized spatial Laplacian of $u$ at $x \in \mathbb{R}^d$ is
$$
\Delta u(x) := \sum_{i=1}^d \partial_i \bigl(\partial_i u\bigr)(x),
$$
where the outer $\partial_i$ is applied to the whole function $y \mapsto \partial_i u(y)$, zero values included. When $d = 0$ the sum is empty and $\Delta u = 0$.

If $u$ is of class $C^2$ on $\mathbb{R}^d$, every derivative above exists in the classical sense and $\Delta u(x) = \sum_{i=1}^d \frac{\partial^2 u}{\partial x_i^2}(x) = \operatorname{tr} D^2 u(x)$, the classical Laplacian. For functions that are not $C^2$ the operator still returns a number, which need not be a classical Laplacian (see Behaviour).

## Why it matters

It supplies the second-order diffusion operator $-\nu \Delta$ appearing in the stationary and time-dependent Hamilton–Jacobi–Bellman and Fokker–Planck equations throughout the uniqueness chapter. Every theorem of the chapter that uses it assumes $u \in C^2$, where it is the classical Laplacian: for instance [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]] and [[Periodic-Cell-Laplacian-IBP-C2]].

## Behaviour

On $C^2$ functions the operator behaves classically. The chapter's Lean proofs establish, as private lemmas, that $\Delta(u_1 - u_2) = \Delta u_1 - \Delta u_2$ for $C^2$ functions, that $\Delta u$ is continuous when $u$ is $C^2$, and that $\Delta w(x_0) \le 0$ at a global maximum $x_0$ of a $C^2$ function $w$; the public results [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]] and [[Periodic-Cell-Laplacian-IBP-C2]] rest on these. There is no Lean example of the operator on a non-smooth function.

Vacuity check: the definition carries no hypothesis and is defined for every $u$ and $x$. Off $C^2$ its value is a convention, not a classical Laplacian. The $i$-th summand is $0$ when the function $\partial_i u$ is not differentiable at $x$, but non-differentiability of $u$ itself at $x$ does not make the summand vanish, and can give a nonzero value where no classical Laplacian exists. In dimension one let $u(t) = t^2$ for $t \neq 0$ and $u(0) = 1$. Then $u$ is discontinuous, hence not differentiable, at $0$, so $\partial_1 u(0) = 0$, while $\partial_1 u(t) = 2t$ for $t \ne 0$. The totalized first derivative is therefore $t \mapsto 2t$ on all of $\mathbb{R}$, and $\Delta u(0) = 2$, although $u$ has no classical first or second derivative at $0$. Theorems that use the operator must therefore assume $C^2$ regularity, as every theorem of this chapter does.

## Fidelity

Source: the Laplacian $\Delta$ in Gomes, Pimentel and Voskanyan (2016): Chapter 1, introduction, equations (1.1) and (1.3), printed p. 9 (§1.1 and §1.1.1 begin on p. 10), and Chapter 3, introduction, equations (3.1) and (3.2), printed p. 19. There $\Delta$ is the classical Laplacian, the trace of the Hessian, applied to solutions regular enough for it to exist; the book uses $\mathbb{R}^d$ or the torus $\mathbb{T}^d$, and on the torus $\Delta$ is the Euclidean Laplacian of the periodic lift.

Difference: the source defines $\Delta$ only where second derivatives exist, while this definition extends it to every function through the zero convention for missing derivatives stated above. The two agree on $C^2$ functions, and the Statement says so. The sign is the usual one (sum of the pure second derivatives, not its negative), and no time derivative enters.

In Lean, `spatialLaplacian u x` is `∑ i, partialDeriv i (partialDeriv i u) x`, and `partialDeriv i f y` is `fderiv ℝ f y (EuclideanSpace.single i 1)`. Mathlib's `fderiv` is $0$ where the function is not differentiable, which is the convention written into the Statement. Differentiability here is Fréchet differentiability: a function that has a classical partial derivative in the direction $e_i$ at a point, but is not differentiable there, also gets the value $0$. The definition is in `MFG.Spec.Uniqueness.Basic`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Uniqueness.spatialLaplacian`, in `MFG.Spec.Uniqueness.Basic`

```lean
MFG.Uniqueness.spatialLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
  (x : EuclideanSpace ℝ (Fin d)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
