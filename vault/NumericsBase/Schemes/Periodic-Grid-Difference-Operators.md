---
type: "definition"
title: "Forward and backward differences, inner product and spectral gap on the periodic grid with mesh 1/N"
summary: "On the periodic grid Z/N with mesh 1/N, the forward and backward differences, the discrete L2 inner product and the discrete spectral gap 4N^2 sin^2(pi/N)."
tags: ["numerics", "finite-differences", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicForwardDiff", "NumericsBase.Schemes.periodicBackwardDiff", "NumericsBase.Schemes.periodicGridInner", "NumericsBase.Schemes.periodicGridGap"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $N\ge1$ and let the grid be $\mathbb Z/N$ with mesh $h=1/N$, so grid functions $y,z:\mathbb Z/N\to\mathbb R$ are indexed periodically. The **forward and backward differences** are
$$(D_+y)_i=N\,(y_{i+1}-y_i),\qquad (D_-y)_i=N\,(y_i-y_{i-1}),$$
the **discrete $L^2$ inner product** is $\langle y,z\rangle_h=h\sum_{i\in\mathbb Z/N}y_iz_i$, with $\|y\|_h^2=\langle y,y\rangle_h$, and the **discrete spectral gap** is
$$\lambda_{1,N}=4N^2\sin^2\!\Big(\frac{\pi}{N}\Big).$$

**The intended regime.** The grid has $N\ge1$ points and the mesh is $1/N$. The inner product is a sum over a nonempty finite set only for $N\ge1$ (the type for $N=0$ is the integers, and the Lean definition requires that $N$ is nonzero). The differences and the gap are defined for every $N$ in Lean, with the convention that a quotient by $0$ is $0$, so $\lambda_{1,0}=0$; these values are not finite differences and are outside the intended regime.

## Why it matters

These are the operators of the summation-by-parts calculus and of the discrete Poincaré inequality, see [[Periodic-Grid-Summation-By-Parts]] and [[Periodic-Grid-Discrete-Poincare]]. The second difference $D_-D_+$ is the three-point Laplacian with mesh $1/N$, that of [[Periodic-Fokker-Planck-Scheme]].

## Fidelity

No printed source states this in this form: it is the standard finite-difference calculus on a periodic grid, a project definition. The forward and backward differences are the usual ones with mesh $h=1/N$, the weight $h$ in the inner product makes $\|y\|_h$ a discretization of the $L^2$ norm on the unit circle, and for $N\ge2$, $\lambda_{1,N}$ is the smallest nonzero eigenvalue of $-D_-D_+$, attained by the Fourier mode $e^{2\pi i j/N}$, as [[Periodic-Grid-Discrete-Poincare]] shows. At $N=1$ there is one grid point, $D_+y=D_-y=0$ for every $y$, so $-D_-D_+$ is the zero $1\times1$ matrix and has no nonzero eigenvalue; the formula gives $\lambda_{1,1}=4\sin^2\pi=0$, which carries no spectral meaning there. This is why the Poincaré inequality and the bounds on the gap assume $N\ge2$. The Lean definitions fix the mesh as $1/N$ and take $N$ as an argument, not a mesh $h$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.periodicForwardDiff`, in `NumericsBase.Spec.Schemes.PeriodicGridDifference`

```lean
NumericsBase.Schemes.periodicForwardDiff (N : ℕ) (y : ZMod N → ℝ) (i : ZMod N) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
