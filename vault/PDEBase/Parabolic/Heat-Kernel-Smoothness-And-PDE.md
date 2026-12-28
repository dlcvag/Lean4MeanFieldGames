---
type: "theorem"
title: "Smoothness, positivity, integrability, and heat equation for the fundamental solution"
summary: "On the upper half-space, the heat kernel is strictly positive, integrable in space, smooth, and solves the homogeneous heat equation."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatKernel_pos", "PDEBase.Parabolic.heatKernel_nonneg", "PDEBase.Parabolic.integrable_heatKernel", "PDEBase.Parabolic.heatKernel_contDiffOn", "PDEBase.Parabolic.heatKernel_heat_eq"]
challenge: "Challenges.PDEBase.Parabolic.HeatCauchy"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ and let $\Phi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ be the [[Heat-Kernel|fundamental solution of the heat equation]],
$$
\Phi(x, t) = (4\pi t)^{-n/2} \exp\!\left(-\frac{\lvert x \rvert^2}{4t}\right).
$$
Then all of the following hold:
- For every $x \in \mathbb{R}^n$ and every $t > 0$, $\Phi(x, t) > 0$ and $\Phi(x, t) \ge 0$.
- For every $t > 0$, the spatial slice $x \mapsto \Phi(x, t)$ is Lebesgue integrable on $\mathbb{R}^n$.
- The map $(x, t) \mapsto \Phi(x, t)$ belongs to $C^\infty(\mathbb{R}^n \times (0, \infty))$.
- For every $x \in \mathbb{R}^n$ and every $t > 0$, $\Phi$ solves the homogeneous heat equation $\frac{\partial \Phi}{\partial t}(x, t) - \sum_{i=1}^n \frac{\partial^2 \Phi}{\partial x_i^2}(x, t) = 0$.

## Why it matters

These basic properties of the heat kernel are the foundation for [[Heat-Cauchy-Initial-Value-Problem]] and [[Heat-Duhamel-Nonhomogeneous-Problem]], allowing differentiation under the integral sign and Gaussian tail estimates on the upper half-space.

## Proof idea

Positivity and nonnegativity follow immediately from positivity of powers of $4\pi t$ and the exponential. Spatial integrability is deduced from the unit-mass identity $\int_{\mathbb{R}^n} \Phi(x, t)\,dx = 1$, since a non-integrable function has Bochner integral $0$. Smoothness on $\mathbb{R}^n \times (0, \infty)$ follows from smoothness of real powers away from $0$, the squared Euclidean norm, division by $4t > 0$, and the exponential. Differentiating directly in $t$ and twice in $x_i$ yields
$$
\frac{\partial \Phi}{\partial t}(x, t) = \left(\frac{\lvert x \rvert^2}{4t^2} - \frac{n}{2t}\right)\Phi(x, t) = \sum_{i=1}^n \frac{\partial^2 \Phi}{\partial x_i^2}(x, t).
$$

## Fidelity

This corresponds to Evans, *Partial Differential Equations*, 2nd edition, §2.3.1, printed p. 46 (the verification of the fundamental solution preceding the Lemma and Theorem 1). Evans treats the dimension as $n \ge 1$ implicitly and defines $\Phi(x, t) = 0$ for $t \le 0$, whereas Lean's `PDEBase.Parabolic.heatKernel` is given by the single algebraic formula for all $n \in \mathbb{N}$ (including $n = 0$, where $\mathbb{R}^0$ is a one-point space, $\Phi(x, t) = 1$, and the empty Laplacian sum is $0$) and all $t \in \mathbb{R}$; every conclusion here restricts to $t > 0$. The unit-mass Lemma $\int_{\mathbb{R}^n} \Phi(x, t)\,dx = 1$ on p. 46 is proved separately in `PDEBase.Parabolic.HeatKernel` (`integral_heatKernel`), not in `HeatCauchy.lean`.

Vacuity check: for $t > 0$, $4\pi t > 0$ and $4t > 0$, so no division-by-zero or nonpositive-base `rpow` fallback occurs. Because `heatKernel_contDiffOn` proves $C^\infty$ regularity (`ContDiffOn ℝ (⊤ : ℕ∞)`, not real analyticity) on the open set $\{p \mid 0 < p.2\}$, the time derivative `deriv` and second spatial Fréchet derivatives `fderiv ℝ (fderiv ℝ ...)` in `heatKernel_heat_eq` are genuine classical derivatives rather than Mathlib's `0` fallback for non-differentiable functions.

The challenge `Challenges.PDEBase.Parabolic.HeatCauchy` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatCauchy`

**Lean:** `PDEBase.Parabolic.heatKernel_pos`, in `PDEBase.Parabolic.HeatCauchy`

```lean
PDEBase.Parabolic.heatKernel_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
  0 < PDEBase.Parabolic.heatKernel n x t
```

**Proof record:** [[Heat-Kernel-Smoothness-And-PDE.proof]]

## Lean dependencies

- [[Heat-Kernel]]
<!-- generated:end -->
