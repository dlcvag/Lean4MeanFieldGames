---
type: "theorem"
title: "Solution of the homogeneous Cauchy problem for the heat equation"
summary: "Convolving bounded continuous initial data with the heat kernel yields a smooth solution of the heat equation attaining the initial values."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatCauchy_integrable", "PDEBase.Parabolic.heatCauchy_contDiffOn", "PDEBase.Parabolic.heatCauchy_heat_eq", "PDEBase.Parabolic.heatCauchy_tendsto", "PDEBase.Parabolic.heatCauchy_initial_value_problem"]
challenge: "Challenges.PDEBase.Parabolic.HeatCauchy"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ and let $g : \mathbb{R}^n \to \mathbb{R}$ be continuous and essentially bounded with respect to Lebesgue measure ($g \in C(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$). Let $u$ be the [[Heat-Cauchy-Convolution|heat-kernel convolution]] of $g$,
$$
u(x, t) = \int_{\mathbb{R}^n} \Phi(x - y, t)\, g(y)\, dy,
$$
where $\Phi(z, t) = (4\pi t)^{-n/2} \exp(-\lvert z \rvert^2 / (4t))$. Then all of the following hold:
- For every $x \in \mathbb{R}^n$ and every $t > 0$, the integrand $y \mapsto \Phi(x - y, t)\, g(y)$ is Lebesgue integrable on $\mathbb{R}^n$.
- The function $u$ belongs to $C^\infty(\mathbb{R}^n \times (0, \infty))$.
- For every $x \in \mathbb{R}^n$ and every $t > 0$, $u$ solves the homogeneous heat equation $\frac{\partial u}{\partial t}(x, t) - \sum_{i=1}^n \frac{\partial^2 u}{\partial x_i^2}(x, t) = 0$.
- For every $x^0 \in \mathbb{R}^n$, $\lim_{(x, t) \to (x^0, 0),\, t > 0} u(x, t) = g(x^0)$.

The convolution is with the [[Heat-Kernel|heat kernel]].

## Why it matters

This is the fundamental existence and smoothing theorem for the homogeneous heat equation on $\mathbb{R}^n$: bounded continuous initial data immediately becomes $C^\infty$ for $t > 0$ and satisfies the PDE classically while recovering $g$ at $t = 0$.

## Proof idea

Continuity and $g \in L^\infty(\mathbb{R}^n)$ give a global pointwise bound $\lvert g(y) \rvert \le M$ because nonempty open sets in $\mathbb{R}^n$ have positive Lebesgue measure. On any time slab $0 < a \le t \le b$, iterated derivatives of $\Phi$ satisfy polynomial-times-Gaussian bounds, yielding locally uniform integrable dominators for all orders of differentiation under the integral sign. Induction on derivative order proves $u \in C^\infty(\mathbb{R}^n \times (0, \infty))$, and passing $\partial_t - \Delta$ under the integral sign reduces $u_t - \Delta u = 0$ to [[Heat-Kernel-Smoothness-And-PDE]]. For the initial limit at $(x^0, 0)$, use $\int \Phi = 1$ to write $u(x, t) - g(x^0) = \int \Phi(z, t)(g(x - z) - g(x^0))\,dz$ and split into a small ball around $0$ (controlled by continuity of $g$) and the exterior (controlled by Gaussian tail decay).

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd edition, §2.3.1, Theorem 1 (Solution of initial-value problem), printed p. 47 (proof pp. 47–49). The Lean formalization provides the four individual component theorems (`heatCauchy_integrable`, `heatCauchy_contDiffOn`, `heatCauchy_heat_eq`, `heatCauchy_tendsto`) together with their conjunction (`heatCauchy_initial_value_problem`). Differences from Evans: Lean states spatial integrability explicitly as an extra clause, and allows all $n \in \mathbb{N}$ including $n = 0$ (where $\mathbb{R}^0$ is a singleton and $u(x, t) = g(x)$ for $t > 0$).

Vacuity check: the hypothesis `(hg : Continuous g) (hgb : MemLp g ⊤ volume)` is equivalent to continuous and globally bounded, hence non-vacuous and faithful to $C(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$. Explicit integrability guarantees that `heatCauchy g x t` is never Mathlib's `∫ = 0` fallback for $t > 0$. Smoothness `ContDiffOn ℝ (⊤ : ℕ∞)` on the open set $\{p \mid 0 < p.2\}$ ensures that `deriv` and `fderiv ℝ (fderiv ℝ ...)` in `heatCauchy_heat_eq` are genuine classical partial derivatives, not `0` fallbacks. The within-neighborhood filter `𝓝[{p | 0 < p.2}] (x₀, 0)` is nontrivial because $(x^0, 0)$ lies in the closure of $\{p \mid 0 < p.2\}$, so the initial limit is non-vacuous.

The challenge `Challenges.PDEBase.Parabolic.HeatCauchy` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatCauchy`

**Lean:** `PDEBase.Parabolic.heatCauchy_integrable`, in `PDEBase.Parabolic.HeatCauchy`

```lean
PDEBase.Parabolic.heatCauchy_integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
  (hg : Continuous g) (hgb : MeasureTheory.MemLp g ⊤ MeasureTheory.volume)
  (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
  MeasureTheory.Integrable (fun y => PDEBase.Parabolic.heatKernel n (x - y) t * g y)
    MeasureTheory.volume
```

**Proof record:** [[Heat-Cauchy-Initial-Value-Problem.proof]]

## Lean dependencies

- [[Heat-Cauchy-Convolution]]
- [[Heat-Kernel]]
<!-- generated:end -->
