---
type: "definition"
title: "Duhamel's formula for the heat equation"
summary: "The space-time integral of a forcing term against the fundamental solution of the heat equation."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatDuhamel"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$. **Duhamel's formula** defines the function $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ by
$$
u(x, t) = \int_0^t \left(\int_{\mathbb{R}^n} \Phi(x - y, t - s)\, f(y, s)\, dy\right) ds,
$$
where $\Phi(z, \tau) = (4\pi \tau)^{-n/2} \exp(-\lvert z \rvert^2 / (4\tau))$ is the fundamental solution of the heat equation, the inner integral is taken with respect to Lebesgue measure on $\mathbb{R}^n$, and the outer integral is the interval integral from $0$ to $t$.

The source uses this formula for $t>0$ and for $f$ such that the integrals converge. Here each integral is Lebesgue's when its integrand is integrable, and is $0$ by Lean's convention when it is not. Where $t-s\le0$ the kernel has no meaning in the source, and its value follows Lean's conventions for real powers and division by $0$.

## Why it matters

It constructs the classical solution of the nonhomogeneous heat equation $u_t - \Delta u = f$ with zero initial data in [[Heat-Duhamel-Nonhomogeneous-Problem]].

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd edition, §2.3.1, formula (13), printed p. 50. Evans writes the formula for $x \in \mathbb{R}^n$ and $t > 0$ (implicitly $n \ge 1$), whereas Lean defines `PDEBase.Parabolic.heatDuhamel` as a total curried function for every $n \in \mathbb{N}$, $x \in \mathbb{R}^n$, and $t \in \mathbb{R}$, using Mathlib's `intervalIntegral` over $0..t$ of the spatial Bochner integral. Where an inner or outer integrand fails to be integrable, Mathlib's integrals return `0`; at the single endpoint $s = t$, $\{t\}$ has Lebesgue measure zero in $[0, t]$ and does not affect the outer integral. Theorems using `heatDuhamel` restrict to $t > 0$ and explicitly prove both inner and outer integrability.

`PDEBase.Parabolic.heatDuhamel` currently lives in `lean/PDEBase/Parabolic/HeatDuhamel.lean` (outside `Spec/` and `Interface/`), and `PDEBase.Parabolic.heatKernel` lives in `lean/PDEBase/Parabolic/HeatKernel.lean` (outside `Spec/` and `Interface/`, with no vault note yet).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.heatDuhamel`, in `PDEBase.Spec.Parabolic.Heat`

```lean
PDEBase.Parabolic.heatDuhamel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
  (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
