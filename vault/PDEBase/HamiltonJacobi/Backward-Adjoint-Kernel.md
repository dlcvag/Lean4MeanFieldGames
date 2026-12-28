---
type: "definition"
title: "Backward adjoint kernel of the regularized Cauchy problem"
summary: "σ ≥ 0 solves -ε σ_t - div(D_pH(x, Dw) σ) = ε⁴ Δσ on the torus times (0, 1) with σ(·, 1) = δ_{x₀}, in space-time weak form: the book's eq:sig."
tags: ["pde", "hamilton-jacobi", "parabolic", "weak-kam", "adjoint-method"]
aliases: ["eq:sig of Tran", "fundamental solution of the adjoint equation"]
lean: ["PDEBase.HamiltonJacobi.IsBackwardAdjointKernel"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $\varepsilon \in \mathbb{R}$, $w : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ and $x_0 \in \mathbb{R}^n$. A function $\sigma : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ is a **backward adjoint kernel** for $H$, $\varepsilon$, $w$ and $x_0$ if

- $\sigma$ is continuous on $\mathbb{R}^n \times [0, 1)$;
- $x \mapsto \sigma(x, t)$ is $\mathbb{Z}^n$-periodic for every $t \in [0, 1)$, in the sense of [[Smooth-Periodic-Function]];
- $\sigma(x, t) \ge 0$ for every $x$ and every $t \in [0, 1)$;
- $\sigma$ is integrable on $(0,1]^n \times (0, 1)$, with $(0,1]^n$ the cell of [[Torus-Measure]];
- for every $C^2$ function $\varphi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ with $x \mapsto \varphi(x, t)$ periodic for every $t$,
$$
\int_0^1 \!\! \int_{(0,1]^n} \sigma \big( \varepsilon \varphi_t + D_pH(x, Dw) \cdot D\varphi - \varepsilon^4 \Delta\varphi \big)\,dx\,dt
= \varepsilon\, \varphi(x_0, 1) - \varepsilon \int_{(0,1]^n} \sigma(x, 0)\, \varphi(x, 0)\,dx ,
$$
where $D_pH(x, p)$ is the gradient of $p \mapsto H(x, p)$, $Dw$, $D\varphi$ and $\Delta\varphi$ are taken in $x$ at time $t$, and $\varphi_t$ is the time derivative.

The conditions make sense for every $H$, $\varepsilon$ and $w$, but they describe the book's kernel only when $\varepsilon > 0$, $H$ is differentiable in $p$ and $w(\cdot, t)$ is differentiable for $0 < t < 1$, as for $H$ the Hamiltonian of a periodic Tonelli Lagrangian and $w$ a [[Regularized-Cauchy-Solution]] with $\varepsilon > 0$, the only case the statements use. Outside it the predicate has no meaning of its own: for $\varepsilon = 0$ both sides lose the terms that carry the time derivative and the terminal value, and $\sigma = 0$ satisfies every condition although it has no terminal value $\delta_{x_0}$; where a gradient does not exist, it is Lean's value $0$.

## Why it matters

For $\varepsilon > 0$ and $H$, $w$ as above, the identity is the weak form of $-\varepsilon\sigma_t - \operatorname{div}(D_pH(x, Dw)\sigma) = \varepsilon^4 \Delta\sigma$ on $\mathbb{T}^n \times (0, 1)$ with terminal value $\sigma(\cdot, 1) = \delta_{x_0}$, the adjoint of the linearization of the [[Regularized-Cauchy-Solution]] equation at $w$. Its time averages, pushed forward by $x \mapsto (x, Dw(x, t))$, converge to Mather measures (Theorem 7.29), which gives the comparison Theorem 7.30. It has mass $1$ at each time ([[Backward-Adjoint-Kernel-Mass]]) and exists ([[Backward-Adjoint-Kernel-Existence]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the equation `eq:sig`, `chapter-weakkam.tex`, lines 1339–1350, where $\sigma^\varepsilon$ is called the fundamental solution of the backward equation.
2. Differences from the book:
   - The book states the equation in strong form with a Dirac terminal value. The definition uses the space-time weak form, which holds the terminal value in its right side, so $\sigma$ need not be defined at $t = 1$. Integrating the strong form against $\varphi$ by parts in $t$ and in $x$ over the torus gives the identity; the book's proof of Theorem 7.29 uses it with $\varphi$ independent of $t$ (lines 1395–1399).
   - Mass $1$ at each time is not part of the definition; it is Lemma 7.28 ([[Backward-Adjoint-Kernel-Mass]]). Positivity, which the book asserts, is in [[Backward-Adjoint-Kernel-Existence]]; the definition asks only $\sigma \ge 0$.
   - The test functions are $C^2$ in $(x, t)$ jointly, a class large enough to determine $\sigma$ and small enough that every term of the integrand is continuous on the cell times $[0, 1]$.
   - $D_pH$ is written as the gradient of $H$ in $p$ (the owner's decision 8 of 13 December 2026).
3. Integrals: $\sigma$ is asked to be integrable on the cell times $(0, 1)$; for $w$ a [[Regularized-Cauchy-Solution]] of the targets, $D_pH(x, Dw)$ is bounded there and the other factors are continuous on a compact set, so the double integral is a true integral and not Lean's value $0$. The right side involves $\sigma(\cdot, 0)$, continuous and periodic, so its integral is true too.
4. Satisfiable: for $H(x, p) = \lvert p\rvert^2$ and $w = 0$, the periodized heat kernel $\sigma(x, t) = \sum_{k \in \mathbb{Z}^n} \Gamma(x - x_0 - k, \varepsilon^3 (1 - t))$, with $\Gamma(y, s) = (4\pi s)^{-n/2} e^{-\lvert y\rvert^2/4s}$, is one; for the targets, [[Backward-Adjoint-Kernel-Existence]].
5. Misprints: row 71 of `paper_registry/misprints/Tran2021.md` (the proof of Lemma 7.28 writes $D_pH(x, w^\varepsilon, Dw^\varepsilon)$) concerns the use of this equation; the definition uses $D_pH(x, Dw)$, as `eq:sig` prints it.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsBackwardAdjointKernel`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.IsBackwardAdjointKernel {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
  (w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
  (σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
