---
type: "theorem"
title: "Zero initial velocity for the 1D wave Duhamel formula"
summary: "If f ∈ C¹(ℝ × [0, ∞)), then for every x₀ ∈ ℝ, Duhamel's formula has right-hand time derivative 0 at t = 0 and lim_{(x, t) → (x₀, 0), t > 0} u_t(x, t) = 0."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be such that $(y, s) \mapsto f(y, s)$ belongs to $C^1(\mathbb{R} \times [0, \infty))$. Then for every $x_0 \in \mathbb{R}$, the function $u$ given by [[Wave-Duhamel-Formula-1D|Duhamel's formula for the one-dimensional wave equation]] has right-hand time derivative $0$ at $t = 0$ (within $[0, \infty)$) and satisfies
$$
\lim_{\substack{(x, t) \to (x_0, 0) \\ t > 0}} u_t(x, t) = 0.
$$

## Why it matters

This verifies the zero initial velocity condition for the forced component of the 1D wave Cauchy problem, completing the $n = 1$ verification of Duhamel's principle.

## Proof idea

From the explicit formula $u_t(x, t) = \frac{1}{2} \int_0^t (f(x + (t - s), s) + f(x - (t - s), s))\,ds$ valid on $\mathbb{R} \times [0, \infty)$, the right-hand time derivative of $r \mapsto u(x_0, r)$ at $r = 0$ is $0$, and continuity of $u_t$ on $\mathbb{R} \times [0, \infty)$ (from [[Wave-Duhamel-Regularity-1D]]) yields $\lim_{(x, t) \to (x_0, 0),\, t > 0} u_t(x, t) = 0$.

## Fidelity

This formalizes the second limit of Evans (2010), §2.4.2, Theorem 4 (iii) specialized to $n = 1$ (Example (i)), printed p. 81, using `HasDerivWithinAt ... (Ici 0) 0` at $t = 0$ alongside the upper-half-plane limit of `deriv`.

Vacuity check: the hypotheses are satisfiable (e.g., $f \equiv 0$, $x_0 = 0$). By [[Wave-Duhamel-Regularity-1D]], $r \mapsto u(p.1, r)$ is differentiable at $p.2$ for every $p$ with $p.2 > 0$, so `deriv (fun r => waveDuhamel f p.1 r) p.2` is a genuine classical derivative on the filter domain, and the filter is nontrivial.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveDuhamel`

**Lean:** `PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv`, in `PDEBase.Hyperbolic.WaveDuhamel`

```lean
PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv {f : ℝ → ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) (x₀ : ℝ) :
  HasDerivWithinAt (fun r => PDEBase.Hyperbolic.waveDuhamel f x₀ r) 0 (Set.Ici 0) 0 ∧
    Filter.Tendsto (fun p => deriv (fun r => PDEBase.Hyperbolic.waveDuhamel f p.1 r) p.2)
      (nhdsWithin (x₀, 0) {p | 0 < p.2}) (nhds 0)
```

**Proof record:** [[Wave-Duhamel-Initial-Velocity-1D.proof]]

## Lean dependencies

- [[Wave-Duhamel-Formula-1D]]
<!-- generated:end -->
