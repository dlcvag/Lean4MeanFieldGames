---
type: "theorem"
title: "Zero initial displacement for the 1D wave Duhamel formula"
summary: "If f ∈ C¹(ℝ × [0, ∞)), then for every x₀ ∈ ℝ, Duhamel's formula satisfies u(x₀, 0) = 0 and lim_{(x, t) → (x₀, 0), t > 0} u(x, t) = 0."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel_tendsto"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be such that $(y, s) \mapsto f(y, s)$ belongs to $C^1(\mathbb{R} \times [0, \infty))$. Then for every $x_0 \in \mathbb{R}$, the function $u$ given by [[Wave-Duhamel-Formula-1D|Duhamel's formula for the one-dimensional wave equation]] satisfies
$$
u(x_0, 0) = 0
\qquad \text{and} \qquad
\lim_{\substack{(x, t) \to (x_0, 0) \\ t > 0}} u(x, t) = 0.
$$

## Why it matters

This verifies the zero initial displacement condition for the forced component of the 1D wave Cauchy problem, so adding it to d'Alembert's solution preserves the prescribed initial displacement $g$.

## Proof idea

At $t = 0$, the outer integral $\int_0^0 \cdots \,ds$ vanishes identically, giving $u(x_0, 0) = 0$. Continuity of $u$ on $\mathbb{R} \times [0, \infty)$ from [[Wave-Duhamel-Regularity-1D]] then yields the upper-half-plane limit as $(x, t) \to (x_0, 0)$ with $t > 0$.

## Fidelity

This formalizes the first limit of Evans (2010), §2.4.2, Theorem 4 (iii) specialized to $n = 1$ (Example (i)), printed p. 81, asserting both pointwise vanishing at $(x_0, 0)$ and the upper-half-plane limit.

Vacuity check: the hypotheses are satisfiable (e.g., $f \equiv 0$, $x_0 = 0$). Because $(x_0, 0)$ lies in the closure of $\mathbb{R} \times (0, \infty)$, the restricted neighborhood filter is nontrivial and the `Tendsto` conclusion is non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveDuhamel`

**Lean:** `PDEBase.Hyperbolic.waveDuhamel_tendsto`, in `PDEBase.Hyperbolic.WaveDuhamel`

```lean
PDEBase.Hyperbolic.waveDuhamel_tendsto {f : ℝ → ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) (x₀ : ℝ) :
  PDEBase.Hyperbolic.waveDuhamel f x₀ 0 = 0 ∧
    Filter.Tendsto (fun p => PDEBase.Hyperbolic.waveDuhamel f p.1 p.2)
      (nhdsWithin (x₀, 0) {p | 0 < p.2}) (nhds 0)
```

**Proof record:** [[Wave-Duhamel-Initial-Value-1D.proof]]

## Lean dependencies

- [[Wave-Duhamel-Formula-1D]]
<!-- generated:end -->
