---
type: "theorem"
title: "Regularity of the 1D wave Duhamel formula"
summary: "If f ∈ C¹(ℝ × [0, ∞)), then Duhamel's formula for the 1D wave equation defines a C² function on ℝ × [0, ∞)."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel", "regularity"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel_contDiffOn"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be such that $(y, s) \mapsto f(y, s)$ belongs to $C^1(\mathbb{R} \times [0, \infty))$. Then $(x, t) \mapsto u(x, t)$, where $u$ is given by [[Wave-Duhamel-Formula-1D|Duhamel's formula for the one-dimensional wave equation]], belongs to $C^2(\mathbb{R} \times [0, \infty))$.

## Why it matters

This establishes the $n = 1$ classical regularity part of Duhamel's principle for the wave equation, guaranteeing that all first and second partial derivatives exist continuously up to $t = 0$ and supporting [[Wave-Duhamel-Equation-1D]], [[Wave-Duhamel-Initial-Value-1D]], and [[Wave-Duhamel-Initial-Velocity-1D]].

## Proof idea

Differentiate the inner integral using the fundamental theorem of calculus to express the first partial derivatives $u_x(x, t) = \frac{1}{2} \int_0^t (f(x + (t - s), s) - f(x - (t - s), s))\,ds$ and $u_t(x, t) = \frac{1}{2} \int_0^t (f(x + (t - s), s) + f(x - (t - s), s))\,ds$. Because $f \in C^1(\mathbb{R} \times [0, \infty))$, Leibniz differentiation under the integral sign shows that both $u_x$ and $u_t$ are $C^1$ on $\mathbb{R} \times [0, \infty)$, yielding $u \in C^2(\mathbb{R} \times [0, \infty))$.

## Fidelity

This formalizes the $n = 1$ specialization of Evans (2010), §2.4.2, Theorem 4 (i) and Example (i), printed p. 81. Evans's Theorem 4 states $f \in C^{\lfloor n/2 \rfloor + 1}(\mathbb{R}^n \times [0, \infty))$ for $n \ge 2$ and works out $n = 1$ in Example (i); here $\lfloor 1/2 \rfloor + 1 = 1$, so $f \in C^1(\mathbb{R} \times [0, \infty))$ is the exact $n = 1$ hypothesis.

Vacuity check: the hypothesis is satisfiable (e.g., $f \equiv 0$). No `deriv` or division appears in the statement, and [[Wave-Duhamel-Integrable-1D]] ensures the integrals inside [[Wave-Duhamel-Formula-1D]] are genuine.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveDuhamel`

**Lean:** `PDEBase.Hyperbolic.waveDuhamel_contDiffOn`, in `PDEBase.Hyperbolic.WaveDuhamel`

```lean
PDEBase.Hyperbolic.waveDuhamel_contDiffOn {f : ℝ → ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) :
  ContDiffOn ℝ 2 (fun p => PDEBase.Hyperbolic.waveDuhamel f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)
```

**Proof record:** [[Wave-Duhamel-Regularity-1D.proof]]

## Lean dependencies

- [[Wave-Duhamel-Formula-1D]]
<!-- generated:end -->
