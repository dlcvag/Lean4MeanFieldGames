---
type: "theorem"
title: "Nonhomogeneous 1D wave equation for Duhamel's formula"
summary: "If f ∈ C¹(ℝ × [0, ∞)), then Duhamel's formula solves u_tt(x, t) - u_xx(x, t) = f(x, t) for all x ∈ ℝ and t > 0."
tags: ["pde", "hyperbolic", "wave-equation", "duhamel"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveDuhamel_wave"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be such that $(y, s) \mapsto f(y, s)$ belongs to $C^1(\mathbb{R} \times [0, \infty))$. Then for every $x \in \mathbb{R}$ and every $t > 0$, the function $u$ given by [[Wave-Duhamel-Formula-1D|Duhamel's formula for the one-dimensional wave equation]] satisfies
$$
u_{tt}(x, t) - u_{xx}(x, t) = f(x, t).
$$

## Why it matters

This verifies that Duhamel's formula classically solves the forced one-dimensional wave equation on $\mathbb{R} \times (0, \infty)$.

## Proof idea

Differentiating the explicit first partials $u_t(x, t) = \frac{1}{2} \int_0^t (f(x + (t - s), s) + f(x - (t - s), s))\,ds$ in $t$ and $u_x(x, t) = \frac{1}{2} \int_0^t (f(x + (t - s), s) - f(x - (t - s), s))\,ds$ in $x$ yields
$$
u_{tt}(x, t) = f(x, t) + \frac{1}{2} \int_0^t \bigl(f_x(x + (t - s), s) - f_x(x - (t - s), s)\bigr)\,ds
$$
and
$$
u_{xx}(x, t) = \frac{1}{2} \int_0^t \bigl(f_x(x + (t - s), s) - f_x(x - (t - s), s)\bigr)\,ds,
$$
whose difference is $f(x, t)$.

## Fidelity

This formalizes the $n = 1$ specialization of Evans (2010), §2.4.2, Theorem 4 (ii) and Example (i), printed p. 81.

Vacuity check: the hypotheses are satisfiable (e.g., $f \equiv 0$, $x = 0$, $t = 1$). By [[Wave-Duhamel-Regularity-1D]], $u \in C^2(\mathbb{R} \times [0, \infty))$, so at every interior point $(x, t)$ with $t > 0$ both iterated `deriv` terms are genuine two-sided second partial derivatives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveDuhamel`

**Lean:** `PDEBase.Hyperbolic.waveDuhamel_wave`, in `PDEBase.Hyperbolic.WaveDuhamel`

```lean
PDEBase.Hyperbolic.waveDuhamel_wave {f : ℝ → ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
  deriv (fun s => deriv (fun r => PDEBase.Hyperbolic.waveDuhamel f x r) s) t -
      deriv (fun y => deriv (fun z => PDEBase.Hyperbolic.waveDuhamel f z t) y) x =
    f x t
```

**Proof record:** [[Wave-Duhamel-Equation-1D.proof]]

## Lean dependencies

- [[Wave-Duhamel-Formula-1D]]
<!-- generated:end -->
