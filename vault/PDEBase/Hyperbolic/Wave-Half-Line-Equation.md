---
type: "theorem"
title: "Wave equation for the half-line reflection formula"
summary: "Under g ∈ C²([0, ∞)), h ∈ C¹([0, ∞)), and g(0) = h(0) = g''(0⁺) = 0, the half-line reflection formula solves u_tt = u_xx on (0, ∞) × (0, ∞)."
tags: ["pde", "hyperbolic", "wave-equation"]
aliases: []
lean: ["PDEBase.Hyperbolic.waveHalfLine_wave"]
challenge: "Challenges.PDEBase.Hyperbolic.WaveHalfLine"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $g, h : \mathbb{R} \to \mathbb{R}$ satisfy $g \in C^2([0, \infty))$, $h \in C^1([0, \infty))$, $g(0) = 0$, $h(0) = 0$, and $g''(0^+) = 0$ (with derivatives within $[0, \infty)$). Then for every $x > 0$ and $t > 0$, the function $u$ given by the [[Wave-Half-Line-Formula|half-line reflection formula]] for $(g, h)$ satisfies
$$
u_{tt}(x, t) = u_{xx}(x, t).
$$

## Why it matters

This verifies that the reflection formula satisfies the one-dimensional wave equation classically throughout the open quadrant $(0, \infty) \times (0, \infty)$, including across the characteristic ray $x = t$.

## Proof idea

On the open quadrant $(0, \infty) \times (0, \infty)$, `waveHalfLine g h` agrees on a neighborhood of $(x, t)$ with d'Alembert's formula applied to the odd extensions $(\tilde{g}, \tilde{h}) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$, which solves the wave equation everywhere on $\mathbb{R} \times \mathbb{R}$.

## Fidelity

This formalizes Evans (2010), §2.4.1 ("A reflection method"), equation (9)$_1$, printed p. 69. As in [[Wave-Half-Line-Regularity]], the compatibility condition $g''(0^+) = 0$ is stated explicitly via `derivWithin`.

Vacuity check: the hypotheses are satisfiable (e.g., $g \equiv 0$, $h \equiv 0$, $x = 1$, $t = 1$). By [[Wave-Half-Line-Regularity]], $u$ is $C^2$ on $[0, \infty) \times [0, \infty)$, so at every interior point $(x, t)$ with $x > 0$ and $t > 0$, both iterated `deriv` terms are genuine two-sided second partial derivatives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.WaveHalfLine`

**Lean:** `PDEBase.Hyperbolic.waveHalfLine_wave`, in `PDEBase.Hyperbolic.WaveHalfLine`

```lean
PDEBase.Hyperbolic.waveHalfLine_wave {g h : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
  (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
  (hg''0 : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 = 0) {x t : ℝ} (hx : 0 < x)
  (ht : 0 < t) :
  deriv (fun s => deriv (fun r => PDEBase.Hyperbolic.waveHalfLine g h x r) s) t =
    deriv (fun y => deriv (fun z => PDEBase.Hyperbolic.waveHalfLine g h z t) y) x
```

**Proof record:** [[Wave-Half-Line-Equation.proof]]

## Lean dependencies

- [[Wave-Half-Line-Formula]]
<!-- generated:end -->
