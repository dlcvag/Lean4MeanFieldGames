---
type: "theorem"
title: "Holomorphic functions with unimodal boundary real part have no critical points"
summary: "If f is holomorphic on the unit disc and Re f extends continuously to the closed disc with unimodal boundary values, then f' never vanishes in the disc."
tags: ["pde", "elliptic", "harmonic-functions", "complex-analysis", "project-lemma"]
aliases: []
lean: ["PDEBase.Elliptic.holomorphic_unimodal_deriv_ne_zero"]
challenge: "Challenges.PDEBase.Elliptic.HarmonicUnimodalNoCriticalPoints"
task: "HARMONIC-UNIMODAL-NO-CRITICAL-POINTS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $\mathbb{D} = \{ z \in \mathbb{C} : |z| < 1 \}$, let $f : \mathbb{C} \to \mathbb{C}$ be complex differentiable at every point of $\mathbb{D}$, and let $u : \mathbb{C} \to \mathbb{R}$ be continuous on the closed disc $\overline{\mathbb{D}}$ with $u(z) = \operatorname{Re} f(z)$ for every $z \in \mathbb{D}$. Suppose $u$ is unimodal on the unit circle $\partial\mathbb{D}$ ([[Unimodal-Function-On-Circle]]). Then $f'(z_0) \ne 0$ for every $z_0 \in \mathbb{D}$.

Equivalently, the harmonic extension $u$ of unimodal boundary data has no critical point in the disc.

## Why it matters

It is a Kneser–Radó–Choquet type statement: the harmonic extension of boundary data that rises and falls once along the circle is a local diffeomorphism-like map with no critical points. In the planar setting a harmonic function is the real part of a holomorphic function, and $\nabla u = 0$ exactly where $f' = 0$.

## Proof idea

At $z_0 = 0$, the Cauchy–Fourier formula gives $\operatorname{Re}(\pi e^{i\varphi} f'(0)) = \int_0^{2\pi} (u(e^{i\theta}) - c)\cos(\theta - \varphi)\, d\theta$ for every constant $c$ and angle $\varphi$. Choosing $c$ so that the superlevel and sublevel sets of $u$ on the circle have equal length, and $\varphi$ from the preconnected (arc) structure of those sets, makes the integrand of one sign and not identically zero, so $f'(0) \ne 0$. For general $z_0$, compose with a Möbius automorphism of the disc sending $0$ to $z_0$; unimodality is preserved under the induced homeomorphism of the circle.

## Fidelity

No printed source states it in this form; a Kneser–Radó–Choquet type result, ported from a private formalization. The Lean statement takes $f$ (with complex differentiability on the open disc, `DifferentiableOn ℂ f (ball 0 1)`) and $u$ as functions on all of $\mathbb{C}$ with the relations imposed only on the disc and closed disc, so nothing outside is assumed. The harmonic-function corollary through a harmonic conjugate is not stated. The hypotheses are satisfiable, for example $f(z) = z$, $u = \operatorname{Re} z$ with $x \mapsto x_1$ unimodal on the circle.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.HarmonicUnimodalNoCriticalPoints`

**Lean:** `PDEBase.Elliptic.holomorphic_unimodal_deriv_ne_zero`, in `PDEBase.Elliptic.HarmonicUnimodalNoCriticalPoints`

```lean
PDEBase.Elliptic.holomorphic_unimodal_deriv_ne_zero {f : ℂ → ℂ} {u : ℂ → ℝ}
  (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hu_cont : ContinuousOn u (Metric.closedBall 0 1))
  (hu_re : ∀ z ∈ Metric.ball 0 1, u z = (f z).re)
  (hu_uni : PDEBase.Elliptic.IsUnimodalOn u (Metric.sphere 0 1)) {z₀ : ℂ}
  (hz₀ : z₀ ∈ Metric.ball 0 1) : deriv f z₀ ≠ 0
```

**Proof record:** [[Harmonic-Unimodal-No-Critical-Points.proof]]

## Lean dependencies

- [[Unimodal-Function-On-Circle]]
<!-- generated:end -->
