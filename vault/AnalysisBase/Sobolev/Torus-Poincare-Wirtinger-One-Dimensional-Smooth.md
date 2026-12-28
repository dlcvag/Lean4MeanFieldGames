---
type: "theorem"
title: "One-dimensional Poincaré–Wirtinger inequality for smooth periodic functions"
summary: "For a smooth one-periodic function and every 1 ≤ p ≤ ∞, the Lp norm of the function minus its mean is at most the Lp norm of its derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_one"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusPoincare"
task: "TORUS-POINCARE-WIRTINGER-ONE-DIMENSIONAL-SMOOTH"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $\varphi$ be a [[Smooth-Periodic-Function|smooth $1$-periodic function]] on
$\mathbb R$, viewed on $\mathbb T^1$ with [[Torus-Measure|normalized Haar measure]], and let
$\bar\varphi=\int_{\mathbb T^1}\varphi$. Then for every $1\le p\le\infty$,
$$
\|\varphi-\bar\varphi\|_{L^p(\mathbb T^1)}\le\|\varphi'\|_{L^p(\mathbb T^1)}.
$$

## Why it matters

This is the one-dimensional estimate behind the higher-dimensional
[[Torus-Smooth-Poincare-Power]].

## Proof idea

Transport to $(0,1]$. For each $x$, $\varphi(x)-\bar\varphi$ is an average of
$\varphi(x)-\varphi(y)$, which is bounded by $\int_0^1|\varphi'|$, so
$\|\varphi-\bar\varphi\|_\infty\le\|\varphi'\|_1$. On a probability space,
$\|\cdot\|_p\le\|\cdot\|_\infty$ and $\|\cdot\|_1\le\|\cdot\|_p$.

## Fidelity

Brezis, §8.6, Comment 1(i), p. 233, states $\|u-\bar u\|_\infty\le\|u'\|_1$ on a bounded
interval; on the unit interval exponent inclusion gives this inequality. The periodic
representation and the smooth-data restriction are project-specific. The result includes
$p=\infty$ but is not a theorem about arbitrary $W^{1,\infty}$ elements. Both norms are
extended `eLpNorm` values, which are finite here because the functions are bounded.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusPoincare`

**Lean:** `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_one`, in `AnalysisBase.Sobolev.TorusPoincare`

```lean
AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_one (φ : AnalysisBase.Domains.SmoothPeriodic 1)
  {p : ENNReal} (hp : 1 ≤ p) :
  MeasureTheory.eLpNorm
      (fun x =>
        φ.toTorus x -
          ∫ (y : UnitAddTorus (Fin 1)), φ.toTorus y ∂AnalysisBase.Domains.torusMeasure 1)
      p (AnalysisBase.Domains.torusMeasure 1) ≤
    MeasureTheory.eLpNorm (φ.derivToTorus 0) p (AnalysisBase.Domains.torusMeasure 1)
```

**Proof record:** [[Torus-Poincare-Wirtinger-One-Dimensional-Smooth.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
