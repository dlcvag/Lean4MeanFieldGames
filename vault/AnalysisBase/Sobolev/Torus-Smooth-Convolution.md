---
type: "theorem"
title: "Smoothness of torus convolution with a smooth periodic kernel"
summary: "Convolving an Lp class on the torus with a smooth periodic kernel gives a function whose Euclidean lift is globally smooth."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusDensity.contDiff_convolution_lift"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDensity"
task: "TORUS-SMOOTH-CONVOLUTION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$, $\varphi$ a [[Smooth-Periodic-Function|smooth periodic
function]] and $u\in L^p(\mathbb T^d)$. Then
$$
x\mapsto(\varphi*u)(q(x)),\qquad x\in\mathbb R^d,
$$
is $C^\infty$ on $\mathbb R^d$, where $q:\mathbb R^d\to\mathbb T^d$ is the quotient map and the
convolution uses [[Torus-Measure|normalized Haar measure]].

## Why it matters

This is how an $L^p$ class is turned into smooth periodic data, as needed for density
of smooth functions in torus Sobolev spaces.

## Proof idea

Write the convolution as an integral of $u\circ q$ over the unit cell against the
translated kernel, with a fixed smooth cutoff. The kernel and all its derivatives are bounded,
so one can differentiate under the integral sign to every order. No global integrability of
the periodic lift of $u$ is needed.

## Fidelity

Periodic smoothing analogue of Brezis, Proposition 4.20, p. 107. Smoothness includes
$p=\infty$ and needs no continuity of $u$.

The proposal groups this with
`AnalysisBase.Sobolev.TorusDensity.torusAverage_ae_eq_smoothConvolution`. That statement is
not given here, because its signature uses `AnalysisBase.Domains.torusAverage` and
`AnalysisBase.Sobolev.TorusDensity.smoothConvolution`, neither of which is in a `Spec/`
module.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDensity`

**Lean:** `AnalysisBase.Sobolev.TorusDensity.contDiff_convolution_lift`, in `AnalysisBase.Sobolev.TorusDensity`

```lean
AnalysisBase.Sobolev.TorusDensity.contDiff_convolution_lift {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (φ : AnalysisBase.Domains.SmoothPeriodic d)
  (u : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))) :
  ContDiff ℝ ↑⊤ fun x =>
    MeasureTheory.convolution φ.toTorus (↑↑u) (ContinuousLinearMap.lsmul ℝ ℝ)
      (AnalysisBase.Domains.torusMeasure d) (AnalysisBase.Domains.torusQuotient d x)
```

**Proof record:** [[Torus-Smooth-Convolution.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
