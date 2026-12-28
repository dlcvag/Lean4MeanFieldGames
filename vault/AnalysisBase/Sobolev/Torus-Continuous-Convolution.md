---
type: "theorem"
title: "Continuity of torus convolution with a continuous kernel"
summary: "Convolving an Lp class on the torus with a continuous kernel gives a convolution that exists everywhere and is continuous."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusDensity.continuous_convolution"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusDensity"
task: "TORUS-CONTINUOUS-CONVOLUTION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$, $\kappa:\mathbb T^d\to\mathbb R$ continuous, and
$u\in L^p(\mathbb T^d)$. Then the convolution with respect to [[Torus-Measure|normalized Haar measure]]
$$
(\kappa*u)(x)=\int_{\mathbb T^d}\kappa(a)\,u(x-a)\,d\mu_d(a)
$$
exists at every point $x$, and $\kappa*u$ is continuous.

## Why it matters

Convolution with continuous kernels gives continuous representatives, the first step
towards smooth approximation; see [[Torus-Smooth-Convolution]].

## Proof idea

A continuous kernel on the compact torus has compact support, and $u$ is locally
integrable. Mathlib's continuity theorem for convolution with a compactly supported continuous
kernel applies.

## Fidelity

Compact-torus counterpart of Brezis, Proposition 4.19, pp. 106–107, where the kernel is
continuous with compact support and the input locally integrable. The existence conjunct
ensures the convolution is a genuine integral at every point.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDensity`

**Lean:** `AnalysisBase.Sobolev.TorusDensity.continuous_convolution`, in `AnalysisBase.Sobolev.TorusDensity`

```lean
AnalysisBase.Sobolev.TorusDensity.continuous_convolution {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
  (u : ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Domains.torusMeasure d))) :
  MeasureTheory.ConvolutionExists κ (↑↑u) (ContinuousLinearMap.lsmul ℝ ℝ)
      (AnalysisBase.Domains.torusMeasure d) ∧
    Continuous
      (MeasureTheory.convolution κ (↑↑u) (ContinuousLinearMap.lsmul ℝ ℝ)
        (AnalysisBase.Domains.torusMeasure d))
```

**Proof record:** [[Torus-Continuous-Convolution.proof]]

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
