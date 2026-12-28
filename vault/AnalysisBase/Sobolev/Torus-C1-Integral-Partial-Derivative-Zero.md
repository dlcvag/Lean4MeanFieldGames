---
type: "theorem"
title: "Periodic derivatives integrate to zero over the cell"
summary: "The partial derivative of a C1 integer-periodic function on Euclidean space has zero integral over the unit cell."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderGreen"
task: "TORUS-C1-INTEGRAL-PARTIAL-DERIVATIVE-ZERO"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $f:\mathbb R^d\to\mathbb R$ be $C^1$ and
[[Smooth-Periodic-Function|$\mathbb Z^d$-periodic]], and let
$i\in\{1,\dots,d\}$, with $\partial_i$ the classical partial derivative and $(0,1]^d$ the
[[Torus-Measure|unit cell]]. Then
$$
\int_{(0,1]^d}\partial_i f(x)\,dx=0.
$$

## Why it matters

This is the absence of a boundary term on the torus. It gives
[[Torus-C1-Cell-Integration-By-Parts]] and, through it, the spatial Green formula
[[Cylinder-Classical-Spatial-Green]].

## Proof idea

Integrate first in the $i$th coordinate by Fubini. The fundamental theorem of calculus gives
$f(\dots,1,\dots)-f(\dots,0,\dots)$, which vanishes by periodicity.

## Fidelity

The cell is the half-open Euclidean cell `euclideanCell d`, with Lebesgue measure, and
`partialDeriv` is the classical coordinate derivative and `IsPeriodic` is invariance under
integer translations, both from [[Smooth-Periodic-Function]]. The source is
Brezis, Corollary 8.10, printed p. 215, applied coordinatewise with periodic endpoint
cancellation; this is a project adaptation. For $d=0$ there is no coordinate and the statement is
vacuous. Although the proof lives in `CylinderGreen`, this is a torus result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderGreen`

**Lean:** `AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

```lean
AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1 {d : ℕ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hfp : AnalysisBase.Domains.IsPeriodic f)
  (i : Fin d) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i f x =
    0
```

**Proof record:** [[Torus-C1-Integral-Partial-Derivative-Zero.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
