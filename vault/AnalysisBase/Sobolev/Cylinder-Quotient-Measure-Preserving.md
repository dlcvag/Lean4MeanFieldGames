---
type: "theorem"
title: "The cylinder quotient preserves measure"
summary: "Reducing the spatial variable modulo the integer lattice carries restricted time measure times cell volume to the cylinder measure."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_quotient_measurePreserving"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderTransport"
task: "CYLINDER-QUOTIENT-MEASURE-PRESERVING"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$. Let $q:\mathbb R^d\to\mathbb T^d$ be the quotient map and $C=(0,1]^d$ the Euclidean half-open cell, both from [[Torus-Measure]]. Then the map
$$
\Phi(t,x)=(t,q(x)),\qquad \mathbb R\times\mathbb R^d\to\mathbb R\times\mathbb T^d,
$$
is measurable and measure-preserving from the product of Lebesgue measure restricted to $(0,T)$ and Lebesgue measure restricted to $C$, to the [[Cylinder-Measure]] $\mu_{d,T}$. Time measure is not normalized. There is no hypothesis on $T$ or $d$; for $T\le0$ both measures are zero.

## Why it matters

It is the bridge between the adopted quotient model of the cylinder $Q=(0,T)\times\mathbb T^d$ and computations on a Euclidean fundamental domain. [[Cylinder-Quotient-Lp-Seminorm]] is its immediate consequence for $L^p$ seminorms.

## Proof idea

Take the product of the identity on restricted time measure, which is trivially measure-preserving, with the existing fact that $q$ carries restricted cell volume to normalized torus Haar measure. Mathlib's product rule for measure-preserving maps then applies.

## Fidelity

Gomes–Üçer (2026), Problem `prob.mfg`, `main.tex` lines 204–205, defines the cylinder $Q$. The paper states no measure-transport theorem; this is a formalization adapter for that setting in the adopted torus model. The signature is the D1 signature of the GU early plan, restated in `AnalysisBase.Sobolev`, with no positivity hypothesis on $T$ and with $d=0$ allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderTransport`

**Lean:** `AnalysisBase.Sobolev.cylinder_quotient_measurePreserving`, in `AnalysisBase.Sobolev.CylinderTransport`

```lean
AnalysisBase.Sobolev.cylinder_quotient_measurePreserving (d : ℕ) (T : ℝ) :
  MeasureTheory.MeasurePreserving (fun z => (z.1, AnalysisBase.Domains.torusQuotient d z.2))
    ((MeasureTheory.volume.restrict (Set.Ioo 0 T)).prod
      (MeasureTheory.volume.restrict (AnalysisBase.Domains.euclideanCell d)))
    (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
```

**Proof record:** [[Cylinder-Quotient-Measure-Preserving.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
