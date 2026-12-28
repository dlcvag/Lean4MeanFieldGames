---
type: "definition"
title: "Cylinder measure and Lp classes"
summary: "The open-time periodic cylinder has Lebesgue time measure and normalized spatial Haar measure."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.cylinderMeasure", "AnalysisBase.Sobolev.Cylinder.CylinderLp", "AnalysisBase.Sobolev.Cylinder.cylinder_isFiniteMeasure"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

For a natural number $d$ and a real number $T$, the ambient carrier is $\mathbb R\times\mathbb T^d$. Define the cylinder measure
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d},
$$
where $m_{\mathbb T^d}$ is Haar probability measure. The cylinder $L^p$ space is the real-valued $L^p(\mu_{d,T})$ space of almost-everywhere classes for an extended nonnegative exponent $p$.

## Why it matters

Its spatial factor is [[Torus-Measure]]. The same measure controls the value, time derivative, and spatial derivatives in the cylinder Sobolev graph. Its support convention keeps time endpoints outside the volume measure.

## Behaviour

`cylinderMeasure_univ` in `AnalysisBase.Sobolev.Cylinder` proves that the total mass is `ENNReal.ofReal T`, namely $\max(T,0)$ as a nonnegative extended real. The `cylinder_isFiniteMeasure` instance is included with the definition because graph pairings need finiteness during elaboration; it is a structural fact, not a new theorem target. The measure is also separable; `cylinder_fubini` proves time-then-space integration for integrable functions. When $T\le0$, the open interval is empty and the measure is zero. When $T>0$, the constant $1$ has integral $T$, so time has not been normalized to mass $1$.

## Fidelity

This is the product-measure convention of decision D3. Brezis (2011), §9.1, printed pp. 263–264, supplies the Euclidean $L^p$ weak-derivative setting underlying the Sobolev construction. Those pages do not prescribe this periodic cylinder or its measure; the normalized spatial quotient and unnormalized restricted time measure are explicit project choices.

The underlying type contains all real times, but equality in `CylinderLp` ignores every point outside $(0,T)\times\mathbb T^d$, including both time faces. Thus raw representative values at $0$ and $T$ are not traces. Trace and continuous-representative definitions remain deferred under L1. The measure is defined for every $T$; a nondegenerate cylinder requires $T>0$ in results that use it. The `CylinderLp` abbreviation itself does not impose $p\ge1$; the Sobolev graph does. Lean's total integral is $0$ for nonintegrable inputs, and `cylinder_fubini` explicitly assumes integrability.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, in `AnalysisBase.Spec.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.cylinderMeasure (d : ℕ) (T : ℝ) :
  MeasureTheory.Measure (ℝ × UnitAddTorus (Fin d))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
