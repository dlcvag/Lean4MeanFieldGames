---
type: "definition"
title: "Normalized torus measure"
summary: "The unit torus carries product Haar probability measure, with a half-open Euclidean cell as its measure bridge."
tags: ["analysis", "domains"]
aliases: []
lean: ["AnalysisBase.Domains.torusMeasure", "AnalysisBase.Domains.Cell", "AnalysisBase.Domains.cellEquiv", "AnalysisBase.Domains.euclideanCell", "AnalysisBase.Domains.torusQuotient"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

For a natural number $d$, let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$. Its measure is the product of the normalized Haar measures of the unit circles, with total mass $1$, including when $d=0$.

The coordinate cell is $(0,1]^d$. There is a measurable equivalence from the torus to this half-open cell. The Euclidean cell is the same set with its Euclidean norm, and the quotient map $q:\mathbb R^d\to\mathbb T^d$ reduces each coordinate modulo $\mathbb Z$. Restricted Lebesgue measure on this cell corresponds to the torus probability measure.

## Why it matters

This fixes the measure in every torus $L^p$ and Sobolev space. Periodic Euclidean calculus can be transported to native Mathlib almost-everywhere classes without changing integrals or norms.

## Behaviour

`cellEquiv_measurePreserving`, `cellMeasure_univ`, `torusQuotient_measurePreserving`, and `integral_lift` in `AnalysisBase.Domains.TorusModel` prove the cell bridge and its unit mass. In particular, integrating the constant $1$ on either the torus or the cell gives $1$. The quotient bridge uses Lebesgue measure restricted to the cell; unrestricted Euclidean volume is not a probability measure in positive dimension.

## Fidelity

This is the concrete periodic model adopted in decision D1. Brezis (2011), §9.1, printed pp. 263–264, defines Sobolev spaces on open Euclidean domains with Lebesgue measure; those pages do not prescribe a torus encoding or normalization. Product Haar probability measure and the half-open cell are the project's explicit periodic adaptation, using Mathlib's measure and quotient constructions.

The selected cell includes the upper face and excludes the lower face. Opposite faces are identified by the torus quotient; this imposes no boundary value condition. Euclidean coordinates use the Euclidean norm, while `Cell` itself is a coordinate subtype. All spaces are real in this application. Lean's Bochner integral is total and is $0$ on a function that is not integrable; an integral formula alone must therefore not be read as an integrability assertion. The weak derivative definitions impose the needed integrability separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.torusMeasure`, in `AnalysisBase.Spec.Domains.Torus`

```lean
AnalysisBase.Domains.torusMeasure (d : ℕ) : MeasureTheory.Measure (UnitAddTorus (Fin d))
```

## Lean dependencies

None with notes.
<!-- generated:end -->
