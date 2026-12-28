---
type: "definition"
title: "Smooth periodic functions"
summary: "Globally smooth Euclidean functions with integer-lattice periodicity supply tests and classical derivatives on the unit torus."
tags: ["analysis", "domains"]
aliases: []
lean: ["AnalysisBase.Domains.SmoothPeriodic", "AnalysisBase.Domains.IsPeriodic", "AnalysisBase.Domains.partialDeriv", "AnalysisBase.Domains.torusSection", "AnalysisBase.Domains.SmoothPeriodic.toTorus", "AnalysisBase.Domains.SmoothPeriodic.derivToTorus", "AnalysisBase.Domains.SmoothPeriodic.mk", "AnalysisBase.Domains.SmoothPeriodic.toFun", "AnalysisBase.Domains.SmoothPeriodic.mk.inj", "AnalysisBase.Domains.SmoothPeriodic.mk.injEq", "AnalysisBase.Domains.SmoothPeriodic.noConfusionType", "AnalysisBase.Domains.SmoothPeriodic.ctorIdx", "AnalysisBase.Domains.SmoothPeriodic.mk.sizeOf_spec", "AnalysisBase.Domains.SmoothPeriodic.casesOn", "AnalysisBase.Domains.SmoothPeriodic.rec"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

A smooth periodic function is a real-valued $C^\infty$ function $\varphi$ on Euclidean $\mathbb R^d$ satisfying $\varphi(x+k)=\varphi(x)$ for every $k\in\mathbb Z^d$ and $x\in\mathbb R^d$. The periodicity predicate expresses this translation identity and also allows other target types.

The section $s:\mathbb T^d\to\mathbb R^d$ chooses the representative in $(0,1]^d$. The descended function is $\varphi\circ s$. The $i$th partial derivative is $\partial_i\varphi(x)=D\varphi(x)e_i$, where $e_i$ is the Euclidean coordinate vector, and its descended value is $(\partial_i\varphi)\circ s$.

## Why it matters

These tests connect classical Euclidean differentiation to the quotient torus while keeping Sobolev values in native $L^p$ spaces for [[Torus-Measure]].

## Behaviour

`SmoothPeriodic.toTorus_lift` and `SmoothPeriodic.derivToTorus_lift` in `AnalysisBase.Domains.TorusWeakDerivative` show that descent followed by the quotient lift recovers the function and its derivatives pointwise, including on cell seams. The same module proves `SmoothPeriodic.toTorus_memLp_top`, `SmoothPeriodic.derivToTorus_memLp_top`, and `SmoothPeriodic.hasWeakDeriv`. The construction `AnalysisBase.Sobolev.Torus.ofSmooth` consequently places every such function in the torus Sobolev space for every $1\le p\le\infty$.

The other indexed constructor, projection, injectivity, discrimination, and size declarations are compiler-generated machinery for this same structure; they add no separate mathematical assertions to the definition.

## Fidelity

Brezis (2011), §9.1, printed p. 263, uses smooth compactly supported tests on an open Euclidean set. Printed p. 264, Remarks 1–2, discusses the $C^1$/$C^\infty$ test convention and agreement of classical and weak derivatives. Here tests are globally $C^\infty$, periodic, and need no compact support on the Euclidean cover. This is the periodic adaptation adopted in D1–D2, not a claim that Brezis states this torus model.

The section is a measurable coordinate choice and is not a smooth global coordinate chart. Smoothness is required of the Euclidean lift. Mathlib's `fderiv` is $0$ where a function is not differentiable; the bundled smoothness hypothesis prevents that convention from producing artificial test derivatives. The unbundled `partialDeriv` remains a total function and needs a differentiability hypothesis when used elsewhere. Spatial Haar measure has mass $1$. Boundedness of tests and their derivatives on the cell supplies genuine integrability in weak pairings.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.SmoothPeriodic`, in `AnalysisBase.Spec.Domains.Torus`

```lean
AnalysisBase.Domains.SmoothPeriodic (d : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
