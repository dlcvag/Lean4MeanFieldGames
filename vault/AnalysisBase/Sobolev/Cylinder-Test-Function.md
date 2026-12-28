---
type: "definition"
title: "Periodic C1 cylinder tests"
summary: "Globally C1 spatially periodic extensions supply cylinder values, classical derivatives, and optional zero time faces."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.C1PeriodicTest", "AnalysisBase.Sobolev.Cylinder.cylinderSection", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.toCylinder", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.timeDeriv", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.spaceDeriv", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.VanishesAt", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.InteriorTime", "AnalysisBase.Sobolev.Cylinder.cylinderSection_measurable", "AnalysisBase.Sobolev.Cylinder.continuous_comp_cylinderSection_memLp_top", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.toCylinder_memLp_top", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.timeDeriv_memLp_top", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.spaceDeriv_memLp_top", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.mk", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.toFun", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.mk.inj", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.mk.injEq", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.noConfusionType", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.ctorIdx", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.mk.sizeOf_spec", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.casesOn", "AnalysisBase.Sobolev.Cylinder.C1PeriodicTest.rec"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Using [[Cylinder-Measure]] and the spatial periodicity convention of [[Smooth-Periodic-Function]], a periodic $C^1$ cylinder test is a real-valued globally $C^1$ function $\varphi$ on $\mathbb R\times\mathbb R^d$ such that $x\mapsto\varphi(t,x)$ is integer-periodic for every real $t$. The cylinder section retains time and selects the spatial representative in $(0,1]^d$.

The descended test evaluates $\varphi$ through this section. Its time derivative evaluates $D\varphi(t,x)(1,0)$, and its $i$th spatial derivative evaluates $D\varphi(t,x)(0,e_i)$. Vanishing at a time face $s$ means $\varphi(s,x)=0$ for every $x$. An interior-time test for $T$ vanishes at both $0$ and $T$.

## Why it matters

These tests use the periodicity and section conventions of [[Smooth-Periodic-Function]] and [[Torus-Measure]], with [[Cylinder-Measure]]. They provide genuine first derivatives and bounded pairings on a finite cylinder. Vanishing time faces cancels the endpoint terms in the weak time equation without imposing boundary values on the function being differentiated.

## Behaviour

In `AnalysisBase.Sobolev.Cylinder`, `C1PeriodicTest.one`, `.time`, `.terminalDistance`, and `.timeBubble` give explicit tests. The time bubble $t(T-t)$ satisfies `InteriorTime T`. The supporting facts `cylinderSection_measurable`, `continuous_comp_cylinderSection_memLp_top`, `.toCylinder_memLp_top`, `.timeDeriv_memLp_top`, and `.spaceDeriv_memLp_top` prove measurability of the section and essential boundedness of the descended tests and derivatives. They accompany the definition because the graph pairing needs these facts to elaborate; they are not new theorem targets. `AnalysisBase.Sobolev.CylinderGreen.c1SobolevGraph` embeds every such test into the Sobolev graph when $T\ge0$ and $1\le p\le\infty$.

The other indexed constructor, projection, injectivity, discrimination, and size declarations are compiler-generated machinery for this same structure; they add no separate mathematical assertions to the definition.

## Fidelity

Brezis (2011), §9.1, printed p. 263, uses compactly supported smooth Euclidean tests; printed p. 264, Remark 1, discusses the interchangeable $C^1$ and $C^\infty$ compact-test conventions. Here the accepted D3 tests are $C^1$, not $C^\infty$. They are globally defined extensions, spatially periodic, with no compact-support requirement. Time tests vanish on the two faces rather than being required to have compact support in $(0,T)$. Spatial tests need no time-face condition. This note specifies the adopted class; it does not assert a proved equivalence with every intrinsic $C^1$ function on a closed cylinder or with a separate compact-test definition.

Although Mathlib's `fderiv` is $0$ where differentiability fails, bundled $C^1$ regularity ensures the displayed derivatives are genuine everywhere. The section is measurable, not a smooth coordinate chart; differentiation precedes descent. On a finite time interval, continuity and spatial periodicity make the tests and their derivatives essentially bounded. Spatial measure has mass $1$, and the time measure is supported on the open interval; endpoint conditions concern test extensions, not raw Sobolev representatives.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, in `AnalysisBase.Spec.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.C1PeriodicTest (d : ℕ) : Type
```

## Lean dependencies

- [[Cylinder-Measure]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
