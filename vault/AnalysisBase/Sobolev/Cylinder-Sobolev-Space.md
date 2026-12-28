---
type: "definition"
title: "The cylinder Sobolev graph"
summary: "A value, its weak time derivative, and its coordinate weak spatial derivatives form a closed subspace of a finite product of Lp spaces."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.weakGraph", "AnalysisBase.Sobolev.Cylinder.Jet", "AnalysisBase.Sobolev.Cylinder.SobolevGraph", "AnalysisBase.Sobolev.Cylinder.valueMap", "AnalysisBase.Sobolev.Cylinder.timeDerivativeMap", "AnalysisBase.Sobolev.Cylinder.spaceDerivativeMap"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, and $1\le p\le\infty$. For [[Cylinder-Measure]], an ambient jet is a tuple of native $L^p(\mu_{d,T})$ classes storing a value $u$, a time derivative $g_t$, and spatial derivatives $g_i$.

The weak-derivative graph consists of jets for which $g_t$ is the weak time derivative of $u$ and each $g_i$ is the corresponding weak spatial derivative. It is constructed as the intersection of kernels of the continuous admissible-test residuals. The cylinder Sobolev space is this graph with its inherited vector-space structure and norm
$$
\max\bigl(\|u\|_{L^p},\|g_t\|_{L^p},\max_i\|g_i\|_{L^p}\bigr).
$$
The value, time derivative, and coordinate spatial derivative maps are the continuous linear projections onto the corresponding classes.

## Why it matters

Using [[Cylinder-Measure]] and [[Cylinder-Test-Function]], the graph gives a normed vector space of functions with all first derivatives in the same $L^p$ space. It supports cylinder analysis without choosing boundary representatives as part of membership.

## Behaviour

In `AnalysisBase.Sobolev.Cylinder`, `mem_weakGraph_iff` proves the stated weak-derivative characterization, `weakGraph_isClosed` proves closedness, and `sobolevGraph_complete` supplies completeness. `valueMap_injective` proves that the value class determines the entire jet. In `AnalysisBase.Sobolev.CylinderGreen`, `c1Jet_mem_weakGraph` and `c1SobolevGraph` show that every globally $C^1$ spatially periodic function supplies a graph element for $T\ge0$ and $1\le p\le\infty$. In particular, the existing constant-one test gives a nonzero example when $T>0$.

## Fidelity

The ambient type `Jet` uses `none` for the value, `some none` for the time derivative, and `some (some i)` for the $i$th spatial derivative. The maps `valueMap`, `timeDerivativeMap`, and `spaceDerivativeMap i` are the corresponding projections.

Brezis (2011), §9.1, printed p. 263, requires the value and every first weak derivative to belong to $L^p$; printed p. 264, Proposition 9.1, uses their graph to obtain the Banach-space structure. Decision D3 applies that construction to the periodic cylinder. The inherited finite-product maximum norm is equivalent to Brezis's sum norm on p. 263 but is not equal to it. Both time and spatial derivatives have exponent $p$; this is an isotropic first-order Sobolev graph, not the deferred anisotropic BV class of L2.

The Lean exponent condition is `Fact (1 ≤ p)` and includes $p=\infty$. Value and derivatives are almost-everywhere classes for the open-time cylinder measure. The weak relations use the $C^1$ test conventions and integrability safeguards in [[Cylinder-Weak-Derivatives]]. There is no initial or terminal condition in this graph. Slice traces, continuous time representatives, and the zero-terminal subspace remain outside this promoted definition under L1. All real $T$ are allowed; when $T\le0$, the underlying measure is zero and these $L^p$ classes form the zero space. Statements about nonempty time evolution must require $T>0$ separately.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Cylinder.weakGraph`, in `AnalysisBase.Spec.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.weakGraph (d : ℕ) (T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
  Submodule ℝ (AnalysisBase.Sobolev.Cylinder.Jet d T p)
```

## Lean dependencies

- [[Cylinder-Measure]]
<!-- generated:end -->
