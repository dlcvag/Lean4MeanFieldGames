---
type: "definition"
title: "The torus Sobolev space"
summary: "The first-order torus Sobolev space is the closed graph of all coordinate weak derivatives in native Lp classes."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.weakGradientGraph", "AnalysisBase.Sobolev.Torus.W1p", "AnalysisBase.Sobolev.Torus.value", "AnalysisBase.Sobolev.Torus.gradient", "AnalysisBase.Sobolev.Torus.Ambient"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["codex"]
---

## Statement

For a natural number $d$ and $1\le p\le\infty$, set
$$
A=L^p(\mathbb T^d)\times\prod_{i=1}^d L^p(\mathbb T^d),
$$
using normalized Haar measure from [[Torus-Measure]]. The weak-gradient graph consists of $(u,g)\in A$ such that $g_i$ is the $i$th weak derivative of $u$ in every coordinate. Its defining construction is the intersection of the kernels of all continuous periodic weak-test functionals. The Sobolev space $W^{1,p}(\mathbb T^d)$ is this graph with its inherited vector-space structure and norm
$$
\|(u,g)\|=\max\bigl(\|u\|_{L^p},\max_i\|g_i\|_{L^p}\bigr),
$$
where the norm of the empty gradient tuple is $0$. The value map and the $i$th gradient map are the continuous linear projections $(u,g)\mapsto u$ and $(u,g)\mapsto g_i$.

## Why it matters

The measure is [[Torus-Measure]], and the tests are [[Smooth-Periodic-Function]]. This stores the function and its actual $L^p$ weak derivatives together. The graph constraint supplies the analytic relation that an unconstrained product would omit.

## Behaviour

In `AnalysisBase.Sobolev.Torus`, `mem_weakGradientGraph_iff` proves the stated membership characterization; `weakGradientGraph_closed` proves closedness, and the inherited space is complete. `value_injective` shows that the function class determines the derivative classes. The construction `ofSmooth` embeds every smooth periodic function for all $1\le p\le\infty$; `value_ofSmooth` and `gradient_ofSmooth` identify its value and classical derivatives. The existing `const` construction supplies constant examples.

## Fidelity

Brezis (2011), §9.1, printed p. 263, defines $W^{1,p}$ through a function and its $L^p$ weak derivatives and uses a sum norm, or an equivalent finite-$p$ power-sum norm. Printed p. 264, Proposition 9.1, uses the graph map $u\mapsto(u,\nabla u)$ in the Banach-space argument. This definition adopts that graph viewpoint on the periodic geometry of D1–D2. The maximum norm is equivalent to the displayed finite-dimensional sum norm, but is not numerically the same norm; it is not the standard Hilbert norm at $p=2$.

The Lean exponent is extended nonnegative real with an explicit `Fact (1 ≤ p)` instance; $p=\infty$ is included and $p<1$ is excluded. Native `Lp` elements are almost-everywhere classes. The weak equations use $C^\infty$ periodic tests with the sign and integrability conditions in [[Torus-Weak-Derivative]]. Haar measure has mass $1$. The smooth embedding and completeness proofs remain production results available through the relevant interface, rather than additional assumptions in this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Torus.weakGradientGraph`, in `AnalysisBase.Spec.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.weakGradientGraph (d : ℕ) (p : ENNReal) [Fact (1 ≤ p)] :
  Submodule ℝ (AnalysisBase.Sobolev.Torus.Ambient d p)
```

## Lean dependencies

- [[Torus-Measure]]
<!-- generated:end -->
