---
type: "definition"
title: "Restriction of W^{k,p} functions to an open subset"
summary: "For open sets U ⊆ Ω, the restriction W^{k,p}(Ω) → W^{k,p}(U), a continuous linear map that restricts the value and every weak derivative; ‖u‖_{W^{k,p}(U)} is the norm of the restriction."
tags: ["analysis", "sobolev-spaces", "interface"]
aliases: []
lean: ["AnalysisBase.Sobolev.wkp_restrictL"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure $\mu$, let $U \subseteq \Omega \subseteq E$ be open, $1 \le p \le \infty$ and $k \in \mathbb{N}$. The restriction is the continuous linear map
$$
W^{k,p}(\Omega) \to W^{k,p}(U),
$$
between the Sobolev spaces of [[Sobolev-Spaces-Open-Sets]], that sends $u$ to the element of $W^{k,p}(U)$ whose value and weak derivatives of every order up to $k$ are those of $u$, restricted to $U$. For $u \in W^{k,p}(\Omega)$, the norm of its restriction is written $\|u\|_{W^{k,p}(U)}$.

## Why it matters

Interior estimates bound a Sobolev function on a subdomain $\Omega' \Subset \Omega$ by data on $\Omega$; the left side is the norm of the restriction, as in [[Elliptic-Interior-W2p-Estimate-Modulus]].

## Behaviour

Restriction commutes with taking the value, the lower-order part and the highest weak derivative (almost everywhere on $U$), it does not increase the norm, restriction to $\Omega$ itself is the identity, and restricting in two steps is restricting once. These facts are TauCeti's (`TauCeti.Wkp.value_restrictL_ae`, `TauCeti.Wkp.iteratedGradient_restrictL_ae`, `TauCeti.Wkp.norm_restrictL_le`, `TauCeti.Wkp.restrictL_self`, `TauCeti.Wkp.restrictL_restrictL`).

## Fidelity

A restatement through the interface layer: `AnalysisBase.Sobolev.wkp_restrictL`, in `AnalysisBase.Interface.Sobolev.Interpolation`, is an abbreviation for `TauCeti.Wkp.restrictL` (file `TauCeti/Analysis/Sobolev/Wkp/Restriction.lean`, TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`). Nothing is defined here beyond the abbreviation. In Evans, *Partial Differential Equations*, 2nd ed., §5.2, restriction to a subdomain is implicit: a function in $W^{k,p}(\Omega)$ is in $W^{k,p}(U)$ with the restricted weak derivatives, which is what this map does. The setting (any finite-dimensional $E$ and Haar measure) is that of [[Sobolev-Spaces-Open-Sets]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.wkp_restrictL`, in `AnalysisBase.Interface.Sobolev.Interpolation`

```lean
AnalysisBase.Sobolev.wkp_restrictL.{u_1} {E : Type u_1} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : MeasureTheory.Measure E}
  [mu.IsAddHaarMeasure] {Omega U : TopologicalSpace.Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  (hU : U ≤ Omega) (k : ℕ) :
  AnalysisBase.Sobolev.Wkp mu Omega p k →L[ℝ] AnalysisBase.Sobolev.Wkp mu U p k
```

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
