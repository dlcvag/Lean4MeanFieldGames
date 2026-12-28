---
type: "definition"
title: "Outer unit normal"
summary: "A unit normal field on the boundary, characterised by the divergence theorem for C1 fields with respect to surface measure."
tags: ["analysis", "domains", "geometric-measure-theory"]
aliases: []
lean: ["AnalysisBase.Domains.IsOuterUnitNormal", "AnalysisBase.Domains.euclidDiv"]
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---
## Statement

Let $n\in\mathbb N$ and $\Omega\subseteq\mathbb R^{n+1}$. Write $\sigma$ for the surface measure $\mathcal H^n$ restricted to the topological boundary $\partial\Omega$, with $\mathcal H^n$ normalised as in [[Boundary-Trace-Definitions]]. For $\varphi:\mathbb R^{n+1}\to\mathbb R^{n+1}$ write $\operatorname{div}\varphi=\sum_i\partial_i\varphi_i$. A field $\nu:\mathbb R^{n+1}\to\mathbb R^{n+1}$ is an outer unit normal of $\Omega$ when $\nu$ is Borel measurable, $\lvert\nu\rvert=1$ $\sigma$-almost everywhere, and for every compactly supported $C^1$ field $\varphi$ on $\mathbb R^{n+1}$ the function $\langle\varphi,\nu\rangle$ is $\sigma$-integrable and
$$
\int_\Omega\operatorname{div}\varphi\,dx=\int_{\partial\Omega}\langle\varphi,\nu\rangle\,d\sigma.
$$

Here $\mathbb R^{n+1}$ is the Euclidean space of [[Lipschitz-Boundary]].

## Why it matters

Traces and Gauss--Green formulas on Lipschitz domains, for Sobolev, BV and BD fields alike, are stated with this normal. Characterising it by the divergence theorem avoids parametrising the boundary in statements.

## Behaviour

Existence for bounded Lipschitz domains is [[Lipschitz-Outer-Normal-Existence]], which is proved. The normal is then unique $\sigma$-almost everywhere, because restrictions of $C^1$ fields are dense in $L^1(\sigma)$; that is not asserted here.

## Fidelity

Evans--Gariepy, revised edition (2015), the Gauss--Green theorem for sets of finite perimeter (Section 5.8), where the measure-theoretic outer normal $\nu_\Omega$ satisfies this identity with $\mathcal H^{d-1}$ restricted to the reduced boundary. For a Lipschitz domain the reduced boundary has full $\mathcal H^{d-1}$ measure in $\partial\Omega$, which is why the topological boundary is used here. Mathlib's Hausdorff measure is not normalised: it is built from the gauge $\operatorname{diam}^n$, so it differs from the Evans--Gariepy $\mathcal H^n$ by the factor $\omega_n/2^n$. The surface measure of [[Boundary-Trace-Definitions]] includes that factor, without which the identity would be off by a constant. Integrability of the boundary integrand is required, so the identity can't hold vacuously.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.IsOuterUnitNormal`, in `AnalysisBase.Spec.Domains.OuterNormal`

```lean
AnalysisBase.Domains.IsOuterUnitNormal {n : ℕ} (Ω : Set (AnalysisBase.Domains.Ambient (n + 1)))
  (ν : AnalysisBase.Domains.Ambient (n + 1) → AnalysisBase.Domains.Ambient (n + 1)) : Prop
```

## Lean dependencies

- [[Lipschitz-Boundary]]
<!-- generated:end -->
