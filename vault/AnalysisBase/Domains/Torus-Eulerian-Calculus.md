---
type: "definition"
title: "Eulerian calculus on the periodic cell"
summary: "Time derivative, divergence, Jacobian matrix and material derivative of time-dependent functions and vector fields on Euclidean space."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.dtVec", "AnalysisBase.Domains.divVec", "AnalysisBase.Domains.jac", "AnalysisBase.Domains.matDeriv", "AnalysisBase.Domains.matDerivVec"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Work on $\mathbb R^d$ with the classical coordinate derivative $\partial_i f(x)=Df(x)e_i$ of [[Smooth-Periodic-Function]] (the value $0$ where $f$ is not differentiable) and the half-open cell $(0,1]^d$ of [[Torus-Measure]]. For $f:\mathbb R\times\mathbb R^d\to\mathbb R$ and a vector field $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ define

- the time derivative $\partial_t f(t,x)=\frac{d}{d\tau}\big|_{\tau=t} f(\tau,x)$;
- the divergence $\operatorname{div}F(x)=\sum_i\partial_i F_i(x)$ of a field $F:\mathbb R^d\to\mathbb R^d$;
- the Jacobian matrix $(Dv)_{ij}(t,x)=\partial_j v_i(t,x)$;
- the material derivative $D_t f=\partial_t f+\sum_i v_i\,\partial_i f$, and for vectors $(D_t w)_i=D_t(w_i)$.

## Why it matters

These are the operations of the Eulerian description of a transported density on the torus $\mathbb T^d=\mathbb R^d/\mathbb Z^d$: the continuity equation $\partial_t m+\operatorname{div}(mv)=0$, transport identities, and displacement convexity are written with them. All integrals are over the periodic cell, as in [[Torus-Cell-Transport-Rule]].

## Behaviour

The module `AnalysisBase.Domains.TorusVectorCalculus` proves that the time and space derivatives of a $C^n$ map on $I\times\mathbb R^d$ are $C^{n-1}$, that mixed second derivatives commute, the product, sum and scalar chain rules for $\partial_t$, $\partial_i$ and $D_t$, and the periodicity of the derived quantities.

## Fidelity

No source prints these definitions in this setting; they are the standard notions of continuum mechanics. Because `partialDeriv` and `deriv` are total functions, they are $0$ at a point of non-differentiability, so every statement that uses them assumes $C^1$ or $C^2$ regularity on $I\times\mathbb R^d$ with $I$ open, and periodicity in space where an integral over the cell is taken. The definitions are in `AnalysisBase.Spec.Domains.TorusVectorCalculus`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.dtVec`, in `AnalysisBase.Spec.Domains.TorusVectorCalculus`

```lean
AnalysisBase.Domains.dtVec {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
  (x : EuclideanSpace ℝ (Fin d)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
