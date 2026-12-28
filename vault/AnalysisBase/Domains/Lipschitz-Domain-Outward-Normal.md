---
type: "theorem"
title: "Existence and uniqueness of the outward unit normal"
summary: "A bounded open set with Lipschitz boundary has a Borel outward unit normal, of length one and unique almost everywhere on the boundary."
tags: ["analysis", "domains", "lipschitz-domains", "normal"]
aliases: []
lean: ["AnalysisBase.Domains.exists_isOutwardNormal", "AnalysisBase.Domains.IsOutwardNormal.ae_norm_eq_one", "AnalysisBase.Domains.IsOutwardNormal.ae_eq"]
challenge: "Challenges.AnalysisBase.Domains.LipschitzGaussGreen"
task: "LIPSCHITZ-OUTWARD-NORMAL"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $\sigma$ its surface measure ([[Boundary-Trace-Definitions]]).
There is an outward unit normal $\nu$ of $\Omega$ ([[Lipschitz-Outward-Normal-Definition]]) with
$|\nu(x)|=1$ for every $x$. Every outward unit normal has length one $\sigma$-almost everywhere,
and any two are equal $\sigma$-almost everywhere.

## Why it matters

It makes the normal in [[Lipschitz-Domain-Gauss-Green]] well defined.

## Proof idea

Two charts give the same normal almost everywhere on the part of $\partial\Omega$ in both chart
balls: for $\varphi$ smooth with compact support in the intersection, both $\int_{\partial\Omega}
\varphi\,\nu_i\,d\sigma$ equal $\int_\Omega\partial_i\varphi$ by the formula in one chart, and a
locally integrable function whose integrals against all such $\varphi$ vanish is zero almost
everywhere. Then take on each point the normal of the first chart of a finite cover containing it.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1, for $C^1$ boundaries; Evans and
Gariepy, §4.3, p. 157, and §5.8, Theorem 5.16, p. 236, where the unit outer normal of a Lipschitz
boundary is unique almost everywhere. The independence of the chart, which both books take for
granted, is proved through the Gauss–Green formula. The ambient dimension is $n+1$, $n\ge0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.LipschitzGaussGreen`

**Lean:** `AnalysisBase.Domains.exists_isOutwardNormal`, in `AnalysisBase.Domains.LipschitzGaussGreen`

```lean
AnalysisBase.Domains.exists_isOutwardNormal {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) :
  ∃ ν,
    AnalysisBase.Domains.IsOutwardNormal (↑Ω) ν ∧
      ∀ (x : AnalysisBase.Domains.Ambient (n + 1)), ‖ν x‖ = 1
```

**Proof record:** [[Lipschitz-Domain-Outward-Normal.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Lipschitz-Outward-Normal-Definition]]
<!-- generated:end -->
