---
type: "theorem"
title: "Existence of the outer unit normal of a bounded Lipschitz domain"
summary: "A bounded open set with Lipschitz boundary has an outer unit normal satisfying the divergence theorem for C1 fields."
tags: ["analysis", "domains", "geometric-measure-theory"]
aliases: []
lean: ["AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz"]
challenge: "Challenges.AnalysisBase.Domains.OuterNormal"
task: "LIPSCHITZ-OUTER-NORMAL"
sources: ["evansgariepy2015"]
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary, in the sense of [[Lipschitz-Boundary]]. Then $\Omega$ has an outer unit normal, in the sense of [[Outer-Unit-Normal]].

## Why it matters

It is the divergence theorem on Lipschitz domains, needed to state traces with the normal without vacuity, for Sobolev, BV and BD alike.

## Proof idea

Take the Borel outward unit normal $\nu$ of a bounded Lipschitz domain, built chart by chart from $(1,-\nabla g)/\sqrt{1+\lvert\nabla g\rvert^2}$ (Rademacher) and patched by a finite chart cover. Its norm is one everywhere. The Gauss--Green theorem $\int_\Omega \partial_i\varphi=\int_{\partial\Omega}\varphi\,\nu_i\,d\mathcal H^n$ for $C^1$ functions, proved by Fubini and the fundamental theorem of calculus with the area formula, is summed over the components of a compactly supported $C^1$ field; each boundary integrand is integrable because $\varphi$ is bounded, $\lvert\nu\rvert=1$ and the boundary measure is finite.

## Fidelity

Evans--Gariepy, revised edition (2015), Sections 4.2 and 5.8. The proof is a corollary of the library's Gauss--Green theorem on bounded Lipschitz domains (`Domains/LipschitzGaussGreen.lean`), which rests on the area formula for Lipschitz graphs (`Domains/LipschitzArea.lean`) and a finite chart cover (`exists_finite_chart_cover`).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.OuterNormal`

**Lean:** `AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz`, in `AnalysisBase.Domains.OuterNormal`

```lean
AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz {n : ℕ}
  {Ω : Set (AnalysisBase.Domains.Ambient (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hL : AnalysisBase.Domains.HasLipschitzBoundary Ω) :
  ∃ ν, AnalysisBase.Domains.IsOuterUnitNormal Ω ν
```

**Proof record:** [[Lipschitz-Outer-Normal-Existence.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Outer-Unit-Normal]]
<!-- generated:end -->
