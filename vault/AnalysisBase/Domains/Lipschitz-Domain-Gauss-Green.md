---
type: "theorem"
title: "The Gauss–Green theorem on Lipschitz domains"
summary: "On a bounded open set with Lipschitz boundary, ∫_Ω ∂_i φ = ∫_∂Ω φ ν_i dS for every φ of class C¹ on the whole space."
tags: ["analysis", "domains", "lipschitz-domains", "gauss-green"]
aliases: []
lean: ["AnalysisBase.Domains.integral_fderiv_eq_integral_boundaryMeasure", "AnalysisBase.Domains.integral_fderiv_apply_eq_integral_boundaryMeasure"]
challenge: "Challenges.AnalysisBase.Domains.LipschitzGaussGreen"
task: "LIPSCHITZ-GAUSS-GREEN"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]), $\sigma$ its surface measure ([[Boundary-Trace-Definitions]]) and $\nu$
an outward unit normal ([[Lipschitz-Outward-Normal-Definition]]). For every $\varphi\in
C^1(\mathbb R^{n+1})$ and every index $i$, $\partial_i\varphi$ is integrable on $\Omega$,
$\varphi\,\nu_i$ is $\sigma$-integrable, and
$$\int_\Omega\partial_i\varphi\,dx=\int_{\partial\Omega}\varphi\,\nu_i\,d\sigma .$$
Equivalently, for every vector $v$,
$\int_\Omega D\varphi\,v\,dx=\int_{\partial\Omega}\varphi\,(\nu\cdot v)\,d\sigma$.

Such a $\nu$ exists ([[Lipschitz-Domain-Outward-Normal]]).

## Why it matters

Integration by parts on Lipschitz domains, including for Sobolev functions with traces
([[Lipschitz-Domain-Integration-By-Parts]]).

## Proof idea

Above the graph of $\gamma$, for $F\in C^1_c$, let $H(y)=\int_0^\infty F(\gamma(y)+s,y)\,ds$. $H$
is Lipschitz with compact support, so the integral of its derivative vanishes; computing the
derivative where $\gamma$ is differentiable and using the fundamental theorem of calculus in $s$
gives $\int_{\{\gamma(y)<t\}}DF\,(a,w)=\int F(\gamma(y),y)\,(D\gamma(y)w-a)\,dy$. By
[[Lipschitz-Graph-Area-Formula]] the right side is the surface integral against the normal of the
chart. A smooth partition of unity subordinate to chart balls and $\Omega$ gives the global
formula.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2, Theorem 1, pp. 711–712, states it
for $\partial U$ of class $C^1$; Evans and Gariepy, §5.8, Theorem 5.16 and the Remark after it,
p. 236, for open sets with Lipschitz boundary and $\varphi\in C^1_c(\mathbb R^n;\mathbb R^n)$, and
§4.3, Theorem 4.6, p. 156, uses it there for $\varphi\in C^1(\mathbb R^n;\mathbb R^n)$. Here
$\Omega$ is bounded, so compact support of $\varphi$ is not needed, and one component at a time is
stated. The proof is a direct one on graphs rather than through sets of finite perimeter. The
ambient dimension is $n+1$, $n\ge0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.LipschitzGaussGreen`

**Lean:** `AnalysisBase.Domains.integral_fderiv_eq_integral_boundaryMeasure`, in `AnalysisBase.Domains.LipschitzGaussGreen`

```lean
AnalysisBase.Domains.integral_fderiv_eq_integral_boundaryMeasure {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω)
  {ν : AnalysisBase.Domains.Ambient (n + 1) → AnalysisBase.Domains.Ambient (n + 1)}
  (hν : AnalysisBase.Domains.IsOutwardNormal (↑Ω) ν) {φ : AnalysisBase.Domains.Ambient (n + 1) → ℝ}
  (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
  MeasureTheory.IntegrableOn (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) (↑Ω)
      MeasureTheory.volume ∧
    MeasureTheory.Integrable (fun x => φ x * (ν x).ofLp i)
        (AnalysisBase.Sobolev.boundaryMeasure ↑Ω) ∧
      ∫ (x : AnalysisBase.Domains.Ambient (n + 1)) in ↑Ω,
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
        ∫ (x : AnalysisBase.Domains.Ambient (n + 1)),
          φ x * (ν x).ofLp i ∂AnalysisBase.Sobolev.boundaryMeasure ↑Ω
```

**Proof record:** [[Lipschitz-Domain-Gauss-Green.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Lipschitz-Outward-Normal-Definition]]
<!-- generated:end -->
