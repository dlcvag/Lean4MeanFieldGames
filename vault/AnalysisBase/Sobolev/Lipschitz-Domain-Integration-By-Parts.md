---
type: "theorem"
title: "Integration by parts with traces on Lipschitz domains"
summary: "For conjugate exponents 1 ≤ p, q ≤ ∞, u ∈ W^{1,p}(Ω) and v ∈ W^{1,q}(Ω) on a bounded Lipschitz domain, ∫_Ω (∂_i u) v = −∫_Ω u ∂_i v + ∫_∂Ω (Tu)(Sv) ν_i dS."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "gauss-green", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.integral_gradient_mul_value_eq"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzGreen"
task: "LIPSCHITZ-SOBOLEV-GREEN"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]), $\sigma$ its surface measure, $\nu$ an outward unit normal
([[Lipschitz-Outward-Normal-Definition]]), $1\le p,q\le\infty$ with $\frac1p+\frac1q=1$, and
$T$, $S$ trace operators on $W^{1,p}(\Omega)$ and $W^{1,q}(\Omega)$
([[Boundary-Trace-Definitions]]). For $u\in W^{1,p}(\Omega)$, $v\in W^{1,q}(\Omega)$ and every
index $i$, the functions $(\partial_iu)\,v$ and $u\,\partial_iv$ are integrable on $\Omega$,
$(Tu)(Sv)\,\nu_i$ is $\sigma$-integrable, and
$$\int_\Omega(\partial_iu)\,v\,dx=-\int_\Omega u\,\partial_iv\,dx+
\int_{\partial\Omega}(Tu)\,(Sv)\,\nu_i\,d\sigma .$$

Trace operators exist for every exponent ([[Lipschitz-Domain-Trace]],
[[Lipschitz-Domain-Trace-Top]]), as does $\nu$ ([[Lipschitz-Domain-Outward-Normal]]). The Sobolev
spaces are those of [[Sobolev-Spaces-Open-Sets]], and $\partial_i$ is the weak derivative.

## Why it matters

Green's formulas and weak formulations with boundary terms on Lipschitz domains.

## Proof idea

For test functions it is [[Lipschitz-Domain-Gauss-Green]] applied to the product. For
$1<p<\infty$ both sides are continuous in $(u,v)$ and test functions are dense in both spaces
([[Lipschitz-Domain-Density]]). For $p=1$, $q=\infty$ there is no density in $W^{1,\infty}$: instead
$v\in W^{1,2}(\Omega)$, and both its traces are the restriction of its Lipschitz representative, so
the case $p=q=2$ gives the formula for test functions $u$; density in $W^{1,1}(\Omega)$ finishes.
The case $p=\infty$ is the case $p=1$ with $u$ and $v$ exchanged.

## Fidelity

Neither source prints the formula for two Sobolev functions with conjugate exponents. Evans and
Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §4.3, Theorem 4.6(ii),
p. 156, states $\int_Uf\,\mathrm{div}\,\varphi=-\int_UDf\cdot\varphi+\int_{\partial U}
(\varphi\cdot\nu)\,Tf$ for $f\in W^{1,p}(U)$, $p<\infty$, and $\varphi\in C^1$, which is the case
of $v$ of class $C^1$; Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2, Theorem 2,
the case of $u,v$ of class $C^1$. The general case is the standard density consequence stated here,
with all conjugate pairs including $(1,\infty)$ and $(\infty,1)$; no hypothesis beyond conjugacy is
needed at the endpoints. The ambient dimension is $n+1$, $n\ge0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzGreen`

**Lean:** `AnalysisBase.Sobolev.integral_gradient_mul_value_eq`, in `AnalysisBase.Sobolev.LipschitzGreen`

```lean
AnalysisBase.Sobolev.integral_gradient_mul_value_eq {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω)
  {ν : AnalysisBase.Domains.Ambient (n + 1) → AnalysisBase.Domains.Ambient (n + 1)}
  (hν : AnalysisBase.Domains.IsOutwardNormal (↑Ω) ν) {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [p.HolderConjugate q]
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω p T)
  {S :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω q) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ q (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hS : AnalysisBase.Sobolev.IsBoundaryTrace Ω q S)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p))
  (v : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω q)) (i : Fin (n + 1)) :
  MeasureTheory.Integrable
      (fun x => (↑↑(TauCeti.W1p.gradient u) x).ofLp i * ↑↑(TauCeti.W1p.value v) x)
      (MeasureTheory.volume.restrict ↑Ω) ∧
    MeasureTheory.Integrable
        (fun x => ↑↑(TauCeti.W1p.value u) x * (↑↑(TauCeti.W1p.gradient v) x).ofLp i)
        (MeasureTheory.volume.restrict ↑Ω) ∧
      MeasureTheory.Integrable (fun x => ↑↑(T u) x * ↑↑(S v) x * (ν x).ofLp i)
          (AnalysisBase.Sobolev.boundaryMeasure ↑Ω) ∧
        ∫ (x : AnalysisBase.Domains.Ambient (n + 1)) in ↑Ω,
            (↑↑(TauCeti.W1p.gradient u) x).ofLp i * ↑↑(TauCeti.W1p.value v) x =
          (-∫ (x : AnalysisBase.Domains.Ambient (n + 1)) in ↑Ω,
                ↑↑(TauCeti.W1p.value u) x * (↑↑(TauCeti.W1p.gradient v) x).ofLp i) +
            ∫ (x : AnalysisBase.Domains.Ambient (n + 1)),
              ↑↑(T u) x * ↑↑(S v) x * (ν x).ofLp i ∂AnalysisBase.Sobolev.boundaryMeasure ↑Ω
```

**Proof record:** [[Lipschitz-Domain-Integration-By-Parts.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Lipschitz-Outward-Normal-Definition]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
