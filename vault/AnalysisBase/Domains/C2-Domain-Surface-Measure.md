---
type: "theorem"
title: "The surface measure of a C² domain as a limit of strip averages"
summary: "For a bounded open set whose signed distance is C² near the boundary, ε⁻¹ ∫ over the inner strip of width ε of a continuous φ tends to ∫_∂Ω φ dH^n."
tags: ["analysis", "domains", "c2-domains", "surface-measure", "hausdorff-measure", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff"]
challenge: "Challenges.AnalysisBase.Domains.C2CollarSurfaceMeasure"
task: "C2-COLLAR-SURFACE-MEASURE"
sources: ["evansgariepy2015", "gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be bounded and open, in the Euclidean space of
[[Lipschitz-Boundary]], and let
$d(x)=\operatorname{dist}(x,\partial\Omega)$ for $x\in\Omega$ and
$d(x)=-\operatorname{dist}(x,\partial\Omega)$ otherwise. Suppose $d$ is of class $C^2$ on an open
set containing $\partial\Omega$. Then for every continuous $\varphi:\mathbb R^{n+1}\to\mathbb R$,
$$\lim_{\varepsilon\to0^+}\frac1\varepsilon\int_{\{x\in\Omega:\ \operatorname{dist}(x,\partial\Omega)<\varepsilon\}}\varphi\,dx=\int_{\partial\Omega}\varphi\,d\mathcal H^n ,$$
where $\mathcal H^n$ is the $n$-dimensional Hausdorff measure normalized to agree with Lebesgue
measure on $n$-dimensional subspaces.

## Why it matters

The library builds the surface measure of a $C^2$ domain as the limit of strip averages (the
collar surface measure), and proves Gauss–Green, traces and the bounded-variation class on
domain cylinders with it. This theorem says that measure is the Hausdorff surface measure, as the
design of the smooth-domain theorem of Gomes and Ricciardi requires
(`docs/drafts/GomesRicciardi2026/DESIGN-SMOOTH.md`, question 3). The Lean also proves that such
a domain has a Lipschitz boundary ([[Lipschitz-Boundary]]) and that $-\nabla d$ is its outward
normal ([[Lipschitz-Outward-Normal-Definition]]), so the results for Lipschitz domains apply to it.
The identity of measures itself, `C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff`, is stated
in the library's collar language and is an internal bridge lemma, not a result of this note: its
statement uses the collar surface measure, whose definition carries the proofs that the strip
limit is linear and positive, so it cannot be restated in a challenge. The theorem above states
the same fact through strip averages alone.

## Proof idea

The limit exists for continuous $\varphi$ and defines, by the Riesz–Markov–Kakutani theorem, a
finite measure $\sigma$ on $\partial\Omega$ for which Gauss–Green holds with normal
$\nu=-\nabla d$. Near each boundary point, rotating $\nabla d$ to the first axis and using that $d$
increases along it, $\partial\Omega$ is a 1-Lipschitz graph with $\Omega$ above it, so $\Omega$
has Lipschitz boundary. On such a graph $d=0$, so $\nabla d$ is orthogonal to the tangent vectors,
points into $\Omega$ and has length 1; hence $-\nabla d$ is the graph's outward normal wherever the
graph is differentiable, which is almost everywhere ([[Lipschitz-Graph-Area-Formula]]). Comparing
Gauss–Green for $\sigma$ with [[Lipschitz-Domain-Gauss-Green]] on the fields $\varphi\,e_i$ gives
$\int\varphi\,\nu_i\,d\sigma=\int\varphi\,\nu_i\,d\mathcal H^n$; taking
$\varphi=\psi\,\chi\,\nu_i$ with a cutoff $\chi$, summing over $i$ and using $|\nu|=1$ gives
$\int\psi\,d\sigma=\int\psi\,d\mathcal H^n$ for $C^1$ functions $\psi$, and uniform approximation
gives it for all continuous ones. [[Surface-Measure-Euclidean-Hausdorff]] identifies the surface
measure of the Lipschitz theory with $\mathcal H^n$.

## Fidelity

This is a project lemma: no printed source states this formula. It is the standard
Minkowski-content description of the surface measure of a $C^2$ hypersurface, which the sources
use but do not state in this form. Evans and Gariepy prove the
area formula behind the Hausdorff side. The Hausdorff measure is Mathlib's
`euclideanHausdorffMeasure n`. The hypothesis is that $d$ is $C^2$ near $\partial\Omega$, which
holds for bounded domains with $C^2$ boundary; it is the definition of a $C^2$ domain used for
Gomes and Ricciardi's smooth-domain theorem (`IsC2Domain`). The strip is the inner one,
$\{0<d<\varepsilon\}$. The empty set is allowed, and both sides are then $0$. No convexity is
assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.C2CollarSurfaceMeasure`

**Lean:** `AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff`, in `AnalysisBase.Domains.C2CollarSurfaceMeasure`

```lean
AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff {n : ℕ}
  {Ω U : Set (AnalysisBase.Domains.Ambient (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hU : IsOpen U) (hFU : frontier Ω ⊆ U)
  (hd :
    ContDiffOn ℝ 2
      (fun x => if x ∈ Ω then Metric.infDist x (frontier Ω) else -Metric.infDist x (frontier Ω)) U)
  {φ : AnalysisBase.Domains.Ambient (n + 1) → ℝ} (hφ : Continuous φ) :
  Filter.Tendsto
    (fun ε =>
      ε⁻¹ *
        ∫ (x : AnalysisBase.Domains.Ambient (n + 1)) in
          {x | x ∈ Ω ∧ Metric.infDist x (frontier Ω) < ε}, φ x)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (∫ (x : AnalysisBase.Domains.Ambient (n + 1)) in frontier Ω,
        φ x ∂MeasureTheory.Measure.euclideanHausdorffMeasure n))
```

**Proof record:** [[C2-Domain-Surface-Measure.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
<!-- generated:end -->
