---
type: "theorem"
title: "Density of functions smooth up to the boundary on a Lipschitz domain"
summary: "On a bounded open set with Lipschitz boundary, restrictions of smooth compactly supported functions on ℝ^{n+1} are dense in W^{1,p}(Ω), 1 ≤ p < ∞."
tags: ["analysis", "sobolev-spaces", "approximation", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzExtension"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p<\infty$. The elements of $W^{1,p}(\Omega)$ that agree almost
everywhere in $\Omega$ with some $f\in C^\infty_c(\mathbb R^{n+1})$ form a dense subset of
$W^{1,p}(\Omega)$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Identities proved for functions smooth up to the boundary, such as the trace inequality and the
chain rule for traces, extend to $W^{1,p}(\Omega)$ by continuity.

## Proof idea

For $u\in W^{1,p}(\Omega)$ let $Eu$ be its extension ([[Lipschitz-Domain-Extension]]). Smooth
compactly supported functions are dense in $W^{1,p}(\mathbb R^{n+1})$ for $p<\infty$, and
restriction to $\Omega$ is continuous, so restrictions of approximants of $Eu$ converge to $u$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.3.3, Theorem 3, p. 266, states this for
$\partial U$ of class $C^1$, with approximants in $C^\infty(\overline U)$. Evans and Gariepy,
*Measure Theory and Fine Properties of Functions*, revised ed., §4.2, Theorem 4.3(i), p. 151, state
it for Lipschitz $\partial U$. Here the approximants are restrictions of functions in
$C^\infty_c(\mathbb R^{n+1})$, which is a stronger form. The case $p=\infty$ is false (a
discontinuous gradient is not a uniform limit of continuous ones) and is excluded.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzExtension`

**Lean:** `AnalysisBase.Sobolev.dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

```lean
AnalysisBase.Sobolev.dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
  Dense
    {u |
      ∃ f,
        ContDiff ℝ (↑⊤) f ∧
          HasCompactSupport f ∧ ↑↑(TauCeti.W1p.value u) =ᵐ[MeasureTheory.volume.restrict ↑Ω] f}
```

**Proof record:** [[Lipschitz-Domain-Density.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
