---
type: "theorem"
title: "Rellich–Kondrachov compactness on a bounded Lipschitz domain"
summary: "For 1 ≤ p < ∞ on a bounded open subset of ℝ^{n+1} with Lipschitz boundary, the inclusion W^{1,p}(Ω) → L^p(Ω) is compact."
tags: ["analysis", "sobolev-spaces", "compactness", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.isCompactOperator_valueL_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzExtension"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p<\infty$. The map $W^{1,p}(\Omega)\to L^p(\Omega)$,
$u\mapsto u$, is a compact operator: it sends bounded sets to relatively compact sets.

## Why it matters

Compactness is what proves the Poincaré inequality with mean value on connected domains, Ehrling's
inequality $\|u\|_{L^p}\le\varepsilon\|Du\|_{L^p}+C_\varepsilon\|u\|_{L^1}$, and existence by the
direct method or the Fredholm alternative without zero boundary values.

## Proof idea

Extend by [[Lipschitz-Domain-Extension]] with values vanishing outside a closed ball $\overline B$
inside a larger ball $B'$. The extensions lie in $W^{1,p}_0(B')$, where the inclusion into
$L^p(B')$ is compact (Rellich–Kondrachov for zero boundary values). Restriction from $L^p(B')$ to
$L^p(\Omega)$ is continuous, and a compact operator composed with continuous linear maps is compact.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.7, Theorem 1, p. 286, states compactness of
$W^{1,p}(U)\subset\subset L^q(U)$ for bounded $U$ with $C^1$ boundary, $1\le p<n$ and
$1\le q<p^*$, and in the Remark after the proof, p. 287, that in particular
$W^{1,p}(U)\subset\subset L^p(U)$ for every $1\le p\le\infty$, the case $p>n$ following from
Morrey's inequality and Arzelà–Ascoli. Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised ed., §4.6, Theorem 4.11, p. 168, treat Lipschitz boundaries. Only the case
$q=p$ is stated here, for every finite $p$; the range $p<q<p^*$ is not part of this note. The
endpoint $p=\infty$ is true (on a Lipschitz domain $W^{1,\infty}$ functions are Lipschitz, so
Arzelà–Ascoli applies) but needs a different proof, so it is left to a separate result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzExtension`

**Lean:** `AnalysisBase.Sobolev.isCompactOperator_valueL_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

```lean
AnalysisBase.Sobolev.isCompactOperator_valueL_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
  IsCompactOperator ⇑TauCeti.W1p.valueL
```

**Proof record:** [[Lipschitz-Domain-Rellich.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
<!-- generated:end -->
