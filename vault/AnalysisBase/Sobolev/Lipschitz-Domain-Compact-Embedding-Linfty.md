---
type: "theorem"
title: "Compact embedding of $W^{1,p}$ into $L^\\infty$ on a bounded Lipschitz domain, $p > n + 1$"
summary: "For n + 1 < p ≤ ∞ on a bounded open subset of ℝ^{n+1} with Lipschitz boundary, the map u ↦ u from W^{1,p}(Ω) to L^∞(Ω) is a compact operator."
tags: ["analysis", "sobolev-spaces", "sobolev-inequalities", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_isCompactOperator_valueTop_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact"
sources: ["GilTru"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $n+1< p\le\infty$. There is a compact bounded linear operator
$T:W^{1,p}(\Omega)\to L^\infty(\Omega)$ with $Tu=u$ almost everywhere in $\Omega$ for every
$u\in W^{1,p}(\Omega)$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

With [[Ehrling-Lemma-Compact-Operator]] it gives Ehrling's inequality at $q=\infty$
([[Lipschitz-Domain-Ehrling]]).

## Proof idea

$T$ is the composite of the extension $E:W^{1,p}(\Omega)\to W^{1,p}(\mathbb R^{n+1})$
([[Lipschitz-Domain-Extension]]), Morrey's embedding of $W^{1,p}(\mathbb R^{n+1})$ into the
Hölder space $C^{0,\gamma}(\mathbb R^{n+1})$, $\gamma=1-\frac{n+1}p>0$
([[Lipschitz-Domain-Morrey]]), and the map from $C^{0,\gamma}(\mathbb R^{n+1})$ to $L^\infty(\Omega)$.
For $p=\infty$, first map $W^{1,\infty}(\Omega)$ boundedly into $W^{1,r}(\Omega)$ for a finite
$r>n+1$ ($\Omega$ has finite measure). The last map is compact: functions in the unit ball of $C^{0,\gamma}$ are bounded by $1$ and
uniformly Hölder, so by the Arzelà–Ascoli theorem their restrictions to the compact set
$\overline\Omega$ form a totally bounded set for the supremum norm, which bounds the
$L^\infty(\Omega)$ norm.

## Fidelity

Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed.,
Theorem 7.26 (ii), p. 171, state for $C^{0,1}$ domains that $W^{1,p}$ is compactly embedded in
$C^{0,\beta}(\overline\Omega)$ for every $\beta<1-d/p$ when $d< p<\infty$, $d$ the dimension
($d=n+1$ here). This note proves less in one respect, compactness into $L^\infty(\Omega)$, which is
weaker than compactness into $C^0(\overline\Omega)$, the case $\beta=0$; it is the case used for
Ehrling's inequality. It includes $p=\infty$, which the theorem of Gilbarg and Trudinger does not
state.

The domains here are also narrower than Gilbarg and Trudinger's. Their class $C^{0,1}$ (§6.2,
p. 94) asks for a bi-Lipschitz map flattening the boundary near each boundary point. Here
[[Lipschitz-Boundary]] asks that, after a rigid motion, $\Omega$ coincide near each boundary point
with the region above the graph of a Lipschitz function. Every such domain is in $C^{0,1}$, but not
conversely: the image of a disk under the bi-Lipschitz spiral map
$re^{i\theta}\mapsto re^{i(\theta+\log r)}$ of the plane is in $C^{0,1}$, yet near the origin its
boundary meets every line through $0$ infinitely often, so it is not locally a graph over any
direction. The theorem is therefore proved only for bounded domains with locally Lipschitz-graph
boundary.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact`

**Lean:** `AnalysisBase.Sobolev.exists_isCompactOperator_valueTop_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzMorreyCompact`

```lean
AnalysisBase.Sobolev.exists_isCompactOperator_valueTop_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)]
  (hp : ↑(n + 1) < p) :
  ∃ T,
    IsCompactOperator ⇑T ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        ↑↑(T u) =ᵐ[MeasureTheory.volume.restrict ↑Ω] ↑↑(TauCeti.W1p.value u)
```

**Proof record:** [[Lipschitz-Domain-Compact-Embedding-Linfty.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
