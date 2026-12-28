---
type: "theorem"
title: "Reflexivity of the cylinder Sobolev graph"
summary: "For 1 < p < ∞ the canonical embedding of the cylinder Sobolev graph into its double dual is surjective."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.sobolevGraph_reflexive"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-SOBOLEV-REFLEXIVE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ and $1 < p < \infty$. The canonical map
$W\to W^{**}$ from the [[Cylinder-Sobolev-Space|cylinder Sobolev graph]] to its double
strong dual is surjective, with derivatives in $L^p$ of the
[[Cylinder-Measure|cylinder measure]], so $W$ is reflexive.

## Why it matters

Reflexivity gives weak compactness of bounded sets, which is the basis of the direct
method and of variational-inequality existence results on the cylinder.

## Proof idea

Each factor $L^p(\mu_{d,T})$ is reflexive for $1<p<\infty$ ([[Lp-Reflexive]]); a finite
product of reflexive spaces is reflexive ([[Reflexive-Finite-Product]]); and the graph is a closed
subspace ([[Cylinder-Weak-Graph-Closed]]) of that product, hence reflexive
([[Reflexive-Closed-Subspace]]).

## Fidelity

Brezis, Proposition 9.1, printed p. 264, states that $W^{1,p}$ is reflexive for
$1 < p < \infty$, by the same closed-subspace argument. The exponent hypotheses are explicit:
`1 < p` and `p ≠ ⊤`. Reflexivity is stated as surjectivity of
`NormedSpace.inclusionInDoubleDual`, the project's convention. All real $T$ are allowed; when $T\le0$ the cylinder measure is zero and the statement holds trivially. The exponent condition `Fact (1 ≤ p)` includes $p=\infty$. At $p = \infty$ the theorem fails for $T > 0$ (compare Brezis 2011, Proposition 9.1, printed p. 264, and Proposition 3.20, printed p. 70): the closed subspace of spatially constant elements in `SobolevGraph d T ⊤` vanishing at $t = 0$ is isomorphic via $\partial_t$ to $L^\infty(0, T)$, which is not reflexive.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.sobolevGraph_reflexive`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.sobolevGraph_reflexive (d : ℕ) (T : ℝ) (p : ENNReal) [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ ⊤) :
  Function.Surjective
    ⇑(NormedSpace.inclusionInDoubleDual ℝ (AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p))
```

**Proof record:** [[Cylinder-Sobolev-Reflexive.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
