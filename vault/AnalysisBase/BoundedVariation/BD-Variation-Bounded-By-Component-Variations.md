---
type: "theorem"
title: "Total deformation is at most the sum of the component variations"
summary: "The total deformation of an integrable field is at most the sum of the total variations of its components."
tags: ["analysis", "bounded-variation", "bounded-deformation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ and $u\in L^1(\Omega;\mathbb R^d)$. Then
$$
\lvert\varepsilon(u)\rvert(\Omega)\le\sum_{i=1}^dV_\Omega(u_i),
$$
with the total deformation of [[Bounded-Deformation]] and the variation $V_\Omega$ of [[Bounded-Variation]].

## Why it matters

It compares BD with BV and gives the inclusion $BV(\Omega;\mathbb R^d)\subseteq BD(\Omega)$, [[BD-Contains-BV]].

## Proof idea

For a tensor test $\Phi$, its $i$th row $(\Phi_{i1},\dots,\Phi_{id})$ is a $C^1$ vector field of Euclidean norm at most one with compact support in $\Omega$, and $\sum_j\partial_j\Phi_{ij}$ is its divergence. So the pairing is a sum of BV pairings, each at most $V_\Omega(u_i)$.

## Fidelity

This note is a project lemma: no source in `literature/` prints it, and its proof is the one sketched above. Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Calls $BD$ larger than $BV^N$ (p. 8), which this bound makes quantitative. The constant one in front of the sum is not optimal but suffices. No openness is needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_le_sum_variation {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω)) :
  AnalysisBase.BoundedVariation.deformationVariation Ω u ≤
    ∑ i, AnalysisBase.BoundedVariation.variation Ω fun x => (u x).ofLp i
```

**Proof record:** [[BD-Variation-Bounded-By-Component-Variations.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
