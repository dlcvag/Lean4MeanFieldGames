---
type: "theorem"
title: "Representation of the symmetric gradient by measures"
summary: "A field has bounded deformation on an open set exactly when its symmetric gradient is a symmetric family of finite signed measures carried by the set."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationStructure"
task: "BD-DERIVATIVE-REPRESENTATION"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ be open and $u:\mathbb R^d\to\mathbb R^d$. Then $u\in BD(\Omega)$, in the sense of [[Bounded-Deformation]], if and only if there is a family $(\varepsilon_{ij})$ of signed measures that is the symmetric gradient of $u$ on $\Omega$, in the sense of [[BD-Derivative]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

It identifies the dual-supremum definition with Temam's: the strains are bounded measures. The trace theorem needs the measures.

## Proof idea

If the measures exist, each pairing is $-\sum_{ij}\int\Phi_{ij}\,d\varepsilon_{ij}$, bounded by $\sum_{ij}\lvert\varepsilon_{ij}\rvert(E)$. Conversely, for each pair $(i,j)$ the functional $\varphi\mapsto-\int_\Omega\tfrac12(u_i\partial_j\varphi+u_j\partial_i\varphi)$ on smooth tests supported in $\Omega$ is bounded by $\lvert\varepsilon(u)\rvert(\Omega)\,\lVert\varphi\rVert_\infty$: pair $u$ with the symmetric tensor $\varphi(e_i\otimes e_j+e_j\otimes e_i)/2$, whose Frobenius norm is at most $\lvert\varphi\rvert$. Hahn--Banach extends it to bounded continuous functions, a positive extension on $E\times[-1,1]$ and the positive Riesz--Markov theorem give a finite signed measure (the scalar form of the route of [[BV-Derivative]]), and restriction to $\Omega$ carries it by $\Omega$. Symmetry is imposed by choosing one measure for each unordered pair.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. The remark after Definition 1.1, p. 9, identifies $BD(\Omega)$ as the fields whose strains $\varepsilon_{ij}(u)$ are bounded measures; this note is the equivalence of that measure form with the dual-supremum definition of [[Bounded-Deformation]]. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. The library proves the BV analogue (`BV-Finite-Derivative-Representation`), whose route through Riesz representation should be reused.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationStructure`

**Lean:** `AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative`, in `AnalysisBase.BoundedVariation.DeformationStructure`

```lean
AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d} :
  AnalysisBase.BoundedVariation.MemBD Ω u ↔ ∃ ε, AnalysisBase.BoundedVariation.HasBDDerivative Ω u ε
```

**Proof record:** [[BD-Derivative-Representation.proof]]

## Lean dependencies

- [[BD-Derivative]]
- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
