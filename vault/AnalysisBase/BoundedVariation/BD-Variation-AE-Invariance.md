---
type: "theorem"
title: "Almost-everywhere invariance of total deformation"
summary: "Fields equal almost everywhere on the domain have the same total deformation."
tags: ["analysis", "bounded-variation", "bounded-deformation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_congr_ae"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ and let $u,v:\mathbb R^d\to\mathbb R^d$ agree almost everywhere on $\Omega$. Then $\lvert\varepsilon(u)\rvert(\Omega)=\lvert\varepsilon(v)\rvert(\Omega)$, in the sense of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

It makes the total deformation a function on $L^1$ classes, so BD is a space of classes as in the source.

## Proof idea

Each pairing integrates over $\Omega$ with Lebesgue measure, so its integrand changes only on a null set.

## Fidelity

This note is a project lemma: no source in `literature/` prints it, and its proof is the one sketched above. Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Works with $u\in L^1(\Omega)^N$, that is with classes (Definition 1.1, p. 9). Temam works with classes in $L^1$ throughout; this records that the ambient-representative definition respects that. No openness or integrability is needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_congr_ae`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_congr_ae {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {u v : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (h : u =ᵐ[MeasureTheory.volume.restrict Ω] v) :
  AnalysisBase.BoundedVariation.deformationVariation Ω u =
    AnalysisBase.BoundedVariation.deformationVariation Ω v
```

**Proof record:** [[BD-Variation-AE-Invariance.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
