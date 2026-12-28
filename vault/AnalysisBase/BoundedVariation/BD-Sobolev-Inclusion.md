---
type: "theorem"
title: "Sobolev fields have bounded deformation"
summary: "A field in L1 with integrable weak gradient belongs to BD."
tags: ["analysis", "bounded-variation", "bounded-deformation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBD_of_weakGradient"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$, let $u\in L^1(\Omega;\mathbb R^d)$, and let $G_{ij}\in L^1(\Omega)$ be the weak derivatives $\partial_ju_i$ on $\Omega$, in the sense of [[BD-Sobolev-Symmetric-Bound]]. Then $u\in BD(\Omega)$, in the sense of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]]. The $C^\infty$ test functions with compact support in $\Omega$ are the smooth tests of [[BD-Derivative]].

## Why it matters

It is the inclusion $W^{1,1}(\Omega;\mathbb R^d)\subseteq BD(\Omega)$. The inclusion is strict for $d\ge2$, by Ornstein's non-inequality, which is why BD is needed.

## Proof idea

By [[BD-Sobolev-Gradient-Bound]], and $\bigl(\sum G_{ij}^2\bigr)^{1/2}\le\sum\lvert G_{ij}\rvert$, which is integrable.

## Fidelity

Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. States on p. 12, after (1.15), that $BD(\Omega)$ contains $W^{1,1}(\Omega)^N$, with $W^{1,1}$ as in (1.16), and prints no proof. Temam's book *Mathematical Problems in Plasticity* (1985), Chapter II, is not in `literature/` and is not relied on. As in [[BD-Sobolev-Symmetric-Bound]], the weak gradient is written out. Strictness of the inclusion is not asserted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.memBD_of_weakGradient`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.memBD_of_weakGradient {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  {u : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  {G : Fin d → Fin d → AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω))
  (hG : ∀ (i j : Fin d), MeasureTheory.Integrable (G i j) (MeasureTheory.volume.restrict Ω))
  (hweak :
    ∀ (φ : AnalysisBase.BoundedVariation.SmoothTest d Ω) (i j : Fin d),
      ∫ (x : AnalysisBase.BoundedVariation.E d) in Ω,
          (u x).ofLp i * AnalysisBase.BoundedVariation.coordDeriv φ.val j x =
        -∫ (x : AnalysisBase.BoundedVariation.E d) in Ω, G i j x * φ.val x) :
  AnalysisBase.BoundedVariation.MemBD Ω u
```

**Proof record:** [[BD-Sobolev-Inclusion.proof]]

## Lean dependencies

- [[BD-Derivative]]
- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
