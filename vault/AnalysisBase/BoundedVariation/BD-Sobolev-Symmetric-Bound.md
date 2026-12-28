---
type: "theorem"
title: "Total deformation of a Sobolev field is bounded by its symmetric gradient"
summary: "A field with an integrable weak gradient has total deformation at most the integral of the Frobenius norm of the symmetric part of the gradient."
tags: ["analysis", "bounded-variation", "bounded-deformation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$, let $u\in L^1(\Omega;\mathbb R^d)$, and let $G_{ij}\in L^1(\Omega)$ for $i,j=1,\dots,d$ satisfy, for every $C^\infty$ function $\varphi$ with compact support in $\Omega$,
$$
\int_\Omega u_i\,\partial_j\varphi\,dx=-\int_\Omega G_{ij}\,\varphi\,dx,
$$
so that $G_{ij}=\partial_ju_i$ weakly. Then
$$
\lvert\varepsilon(u)\rvert(\Omega)\le\int_\Omega\Bigl(\sum_{i,j=1}^d\Bigl(\frac{G_{ij}+G_{ji}}{2}\Bigr)^2\Bigr)^{1/2}dx,
$$
with the total deformation of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]]. The $C^\infty$ test functions with compact support in $\Omega$ are the smooth tests of [[BD-Derivative]].

## Why it matters

For smooth fields this is half of the identity $\lvert\varepsilon(u)\rvert(\Omega)=\int_\Omega\lvert\varepsilon(u)\rvert\,dx$, and it gives $W^{1,1}(\Omega;\mathbb R^d)\subseteq BD(\Omega)$ with the symmetric bound.

## Proof idea

Apply the weak identity to each component $\Phi_{ij}$ of a tensor test, use the symmetry of $\Phi$ to replace $G$ by its symmetric part, and use the Cauchy--Schwarz inequality with $\sum\Phi_{ij}^2\le1$ pointwise.

## Fidelity

This note is a project lemma: no source in `literature/` prints it, and its proof is the one sketched above. Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. States only the inclusion $W^{1,1}(\Omega)^N\subseteq BD(\Omega)$ (p. 12, [[BD-Sobolev-Inclusion]]), not this bound. The weak gradient is written out as hypotheses rather than through a $W^{1,1}$ predicate, which the library has only for scalar functions; the hypotheses are exactly $u\in W^{1,1}(\Omega;\mathbb R^d)$ with $\partial_ju_i=G_{ij}$. The weak identity is required only for $C^\infty$ tests, the class of the definition. The right side is an extended nonnegative integral, so it may be infinite only formally: with $G_{ij}$ integrable it is finite, which is [[BD-Sobolev-Inclusion]]. No openness is needed. The reverse inequality is not asserted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym {d : ℕ}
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
  AnalysisBase.BoundedVariation.deformationVariation Ω u ≤
    ∫⁻ (x : AnalysisBase.BoundedVariation.E d) in Ω,
      ENNReal.ofReal √(∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)
```

**Proof record:** [[BD-Sobolev-Symmetric-Bound.proof]]

## Lean dependencies

- [[BD-Derivative]]
- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
