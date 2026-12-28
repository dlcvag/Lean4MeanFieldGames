---
type: "theorem"
title: "Total deformation of a Sobolev field is bounded by its gradient"
summary: "A field with an integrable weak gradient has total deformation at most the integral of the Frobenius norm of its gradient."
tags: ["analysis", "bounded-variation", "bounded-deformation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_grad"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Under the hypotheses of [[BD-Sobolev-Symmetric-Bound]], with $G_{ij}=\partial_ju_i$ weakly on $\Omega$,
$$
\lvert\varepsilon(u)\rvert(\Omega)\le\int_\Omega\Bigl(\sum_{i,j=1}^dG_{ij}^2\Bigr)^{1/2}dx=\int_\Omega\lvert\nabla u\rvert\,dx,
$$
with the total deformation of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]]. The $C^\infty$ test functions with compact support in $\Omega$ are the smooth tests of [[BD-Derivative]].

## Why it matters

It is the inequality $\lvert Eu\rvert(\Omega)\le\int_\Omega\lvert\nabla u\rvert$ for $W^{1,1}$ fields, in the form most often quoted.

## Proof idea

The Frobenius norm of the symmetric part of a matrix is at most that of the matrix, by $((a+b)/2)^2\le(a^2+b^2)/2$; apply [[BD-Sobolev-Symmetric-Bound]].

## Fidelity

This note is a project lemma: no source in `literature/` prints it, and its proof is the one sketched above. Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. States only the inclusion $W^{1,1}(\Omega)^N\subseteq BD(\Omega)$ (p. 12, [[BD-Sobolev-Inclusion]]), not this bound. The norm of $\nabla u$ is the Frobenius (Hilbert--Schmidt) norm, matching the Frobenius norm used on test fields. With the operator norm the inequality would fail in general, by a factor up to $\sqrt d$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_grad`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_grad {d : ℕ}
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
    ∫⁻ (x : AnalysisBase.BoundedVariation.E d) in Ω, ENNReal.ofReal √(∑ i, ∑ j, G i j x ^ 2)
```

**Proof record:** [[BD-Sobolev-Gradient-Bound.proof]]

## Lean dependencies

- [[BD-Derivative]]
- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
