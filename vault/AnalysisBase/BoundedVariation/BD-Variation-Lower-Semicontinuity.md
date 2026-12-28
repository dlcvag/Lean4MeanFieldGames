---
type: "theorem"
title: "Lower semicontinuity of total deformation"
summary: "Total deformation on an open set is lower semicontinuous under L1 convergence."
tags: ["analysis", "bounded-variation", "bounded-deformation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DeformationBasic"
task: "BD-ELEMENTARY"
sources: []
authored_by: "claude"
review: "agent"
---
## Statement

Let $\Omega\subseteq\mathbb R^d$ be open, let $u_n,v\in L^1(\Omega;\mathbb R^d)$ and suppose $\lVert u_n-v\rVert_{L^1(\Omega)}\to0$. Then
$$
\lvert\varepsilon(v)\rvert(\Omega)\le\liminf_{n\to\infty}\lvert\varepsilon(u_n)\rvert(\Omega)\quad\text{in }[0,\infty],
$$
in the sense of [[Bounded-Deformation]].

Here $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]].

## Why it matters

With the compact embedding it gives the direct method for functionals of linear growth in the strain, such as the Hencky plasticity functional, and it shows that limits of BD-bounded sequences are BD.

## Proof idea

For a fixed tensor field $\Phi$, each $\partial_j\Phi_{ij}$ is bounded with compact support in $\Omega$, so the pairing is continuous for $L^1(\Omega)$ convergence of each component. Each pairing is at most $\lvert\varepsilon(u_n)\rvert(\Omega)$; take the lower limit and then the supremum over $\Phi$.

## Fidelity

This note is a project lemma: no source in `literature/` prints it, and its proof is the one sketched above. Temam and Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), 7--21, proposed as `temamFunctionsBoundedDeformation1980` in `bibliography/proposed.bib`, with a copy in `literature/papers/TemamStrang1980/`; page numbers are the journal's. Uses lower semicontinuity of the strains without stating it, in Remark 2.4, p. 19, where a subsequence converges in $L^1$ and its strains converge weak-* in $M_1(\Omega)$. Temam states lower semicontinuity for weaker convergence (weak convergence in $L^1$, or in the sense of distributions); the $L^1$ convergence stated here is the case used with the compact embedding. The proof uses only convergence on compact subsets, but the $L^1(\Omega)$ form is stated because it is the one the chapter's other results produce.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DeformationBasic`

**Lean:** `AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous`, in `AnalysisBase.BoundedVariation.DeformationBasic`

```lean
AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : ℕ → AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  {v : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d}
  (hu : ∀ (n : ℕ), MeasureTheory.Integrable (u n) (MeasureTheory.volume.restrict Ω))
  (hv : MeasureTheory.Integrable v (MeasureTheory.volume.restrict Ω))
  (hconv :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (u n - v) 1 (MeasureTheory.volume.restrict Ω))
      Filter.atTop (nhds 0)) :
  AnalysisBase.BoundedVariation.deformationVariation Ω v ≤
    Filter.liminf (fun n => AnalysisBase.BoundedVariation.deformationVariation Ω (u n)) Filter.atTop
```

**Proof record:** [[BD-Variation-Lower-Semicontinuity.proof]]

## Lean dependencies

- [[Bounded-Deformation]]
- [[Bounded-Variation]]
<!-- generated:end -->
