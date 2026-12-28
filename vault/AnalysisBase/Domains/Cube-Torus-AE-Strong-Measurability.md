---
type: "theorem"
title: "Cube-to-torus transfer preserves almost-everywhere strong measurability"
summary: "A coordinate function is almost-everywhere strongly measurable on $[0, 1)^d$ if and only if its torus transfer is almost-everywhere strongly measurable on $\\mathbb{T}^d$."
tags: ["analysis", "domains", "torus", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_aestronglyMeasurable_iff"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a topological space, and let $f : \mathbb{R}^d \to E$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $f$ is almost-everywhere strongly measurable with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$ if and only if $f$ is almost-everywhere strongly measurable with respect to Lebesgue measure restricted to $[0, 1)^d$.

## Why it matters

Establishes equivalence of measurability between cube and torus models without periodicity or target separation assumptions.

## Proof idea

Follows from `MeasurableEmbedding.aestronglyMeasurable_map_iff` applied to the measure-preserving measurable embedding given by the coordinate torus section.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: holds for arbitrary topological targets $E$ and all $d \in \mathbb{N}$; `AEStronglyMeasurable` is Mathlib's standard measurability predicate.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_aestronglyMeasurable_iff`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_aestronglyMeasurable_iff.{u_1} {d : ℕ} {E : Type u_1}
  [TopologicalSpace E] (f : (Fin d → ℝ) → E) :
  MeasureTheory.AEStronglyMeasurable (AnalysisBase.Domains.cubeToTorus f)
      (AnalysisBase.Domains.torusMeasure d) ↔
    MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))
```

**Proof record:** [[Cube-Torus-AE-Strong-Measurability.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
