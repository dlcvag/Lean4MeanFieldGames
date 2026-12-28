---
type: "theorem"
title: "Cube-to-torus transfer preserves integrability"
summary: "A coordinate function is integrable on $[0, 1)^d$ if and only if its torus transfer is integrable on $\\mathbb{T}^d$."
tags: ["analysis", "domains", "torus", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_integrable_iff"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a normed abelian group, and let $f : \mathbb{R}^d \to E$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $f$ is integrable with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$ if and only if $f$ is integrable with respect to Lebesgue measure restricted to $[0, 1)^d$.

## Why it matters

Certifies genuine integrability before applying `cubeToTorus_integral` to Bochner integrals on the cube and torus.

## Proof idea

Follows from `MeasurePreserving.integrable_comp_emb` for the measure-preserving measurable embedding given by the coordinate torus section.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: holds for all $d \in \mathbb{N}$ and arbitrary normed abelian groups $E$, with no periodicity assumption.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_integrable_iff`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_integrable_iff.{u_1} {d : ℕ} {E : Type u_1} [NormedAddCommGroup E]
  (f : (Fin d → ℝ) → E) :
  MeasureTheory.Integrable (AnalysisBase.Domains.cubeToTorus f)
      (AnalysisBase.Domains.torusMeasure d) ↔
    MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))
```

**Proof record:** [[Cube-Torus-Integrability.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
