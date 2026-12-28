---
type: "theorem"
title: "Cube-to-torus transfer preserves $L^p$ membership"
summary: "A function belongs to $L^p([0, 1)^d; E)$ if and only if its torus transfer belongs to $L^p(\\mathbb{T}^d; E)$."
tags: ["analysis", "domains", "torus", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_memLp_iff"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a normed abelian group, let $f : \mathbb{R}^d \to E$, and let $p \in [0, \infty]$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $f$ belongs to $L^p(\mathbb{T}^d; E)$ with respect to [[Torus-Measure|normalized Haar measure]] if and only if $f$ belongs to $L^p([0, 1)^d; E)$ with respect to Lebesgue measure restricted to $[0, 1)^d$.

## Why it matters

Transfers `MemLp` hypotheses and conclusions between the unit cube and the torus across all exponents $0 \le p \le \infty$.

## Proof idea

Follows directly from `MeasurableEmbedding.memLp_map_measure_iff` for the measure-preserving measurable embedding given by the coordinate torus section.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: holds for all $d \in \mathbb{N}$ and all $p \in [0, \infty]$, including both measurability and finite `eLpNorm` in `MemLp`.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_memLp_iff`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_memLp_iff.{u_1} {d : ℕ} {E : Type u_1} [NormedAddCommGroup E]
  (f : (Fin d → ℝ) → E) (p : ENNReal) :
  MeasureTheory.MemLp (AnalysisBase.Domains.cubeToTorus f) p (AnalysisBase.Domains.torusMeasure d) ↔
    MeasureTheory.MemLp f p (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))
```

**Proof record:** [[Cube-Torus-Lp-Membership.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
