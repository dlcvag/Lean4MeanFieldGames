---
type: "theorem"
title: "Cube-to-torus transfer preserves almost-everywhere equality"
summary: "Two coordinate functions agree almost everywhere on $[0, 1)^d$ if and only if their torus transfers agree almost everywhere on $\\mathbb{T}^d$."
tags: ["analysis", "domains", "torus", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_ae_eq_iff"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type, and let $f, g : \mathbb{R}^d \to E$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfers]] of $f$ and $g$ agree almost everywhere with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$ if and only if $f$ and $g$ agree almost everywhere with respect to Lebesgue measure restricted to $[0, 1)^d$.

## Why it matters

Ensures that `cubeToTorus` respects and reflects almost-everywhere equivalence classes between the cube and the torus.

## Proof idea

Specializes `cubeToTorus_ae_iff` to the pair function $x \mapsto (f(x), g(x))$ and the equality predicate $(y_1, y_2) \mapsto y_1 = y_2$.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: holds for all $d \in \mathbb{N}$, arbitrary target types $E$, and arbitrary functions $f, g$.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_ae_eq_iff`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_ae_eq_iff.{u_1} {d : ℕ} {E : Type u_1} (f g : (Fin d → ℝ) → E) :
  AnalysisBase.Domains.cubeToTorus f =ᵐ[AnalysisBase.Domains.torusMeasure d]
      AnalysisBase.Domains.cubeToTorus g ↔
    f =ᵐ[MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1)] g
```

**Proof record:** [[Cube-Torus-AE-Equality.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
