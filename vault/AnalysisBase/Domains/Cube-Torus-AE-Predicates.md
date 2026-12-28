---
type: "theorem"
title: "Cube-to-torus transfer preserves almost-everywhere predicates"
summary: "A pointwise predicate holds almost everywhere on $[0, 1)^d$ if and only if it holds almost everywhere for the torus transfer on $\\mathbb{T}^d$."
tags: ["analysis", "domains", "torus", "measure-theory", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_ae_iff"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type, let $f : \mathbb{R}^d \to E$, and let $P : E \to \mathrm{Prop}$. Then $P(\operatorname{cubeToTorus}(f)(x))$ holds for almost every $x \in \mathbb{T}^d$ with respect to [[Torus-Measure|normalized Haar measure]] (using [[Cube-To-Torus-Transfer]]) if and only if $P(f(x))$ holds for almost every $x \in [0, 1)^d$ with respect to restricted Lebesgue measure.

## Why it matters

Transports pointwise almost-everywhere constraints (such as nonnegativity of densities or bounds on functions) between the cube and the torus without requiring measurability or periodicity.

## Proof idea

Follows from `MeasurableEmbedding.ae_map_iff` for the measure-preserving measurable embedding given by the coordinate torus section.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: holds for any type $E$, any function $f$, and any predicate $P$, with no hidden hypotheses.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_ae_iff`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_ae_iff.{u_1} {d : ℕ} {E : Type u_1} (f : (Fin d → ℝ) → E)
  (P : E → Prop) :
  (∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
      P (AnalysisBase.Domains.cubeToTorus f x)) ↔
    ∀ᵐ (x : Fin d → ℝ) ∂MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1), P (f x)
```

**Proof record:** [[Cube-Torus-AE-Predicates.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
