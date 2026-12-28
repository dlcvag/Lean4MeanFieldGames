---
type: "theorem"
title: "Cube-to-torus transfer commutes with composition"
summary: "Composing a coordinate function with any map commutes definitionally with the cube-to-torus transfer."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_comp"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ and $G$ be types, let $F : E \to G$, and let $f : \mathbb{R}^d \to E$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] commutes with post-composition:
$$
\operatorname{cubeToTorus}(F \circ f) = F \circ \operatorname{cubeToTorus}(f).
$$

## Why it matters

Simplifies transferring nonlinear compositions (such as Nemytskii operators, norms, or truncations) between the cube and the torus.

## Proof idea

Holds by reflexivity (`rfl`) from the definition of `cubeToTorus`.

## Fidelity

Project bridge lemma in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: unconditional definitional equality for all types $E, G$ and functions $F, f$.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_comp`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_comp.{u_1, u_2} {d : ℕ} {E : Type u_1} {G : Type u_2} (F : E → G)
  (f : (Fin d → ℝ) → E) :
  AnalysisBase.Domains.cubeToTorus (F ∘ f) = F ∘ AnalysisBase.Domains.cubeToTorus f
```

**Proof record:** [[Cube-Torus-Composition.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
<!-- generated:end -->
