---
type: "theorem"
title: "Cube-to-torus transfer commutes with pointwise multiplication"
summary: "Transferring a pointwise product of coordinate functions to the torus equals the pointwise product of their transfers."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_mul"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type equipped with multiplication, and let $f, g : \mathbb{R}^d \to E$. Then the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of the pointwise product equals the pointwise product of the transfers:
$$
\operatorname{cubeToTorus}(x \mapsto f(x) g(x)) = (x \mapsto \operatorname{cubeToTorus}(f)(x) \, \operatorname{cubeToTorus}(g)(x)).
$$

## Why it matters

Used to transport products of functions and test functions (for example in weak-derivative pairings) between the cube and the torus.

## Proof idea

Holds by reflexivity (`rfl`) from the definition of `cubeToTorus`.

## Fidelity

Project bridge lemma in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: unconditional definitional equality for any type $E$ with `[Mul E]`.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_mul`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_mul.{u_1} {d : ℕ} {E : Type u_1} [Mul E] (f g : (Fin d → ℝ) → E) :
  (AnalysisBase.Domains.cubeToTorus fun x => f x * g x) = fun x =>
    AnalysisBase.Domains.cubeToTorus f x * AnalysisBase.Domains.cubeToTorus g x
```

**Proof record:** [[Cube-Torus-Pointwise-Product.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
<!-- generated:end -->
