---
type: "theorem"
title: "Quotient pullback followed by cube-to-torus transfer is the identity"
summary: "Pulling any torus function back to $\\mathbb{R}^d$ via the quotient map and transferring it back to $\\mathbb{T}^d$ recovers the original function pointwise."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_quotient"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a type, and let $f : \mathbb{T}^d \to E$. Pulling $f$ back to coordinate space $\mathbb{R}^d$ via the [[Torus-Measure|torus quotient map]] $q$ and applying the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] recovers $f$ pointwise:
$$
\operatorname{cubeToTorus}(x \mapsto f(q(x))) = f.
$$

## Why it matters

Certifies that the quotient pullback is a right inverse to `cubeToTorus`, enabling the construction of periodic coordinate representatives for arbitrary torus functions and Sobolev classes.

## Proof idea

Follows pointwise from the fact that `torusQuotient d (torusSection d x) = x` (`(cellEquiv d).symm_apply_apply x`).

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`. `cubeToTorus` is now in `AnalysisBase.Spec.Domains.CubeTorus` (moved unchanged on 23 November 2026), so a challenge can now be written; none is attached yet.

Vacuity check: unconditional pointwise identity for all $d \in \mathbb{N}$, arbitrary types $E$, and arbitrary functions $f : \mathbb{T}^d \to E$.

No source prints this result; it is a project lemma. The cited Brezis book is background only and prints no such statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_quotient`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_quotient.{u_1} {d : ℕ} {E : Type u_1}
  (f : UnitAddTorus (Fin d) → E) :
  (AnalysisBase.Domains.cubeToTorus fun x =>
      f (AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 x))) =
    f
```

**Proof record:** [[Cube-Torus-Quotient-Round-Trip.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
