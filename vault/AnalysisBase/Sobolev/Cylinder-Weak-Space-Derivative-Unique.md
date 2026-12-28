---
type: "theorem"
title: "Uniqueness of weak spatial derivatives on the cylinder"
summary: "Two weak spatial derivatives in the same coordinate direction of one cylinder function agree almost everywhere."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv.unique"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-WEAK-SPACE-DERIVATIVE-UNIQUE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ and $i\in\{1,\dots,d\}$. If $g_1$ and $g_2$
are both [[Cylinder-Weak-Derivatives|weak spatial derivatives]] of $f$ in direction $i$ on the
cylinder, then $g_1=g_2$ almost everywhere for the [[Cylinder-Measure]].

## Why it matters

Uniqueness makes each spatial component of a [[Cylinder-Sobolev-Space|Sobolev jet]] a
well-defined class determined by its value.

## Proof idea

Subtracting the two identities gives $\int(g_1-g_2)\varphi=0$ for every periodic $C^1$
test, in particular for those vanishing at both time faces, so
[[Cylinder-Fundamental-Lemma]] applies to the integrable difference.

## Fidelity

Brezis, §9.1, printed p. 263, footnote 2, and Corollary 4.24, printed p. 110. Spatial tests
have no time-face restriction, so the hypothesis is stronger than needed; the proof only uses
interior-time tests. Integrability is part of each premise. All real $T$ are allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv.unique`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv.unique {d : ℕ} {T : ℝ} {i : Fin d}
  {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
  (h₁ : AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g₁)
  (h₂ : AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g₂) :
  g₁ =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] g₂
```

**Proof record:** [[Cylinder-Weak-Space-Derivative-Unique.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->
