---
type: "theorem"
title: "Uniqueness of weak time derivatives on the cylinder"
summary: "Two weak time derivatives of the same cylinder function agree almost everywhere."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv.unique"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-WEAK-TIME-DERIVATIVE-UNIQUE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$ and $T\in\mathbb R$. If $g_1$ and $g_2$ are both
[[Cylinder-Weak-Derivatives|weak time derivatives]] of the same $f$ on the cylinder, then
$g_1=g_2$ almost everywhere for the [[Cylinder-Measure]].

## Why it matters

Uniqueness makes the weak time derivative a well-defined almost-everywhere class, so the
time component of a [[Cylinder-Sobolev-Space|Sobolev jet]] is determined by its value.

## Proof idea

Subtracting the two integration-by-parts identities gives
$\int(g_1-g_2)\varphi=0$ for every test vanishing at both time faces. The difference is
integrable, because the weak-derivative relation includes integrability, so
[[Cylinder-Fundamental-Lemma]] applies.

## Fidelity

Brezis, §9.1, printed p. 263, footnote 2, notes uniqueness of weak derivatives, using
Corollary 4.24, printed p. 110. The test class is that of [[Cylinder-Weak-Derivatives]]: time
tests vanish at both faces. Each weak-derivative premise includes integrability of both
functions. All real $T$ are allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv.unique`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv.unique {d : ℕ} {T : ℝ}
  {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
  (h₁ : AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g₁)
  (h₂ : AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g₂) :
  g₁ =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] g₂
```

**Proof record:** [[Cylinder-Weak-Time-Derivative-Unique.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->
