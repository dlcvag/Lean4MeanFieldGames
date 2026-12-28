---
type: "theorem"
title: "Equivalence of Strong and Weak Continuity for Linear Operators"
summary: "A linear operator between real Banach spaces is continuous in the norm topologies if and only if it is continuous in the weak topologies."
tags: ["analysis", "functional-analysis", "banach-spaces", "weak-topology"]
aliases: ["Brezis Theorem 3.10"]
lean: ["AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.KreinSmulian"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real Banach spaces and let $T : E \to F$ be a linear operator. Then $T$ is continuous for the norm topologies on $E$ and $F$ if and only if $T$ is continuous from $(E, \sigma(E, E'))$ to $(F, \sigma(F, F'))$.

## Why it matters

This shows that bounded linear operators automatically preserve weak convergence and weak continuity, and conversely that weak-to-weak continuity already implies norm boundedness between Banach spaces.

## Proof idea

If $T$ is norm-continuous, then for every $g \in F'$, $g \circ T \in E'$, so $T$ is weakly continuous (`WeakSpace.map`). Conversely, if $T$ is weakly continuous, whenever $u_n \to x$ and $T u_n \to y$ in norm, weak continuity forces $T u_n \rightharpoonup T x$ and $T u_n \rightharpoonup y$, hence $y = T x$ by Hausdorffness of the weak topology; the closed graph theorem then yields norm continuity of $T$.

## Fidelity

This is Brezis (2011), Theorem 3.10, printed pp. 61–62. Weak continuity is written via Mathlib's `WeakSpace` and `toWeakSpace`. Vacuity check: holds for any linear map `T : E →ₗ[ℝ] F` between real Banach spaces, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.KreinSmulian`

**Lean:** `AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear`, in `AnalysisBase.FunctionalAnalysis.KreinSmulian`

```lean
AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (T : E →ₗ[ℝ] F) :
  Continuous ⇑T ↔ Continuous fun x => (toWeakSpace ℝ F) (T ((toWeakSpace ℝ E).symm x))
```

**Proof record:** [[Weak-Strong-Continuity-Linear.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
