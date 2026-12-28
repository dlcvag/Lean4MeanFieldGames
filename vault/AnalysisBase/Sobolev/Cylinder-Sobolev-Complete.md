---
type: "theorem"
title: "Completeness of the cylinder Sobolev graph"
summary: "The cylinder Sobolev graph is complete in its maximum graph norm for every 1 ≤ p ≤ ∞."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.sobolevGraph_complete"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-SOBOLEV-COMPLETE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For $d\in\mathbb N$, $T\in\mathbb R$ and $1\le p\le\infty$, the
[[Cylinder-Sobolev-Space|cylinder Sobolev graph]] $W=\operatorname{SobolevGraph}(d,T,p)$ is a
complete metric space in its inherited norm
$\max(\|u\|_p,\|u_t\|_p,\max_i\|u_i\|_p)$, with norms in $L^p$ of the
[[Cylinder-Measure|cylinder measure]]. Hence it is a real Banach space.

## Why it matters

Completeness is needed for every variational and fixed-point argument on the cylinder,
and for the reflexivity statement [[Cylinder-Sobolev-Reflexive]].

## Proof idea

A finite product of the complete spaces $L^p(\mu_{d,T})$ is complete, and
[[Cylinder-Weak-Graph-Closed]] shows that the graph is a closed subspace of it.

## Fidelity

In Lean this is an `instance` of `CompleteSpace`, not a named theorem with a different
statement; the challenge restates the instance with the same name and type. Brezis,
Proposition 9.1, printed p. 264, is the source argument, adapted to the periodic cylinder and to
the equivalent maximum norm. All real $T$ are allowed; when $T\le0$ the cylinder measure is zero and the statement holds trivially. The exponent condition `Fact (1 ≤ p)` includes $p=\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.sobolevGraph_complete`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.sobolevGraph_complete (d : ℕ) (T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
  CompleteSpace (AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p)
```

**Proof record:** [[Cylinder-Sobolev-Complete.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
