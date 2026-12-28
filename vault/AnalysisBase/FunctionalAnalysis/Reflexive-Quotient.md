---
type: "theorem"
title: "Reflexivity of Quotient Spaces"
summary: "The quotient of a reflexive real normed space by a closed linear subspace is reflexive."
tags: ["analysis", "functional-analysis", "quotient-spaces", "reflexivity"]
aliases: ["Brezis Proposition 11.11"]
lean: ["AnalysisBase.FunctionalAnalysis.reflexive_quotient"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Quotients"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a reflexive real normed space (meaning the canonical embedding $E \to E''$ is surjective) and let $M \subseteq E$ be a closed linear subspace. Then the quotient space $E / M$ is reflexive (the canonical embedding $E / M \to (E / M)''$ is surjective).

## Why it matters

Along with closed subspaces and duals, quotients preserve reflexivity, ensuring that factor spaces such as $W^{1,p} / \mathbb{R}$ inherit weak compactness and direct-method existence theorems.

## Proof idea

Given $\Phi \in (E / M)''$, transport it via the linear isometry $e : (E / M)' \simeq_{\mathrm{li}} M^\perp$ to a continuous linear functional $\Phi \circ e^{-1}$ on $M^\perp \subseteq E'$. Extend this functional by Hahn–Banach to $\Psi \in E''$. By reflexivity of $E$, $\Psi$ is evaluation at some $x \in E$, and then $\Phi$ is evaluation at the coset $[x] \in E / M$.

## Fidelity

This is Brezis (2011), Proposition 11.11, printed p. 355. Completeness `[CompleteSpace E]` is omitted because reflexivity is stated directly as surjectivity of `NormedSpace.inclusionInDoubleDual ℝ E` and the Hahn–Banach proof does not use completeness. Vacuity check: holds for any reflexive real normed space $E$ and closed subspace $M$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Quotients`

**Lean:** `AnalysisBase.FunctionalAnalysis.reflexive_quotient`, in `AnalysisBase.FunctionalAnalysis.Quotients`

```lean
AnalysisBase.FunctionalAnalysis.reflexive_quotient.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (hE : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E))
  (M : Submodule ℝ E) (hM : IsClosed ↑M) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (E ⧸ M))
```

**Proof record:** [[Reflexive-Quotient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
