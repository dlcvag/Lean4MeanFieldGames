---
type: "theorem"
title: "Finite-Dimensionality of a Normed Space and Its Dual"
summary: "A real normed space is finite-dimensional if and only if its continuous dual is finite-dimensional, and both have the same finite rank."
tags: ["analysis", "functional-analysis", "finite-dimensional"]
aliases: ["Brezis Proposition 11.3"]
lean: ["AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space with continuous dual $E'$. Then $E$ is finite-dimensional if and only if $E'$ is finite-dimensional, and in all cases

$$\operatorname{finrank}_{\mathbb{R}}(E') = \operatorname{finrank}_{\mathbb{R}}(E).$$

When $E$ is finite-dimensional this is the source's equality of dimensions. Here $\operatorname{finrank}$ follows Lean's convention that the finite rank of an infinite-dimensional space is $0$, so when $E$ is infinite-dimensional, and hence so is $E'$, the equality reads $0=0$ and says nothing.

## Why it matters

This basic duality fact links finite-dimensionality (and exact dimension) of a normed space to that of its topological dual, and is used throughout Fredholm and complementation theory.

## Proof idea

If $E$ is finite-dimensional, every linear functional is continuous, so $E' \cong E^*$ is finite-dimensional of the same dimension. Conversely, if $E'$ is finite-dimensional, then $E''$ is finite-dimensional, and the canonical isometric injection $E \hookrightarrow E''$ forces $E$ to be finite-dimensional. When both are infinite-dimensional, Mathlib's `Module.finrank` is $0$ for both.

## Fidelity

This is Brezis (2011), Proposition 11.3, printed p. 349, generalized from a Banach space to any real normed space $E$ since completeness is not needed for the isometric inclusion $E \hookrightarrow E''$. Note that `Module.finrank` returns $0$ for infinite-dimensional spaces, which still satisfies the equality. Vacuity check: holds for every real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.FiniteCodimension`

**Lean:** `AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

```lean
AnalysisBase.FunctionalAnalysis.finiteDimensional_dual_iff.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] :
  (FiniteDimensional ℝ E ↔ FiniteDimensional ℝ (StrongDual ℝ E)) ∧
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E
```

**Proof record:** [[Finite-Dimensional-Dual-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
