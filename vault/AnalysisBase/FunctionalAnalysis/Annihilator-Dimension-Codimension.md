---
type: "theorem"
title: "Dimension and Codimension of Annihilators"
summary: "For a closed subspace M of a real Banach space E, M is finite-dimensional iff M^perp has finite codimension (with equal rank), and M has finite codimension iff M^perp is finite-dimensional (with equal rank)."
tags: ["analysis", "functional-analysis", "banach-spaces", "annihilators", "finite-dimensional"]
aliases: ["Brezis Proposition 11.13"]
lean: ["AnalysisBase.FunctionalAnalysis.annihilator_finiteDimensional_and_finrank_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real Banach space, let $M \subseteq E$ be a closed linear subspace, and let $M^\perp \subseteq E'$ be its annihilator ($f \in M^\perp \iff \forall x \in M,\; f(x) = 0$). Then:
- $M$ is finite-dimensional if and only if $E' / M^\perp$ is finite-dimensional, and $\operatorname{finrank}_{\mathbb{R}}(M) = \operatorname{finrank}_{\mathbb{R}}(E' / M^\perp)$;
- $E / M$ is finite-dimensional if and only if $M^\perp$ is finite-dimensional, and $\operatorname{finrank}_{\mathbb{R}}(E / M) = \operatorname{finrank}_{\mathbb{R}}(M^\perp)$.

The dimension equalities are the source's when the spaces are finite-dimensional. Here $\operatorname{finrank}$ follows Lean's convention that the finite rank of an infinite-dimensional space is $0$, so when the spaces in an equality are infinite-dimensional, which the first clause of each item shows happens to both at once, the equality reads $0=0$ and says nothing.

## Why it matters

This identifies finite-dimensionality and finite-codimensionality across duality, allowing index and codimension computations for closed subspaces to pass between $E$ and $E'$.

## Proof idea

Restriction yields a linear equivalence $E' / M^\perp \cong M'$ and pullback yields a linear equivalence $(E / M)' \cong M^\perp$. Combining these with the equivalence of finite-dimensionality (and equality of `finrank`) between any normed space and its continuous dual gives both statements.

## Fidelity

This is Brezis (2011), Proposition 11.13, printed p. 355. The annihilator `Mperp` is passed as an explicit submodule characterized by `hMperp : ∀ f, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0`, which applies to any definitional representation of $M^\perp$. Vacuity check: holds for any closed subspace $M$ of any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals`

**Lean:** `AnalysisBase.FunctionalAnalysis.annihilator_finiteDimensional_and_finrank_eq`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

```lean
AnalysisBase.FunctionalAnalysis.annihilator_finiteDimensional_and_finrank_eq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (M : Submodule ℝ E) (hM : IsClosed ↑M)
  (Mperp : Submodule ℝ (StrongDual ℝ E))
  (hMperp : ∀ (f : StrongDual ℝ E), f ∈ Mperp ↔ ∀ x ∈ M, f x = 0) :
  ((FiniteDimensional ℝ ↥M ↔ FiniteDimensional ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
      Module.finrank ℝ ↥M = Module.finrank ℝ (StrongDual ℝ E ⧸ Mperp)) ∧
    (FiniteDimensional ℝ (E ⧸ M) ↔ FiniteDimensional ℝ ↥Mperp) ∧
      Module.finrank ℝ (E ⧸ M) = Module.finrank ℝ ↥Mperp
```

**Proof record:** [[Annihilator-Dimension-Codimension.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
