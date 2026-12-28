---
type: "theorem"
title: "Dimension and Codimension of Preannihilators"
summary: "For a closed subspace N of E', N is finite-dimensional iff N^perp has finite codimension (with equal rank), and if N has finite codimension then N^perp is finite-dimensional with rank at most codim(N)."
tags: ["analysis", "functional-analysis", "banach-spaces", "annihilators", "finite-dimensional"]
aliases: ["Brezis Proposition 11.14"]
lean: ["AnalysisBase.FunctionalAnalysis.preannihilator_finiteDimensional_and_finrank_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real Banach space, let $N \subseteq E'$ be a closed linear subspace of the continuous dual, and let $N^\perp \subseteq E$ be its preannihilator ($x \in N^\perp \iff \forall f \in N,\; f(x) = 0$). Then:
- $N$ is finite-dimensional if and only if $E / N^\perp$ is finite-dimensional, and $\operatorname{finrank}_{\mathbb{R}}(N) = \operatorname{finrank}_{\mathbb{R}}(E / N^\perp)$;
- if $E' / N$ is finite-dimensional, then $N^\perp$ is finite-dimensional and $\operatorname{finrank}_{\mathbb{R}}(N^\perp) \le \operatorname{finrank}_{\mathbb{R}}(E' / N)$.

The equality and the inequality are the source's when the spaces involved are finite-dimensional. Here $\operatorname{finrank}$ follows Lean's convention that the finite rank of an infinite-dimensional space is $0$, so when the spaces in the equality are infinite-dimensional, which the first clause shows happens to both at once, it reads $0=0$ and says nothing.

## Why it matters

This dualizes the dimension–codimension identities to subspaces of $E'$, showing that while finite dimension always matches codimension of the preannihilator, finite codimension in $E'$ bounds $\dim N^\perp$ from above (with strict inequality possible in non-reflexive spaces).

## Proof idea

Evaluation induces injective linear maps $E / N^\perp \hookrightarrow N^*$ and $N \hookrightarrow (E / N^\perp)^*$, giving the first equivalence and equality of `finrank`. Similarly, canonical evaluation induces an injective linear map $N^\perp \hookrightarrow (E' / N)^*$, which proves the second assertion when $E' / N$ is finite-dimensional.

## Fidelity

This is Brezis (2011), Proposition 11.14, printed p. 356. The preannihilator `Nperp` is passed as an explicit submodule characterized by `hNperp : ∀ x, x ∈ Nperp ↔ ∀ f ∈ N, f x = 0`. Vacuity check: holds for any closed subspace $N$ of `StrongDual ℝ E` for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals`

**Lean:** `AnalysisBase.FunctionalAnalysis.preannihilator_finiteDimensional_and_finrank_eq`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

```lean
AnalysisBase.FunctionalAnalysis.preannihilator_finiteDimensional_and_finrank_eq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (N : Submodule ℝ (StrongDual ℝ E))
  (hN : IsClosed ↑N) (Nperp : Submodule ℝ E) (hNperp : ∀ (x : E), x ∈ Nperp ↔ ∀ f ∈ N, f x = 0) :
  ((FiniteDimensional ℝ ↥N ↔ FiniteDimensional ℝ (E ⧸ Nperp)) ∧
      Module.finrank ℝ ↥N = Module.finrank ℝ (E ⧸ Nperp)) ∧
    (FiniteDimensional ℝ (StrongDual ℝ E ⧸ N) →
      FiniteDimensional ℝ ↥Nperp ∧ Module.finrank ℝ ↥Nperp ≤ Module.finrank ℝ (StrongDual ℝ E ⧸ N))
```

**Proof record:** [[Preannihilator-Dimension-Codimension.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
