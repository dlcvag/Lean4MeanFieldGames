---
type: "theorem"
title: "Fredholm Alternative for Compact Operators"
summary: "For a compact operator T on a real Banach space, I - T has finite-dimensional kernel, closed range equal to ker(I - T*)^perp, injectivity equivalent to surjectivity, and equal primal and dual nullities."
tags: ["analysis", "functional-analysis", "compact-operators", "fredholm"]
aliases: ["Brezis Theorem 6.6", "Fredholm Alternative"]
lean: ["AnalysisBase.FunctionalAnalysis.fredholm_alternative"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $T : E \to E$ be a compact continuous linear operator, with Banach adjoint $T^* : E' \to E'$. Then:
- $\ker(I - T)$ is finite-dimensional;
- $R(I - T)$ is closed in $E$ and $R(I - T) = \ker(I - T^*)^\perp$;
- $I - T$ is injective if and only if $I - T$ is surjective;
- $\dim \ker(I - T) = \dim \ker(I - T^*)$.

## Why it matters

The Fredholm alternative is the workhorse existence-and-uniqueness theorem for linear elliptic PDEs and integral equations: once an equation is recast as $(I - T) u = f$ with $T$ compact, uniqueness implies existence for every right-hand side.

## Proof idea

Compactness of $T$ makes the unit ball of $\ker(I - T)$ compact, hence finite-dimensional by Riesz's lemma. A contradiction argument with Riesz's lemma shows $R(I - T)$ is closed, and the closed range theorem gives $R(I - T) = \ker(I - T^*)^\perp$. Descending/ascending chain arguments on $R((I - T)^n)$ and $\ker((I - T)^n)$ establish that injectivity and surjectivity are equivalent, and homotopy/duality with $I - T^*$ (compact by Schauder's theorem) yields $\dim \ker(I - T) = \dim \ker(I - T^*)$.

## Fidelity

This is Brezis (2011), Theorem 6.6, printed p. 160. Finite-dimensionality is `FiniteDimensional ℝ`, dimension is `Module.finrank ℝ`, and the Banach adjoint is `(T.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)`. Vacuity check: holds for any compact operator on any real Banach space (including finite-dimensional spaces), with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.fredholm_alternative`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

```lean
AnalysisBase.FunctionalAnalysis.fredholm_alternative.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) (hT : IsCompactOperator ⇑T) :
  FiniteDimensional ℝ ↥(↑(ContinuousLinearMap.id ℝ E - T)).ker ∧
    IsClosed ↑(↑(ContinuousLinearMap.id ℝ E - T)).range ∧
      (↑(ContinuousLinearMap.id ℝ E - T)).range =
          Submodule.orthogonalBilin (topDualPairing ℝ E)
            (↑(ContinuousLinearMap.id ℝ (StrongDual ℝ E) - ContinuousLinearMap.precomp ℝ T)).ker ∧
        (Function.Injective ⇑(ContinuousLinearMap.id ℝ E - T) ↔
            Function.Surjective ⇑(ContinuousLinearMap.id ℝ E - T)) ∧
          Module.finrank ℝ ↥(↑(ContinuousLinearMap.id ℝ E - T)).ker =
            Module.finrank ℝ
              ↥(↑(ContinuousLinearMap.id ℝ (StrongDual ℝ E) - ContinuousLinearMap.precomp ℝ T)).ker
```

**Proof record:** [[Fredholm-Alternative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
