---
type: "theorem"
title: "Spectrum of a Compact Operator on an Infinite-Dimensional Banach Space"
summary: "For a compact operator T on an infinite-dimensional real Banach space, 0 lies in the spectrum, every nonzero spectral value is an eigenvalue, and the nonzero spectrum is either finite or a sequence tending to 0."
tags: ["analysis", "functional-analysis", "compact-operators", "spectral-theory"]
aliases: ["Brezis Theorem 6.8", "Riesz-Schauder Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.compact_operator_spectrum"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be an infinite-dimensional real Banach space and let $T : E \to E$ be a compact continuous linear operator. Then:
- $0 \in \sigma(T)$;
- $\sigma(T) \setminus \{0\} = \{\mu \in \mathbb{R} \mid \mu \text{ is an eigenvalue of } T\} \setminus \{0\}$;
- either $\sigma(T) \setminus \{0\}$ is finite, or there exists an injective sequence $u : \mathbb{N} \to \mathbb{R}$ whose range is $\sigma(T) \setminus \{0\}$ and which converges to $0$ as $n \to \infty$.

## Why it matters

This describes the discrete structure of the spectrum of compact operators, laying the foundation for eigenfunction expansions and spectral theory of compact resolvents of elliptic PDEs.

## Proof idea

If $0 \notin \sigma(T)$, then $T$ is invertible and $I = T \circ T^{-1}$ would be compact, contradicting infinite-dimensionality of $E$. For $\lambda \ne 0$, applying the Fredholm alternative to $I - \lambda^{-1} T$ shows $\lambda \in \sigma(T)$ if and only if $\lambda$ is an eigenvalue. Finally, if infinitely many distinct eigenvalues remained bounded away from $0$, Riesz's lemma applied to their nested eigenspaces would produce a bounded sequence whose images under $T$ have no convergent subsequence, contradicting compactness.

## Fidelity

This is Brezis (2011), Theorem 6.8, printed p. 164. The spectrum is Mathlib's `spectrum ℝ T`, eigenvalues are `Module.End.HasEigenvalue (T : Module.End ℝ E) μ`, and infinite-dimensionality is `¬ FiniteDimensional ℝ E`. Vacuity check: satisfied by any compact operator on an infinite-dimensional real Banach space (e.g., $T = 0$ on $\ell^2(\mathbb{N})$, where $\sigma(T) = \{0\}$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators`

**Lean:** `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

```lean
AnalysisBase.FunctionalAnalysis.compact_operator_spectrum.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hE : ¬FiniteDimensional ℝ E)
  (T : E →L[ℝ] E) (hT : IsCompactOperator ⇑T) :
  0 ∈ spectrum ℝ T ∧
    spectrum ℝ T \ {0} = {μ | Module.End.HasEigenvalue (↑T) μ} \ {0} ∧
      ((spectrum ℝ T \ {0}).Finite ∨
        ∃ u,
          Function.Injective u ∧
            Set.range u = spectrum ℝ T \ {0} ∧ Filter.Tendsto u Filter.atTop (nhds 0))
```

**Proof record:** [[Compact-Operator-Spectrum.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
