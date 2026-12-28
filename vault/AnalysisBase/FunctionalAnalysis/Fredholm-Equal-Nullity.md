---
type: "theorem"
title: "Equality of Primal and Dual Fredholm Nullities"
summary: "For a compact operator T on a real or complex Banach space and nonzero scalar mu, ker(mu I - T) and ker(mu I - T*) are both finite-dimensional and have the same dimension."
tags: ["analysis", "functional-analysis", "compact-operators", "fredholm"]
aliases: ["Friedman Theorem 5.2.9"]
lean: ["AnalysisBase.FunctionalAnalysis.finiteDimensional_and_finrank_ker_smul_id_sub_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ be a Banach space over $\mathbb{K}$, let $T : X \to X$ be a compact continuous $\mathbb{K}$-linear operator with Banach adjoint $T^* : X^* \to X^*$, and let $\mu \in \mathbb{K}$ with $\mu \ne 0$. Then both $\ker(\mu I - T)$ and $\ker(\mu I_{X^*} - T^*)$ are finite-dimensional over $\mathbb{K}$, and

$$\dim_{\mathbb{K}} \ker(\mu I - T) = \dim_{\mathbb{K}} \ker(\mu I_{X^*} - T^*).$$

## Why it matters

Establishes that $\mu I - T$ has Fredholm index $0$ for every compact operator $T$ and nonzero $\mu$ over $\mathbb{R}$ or $\mathbb{C}$: the primal and dual homogeneous equations have the same finite number of linearly independent solutions.

## Proof idea

Rescale to $I - T_0$ with $T_0 = \mu^{-1} T$ compact; by Schauder's theorem $T_0^*$ is also compact, so both kernels are finite-dimensional. If $\dim \ker(I - T_0) < \dim \ker(I - T_0^*)$, constructing a finite-rank perturbation $F$ using dual bases and Hahn–Banach produces a compact operator $T_0 + F$ for which $I - (T_0 + F)$ is injective yet not surjective, contradicting the Fredholm alternative; the reverse inequality follows by the dual construction.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 5.2.9, printed pp. 192–193 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Explicitly asserts `FiniteDimensional 𝕜` on both kernels alongside `Module.finrank` equality so that `finrank = 0` cannot mask infinite-dimensionality. Vacuity check: holds for any compact `T : X →L[𝕜] X` on a Banach space and `μ ≠ 0`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.finiteDimensional_and_finrank_ker_smul_id_sub_eq`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

```lean
AnalysisBase.FunctionalAnalysis.finiteDimensional_and_finrank_ker_smul_id_sub_eq.{u_1, u_2}
  {𝕜 : Type u_1} {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (T : X →L[𝕜] X) (hT : IsCompactOperator ⇑T) {μ : 𝕜} (hμ : μ ≠ 0) :
  FiniteDimensional 𝕜 ↥(↑(μ • ContinuousLinearMap.id 𝕜 X - T)).ker ∧
    FiniteDimensional 𝕜
        ↥(↑(μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - ContinuousLinearMap.precomp 𝕜 T)).ker ∧
      Module.finrank 𝕜 ↥(↑(μ • ContinuousLinearMap.id 𝕜 X - T)).ker =
        Module.finrank 𝕜
          ↥(↑(μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - ContinuousLinearMap.precomp 𝕜 T)).ker
```

**Proof record:** [[Fredholm-Equal-Nullity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
