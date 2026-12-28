---
type: "theorem"
title: "Fredholm Solvability via Annihilators for Primal and Adjoint Operators"
summary: "For a compact operator T on a real or complex Banach space and nonzero scalar mu, range(mu I - T) = ker(mu I - T*)^perp and range(mu I - T*) = ker(mu I - T)^perp."
tags: ["analysis", "functional-analysis", "compact-operators", "fredholm"]
aliases: ["Friedman Theorem 5.2.4"]
lean: ["AnalysisBase.FunctionalAnalysis.range_smul_id_sub_eq_orthogonalBilin_ker"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $X$ be a Banach space over $\mathbb{K}$, let $T : X \to X$ be a compact continuous $\mathbb{K}$-linear operator with Banach adjoint $T^* : X^* \to X^*$, and let $\mu \in \mathbb{K}$ with $\mu \ne 0$. Then:
- $\operatorname{range}(\mu I - T) = \ker(\mu I_{X^*} - T^*)^\perp = \{y \in X \mid \forall f \in \ker(\mu I_{X^*} - T^*),\; f(y) = 0\}$;
- $\operatorname{range}(\mu I_{X^*} - T^*) = \ker(\mu I - T)^\perp = \{g \in X^* \mid \forall x \in \ker(\mu I - T),\; g(x) = 0\}$.

## Why it matters

This gives the exact compatibility conditions for solving both the primal equation $(\mu I - T) x = y$ and the adjoint equation $(\mu I - T^*) y^* = x^*$ in real or complex Banach spaces.

## Proof idea

Scaling by $\mu^{-1}$ reduces to $I - T_0$ with $T_0 = \mu^{-1} T$ compact. Riesz's lemma shows that $\operatorname{range}(I - T_0)$ is closed, and the closed-range theorem over $\mathbb{K}$ (via open mapping and Hahn–Banach) yields both biorthogonal range identities simultaneously.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 5.2.4, printed p. 190 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`), writing `μ` for Friedman's `λ`. Extends `CompactOperators.fredholm_alternative` by covering arbitrary `μ ≠ 0`, complex scalars (`[RCLike 𝕜]`), and the dual range identity `range(μI - T*) = ker(μI - T)^⊥`. Vacuity check: holds for any compact `T : X →L[𝕜] X` on a Banach space and `μ ≠ 0`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.CompactComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.range_smul_id_sub_eq_orthogonalBilin_ker`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

```lean
AnalysisBase.FunctionalAnalysis.range_smul_id_sub_eq_orthogonalBilin_ker.{u_1, u_2} {𝕜 : Type u_1}
  {X : Type u_2} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  (T : X →L[𝕜] X) (hT : IsCompactOperator ⇑T) {μ : 𝕜} (hμ : μ ≠ 0) :
  (↑(μ • ContinuousLinearMap.id 𝕜 X - T)).range =
      Submodule.orthogonalBilin (topDualPairing 𝕜 X)
        (↑(μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - ContinuousLinearMap.precomp 𝕜 T)).ker ∧
    (↑(μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) - ContinuousLinearMap.precomp 𝕜 T)).range =
      Submodule.orthogonalBilin (topDualPairing 𝕜 X).flip
        (↑(μ • ContinuousLinearMap.id 𝕜 X - T)).ker
```

**Proof record:** [[Fredholm-Solvability-Annihilators.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
