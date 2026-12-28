---
type: "theorem"
title: "Sobolev inequality on a bounded Lipschitz domain"
summary: "For 1 ≤ p < n + 1 on a bounded open subset of ℝ^{n+1} with Lipschitz boundary, ‖u‖_{L^{p*}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)} with 1/p* = 1/p − 1/(n + 1)."
tags: ["analysis", "sobolev-spaces", "sobolev-inequalities", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_eLpNorm_le_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzExtension"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]), $1\le p$, and $p^*<\infty$ with
$\frac1{p^*}+\frac1{n+1}=\frac1p$. There is a finite constant $C$ such that
$$\|u\|_{L^{p^*}(\Omega)}\le C\,\|u\|_{W^{1,p}(\Omega)}\qquad\text{for all }u\in W^{1,p}(\Omega).$$

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

It is the embedding behind the Poincaré–Sobolev inequalities on domains and the interpolation
inequalities of elliptic regularity, for functions without zero boundary values.

## Proof idea

Apply the Gagliardo–Nirenberg–Sobolev inequality on $\mathbb R^{n+1}$ to the extension $Eu$
([[Lipschitz-Domain-Extension]]): $\|u\|_{L^{p^*}(\Omega)}\le\|Eu\|_{L^{p^*}}\le
C_0\|\nabla Eu\|_{L^p}\le C_0\|E\|\,\|u\|_{W^{1,p}(\Omega)}$.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 2, p. 279, states this for
bounded $U$ with $C^1$ boundary and $1\le p<n$; here the boundary is Lipschitz and the dimension is
$n+1$, so the condition $p<n+1$ is encoded by $p^*<\infty$ in the exponent relation. The norm on
$W^{1,p}(\Omega)$ is TauCeti's, the $L^p$ norm of $(u,\nabla u)$ with the Euclidean norm on pairs,
which is equivalent to Evans's. The constant depends on $p$ and $\Omega$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzExtension`

**Lean:** `AnalysisBase.Sobolev.exists_eLpNorm_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

```lean
AnalysisBase.Sobolev.exists_eLpNorm_le_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p pstar : ENNReal} [Fact (1 ≤ p)]
  (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (↑(n + 1))⁻¹ = p⁻¹) :
  ∃ C,
    C ≠ ⊤ ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        MeasureTheory.eLpNorm (↑↑(TauCeti.W1p.value u)) pstar (MeasureTheory.volume.restrict ↑Ω) ≤
          C * ‖u‖ₑ
```

**Proof record:** [[Lipschitz-Domain-Sobolev-Embedding.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
