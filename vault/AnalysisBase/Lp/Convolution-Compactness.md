---
type: "theorem"
title: "Compactness of Convolution with an $L^1$ Kernel"
summary: "Convolution with a fixed kernel G ∈ L¹(ℝᵈ) maps any bounded family in Lᵖ(ℝᵈ) (1 ≤ p < ∞) into Lᵖ(ℝᵈ) with compact closure after restriction to any finite-measure measurable set Ω."
tags: ["lp-spaces", "convolution", "compactness", "kolmogorov-riesz"]
aliases: ["Convolution-Compactness", "Brezis Corollary 4.28"]
lean: ["AnalysisBase.Lp.convolution_compactness"]
challenge: "Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $p \in [1, \infty)$ ($1 \le p$ and $p \ne \infty$). Let $G \in L^1(\mathbb{R}^d)$, and let $(u_i)_{i \in \iota}$ be a bounded family in $L^p(\mathbb{R}^d)$. Then for every measurable set $\Omega \subseteq \mathbb{R}^d$ of finite Lebesgue measure ($\operatorname{vol}(\Omega) < \infty$):

1. $G \star u_i \in L^p(\mathbb{R}^d)$ for every $i \in \iota$;
2. the closure of the restricted family $((G \star u_i)\vert_\Omega)_{i \in \iota}$ in $L^p(\Omega)$ is compact.

## Why it matters

Convolution operators with integrable kernels (such as heat kernels, Bessel potentials, and mollifiers) are compact from $L^p(\mathbb{R}^d)$ to $L^p(\Omega)$ on bounded domains, providing a clean route to compactness of solution operators in PDEs.

## Proof idea

By Young's convolution inequality, $G \star u_i \in L^p(\mathbb{R}^d)$ with $\|G \star u_i\|_{L^p} \le \|G\|_{L^1} \|u_i\|_{L^p}$, so the convolved family is bounded in $L^p(\mathbb{R}^d)$. Similarly, $(G \star u_i)(\cdot + h) - (G \star u_i) = (G(\cdot + h) - G) \star u_i$ almost everywhere, so $\| (G \star u_i)(\cdot + h) - (G \star u_i) \|_{L^p} \le \|G(\cdot + h) - G\|_{L^1} \|u_i\|_{L^p}$. Continuity of translation in $L^1(\mathbb{R}^d)$ gives uniform translation equicontinuity, and the local Kolmogorov–Riesz theorem (`kolmogorov_riesz_local`) concludes compactness of the closure in $L^p(\Omega)$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.5, Corollary 4.28, printed p. 114.
- **Differences:** Exact match on `EuclideanSpace ℝ (Fin d)` for all $1 \le p < \infty$ (including $p = 1$) and any measurable set $\Omega$ of finite Lebesgue measure.
- **Vacuity check:** Asserting `∃ hconv : ∀ i, MemLp (G ⋆ u i) p volume, IsCompact ...` ensures that the convolutions lie in $L^p(\mathbb{R}^d)$ before restricting to $\Omega$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Corollary 4.28, p. 114] generalized: the book takes $F = G \star B$ for a bounded set $B \subseteq L^p(\mathbb{R}^N)$ and says $F|_\Omega$ has compact closure in $L^p(\Omega)$; ours takes a bounded indexed family and also states that each $G \star u_i$ lies in $L^p(\mathbb{R}^d)$ (printed in Theorem 4.15); same range $1 \le p < \infty$. Anchor: "Let G be a fixed function".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries`

**Lean:** `AnalysisBase.Lp.convolution_compactness`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

```lean
AnalysisBase.Lp.convolution_compactness.{u_1} {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
  {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : MeasureTheory.Integrable G MeasureTheory.volume)
  {ι : Type u_1} {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  (hu : ∀ (i : ι), MeasureTheory.MemLp (u i) p MeasureTheory.volume)
  (h_bdd : Bornology.IsBounded (Set.range fun i => MeasureTheory.MemLp.toLp (u i) ⋯))
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_fin : MeasureTheory.volume Ω < ⊤) :
  ∃ (hconv :
    ∀ (i : ι),
      MeasureTheory.MemLp
        (MeasureTheory.convolution G (u i) (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
        MeasureTheory.volume),
    IsCompact
      (closure
        (Set.range fun i =>
          MeasureTheory.MemLp.toLp
            (MeasureTheory.convolution G (u i) (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume)
            ⋯))
```

**Proof record:** [[Convolution-Compactness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
