---
type: "theorem"
title: "Lebesgue decomposition of the derivative of a function of locally bounded variation"
summary: "A Radon measure on an open set with a unit density splits into a part absolutely continuous with respect to Lebesgue measure, with a locally integrable vector density, and a part carried by a Lebesgue-null Borel set."
tags: ["analysis", "bounded-variation", "measure-theory"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bvLoc_lebesgue_decomposition"]
challenge: "Challenges.AnalysisBase.BoundedVariation.StructureTheorem"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $E=\mathbb R^d$ with the Euclidean norm and Lebesgue measure $\mathcal L^d$, as in [[Bounded-Variation]], and $U\subseteq E$ **open**. Let $\mu$ be a Borel measure on $E$ with $\mu(E\setminus U)=0$ and $\mu(K)<\infty$ for every compact $K\subseteq U$, and let $\sigma:E\to E$ be $\mu$-almost everywhere equal to a strongly measurable map, with $|\sigma(x)|=1$ for $\mu$-a.e. $x$ (for instance the measure and density of [[BV-Loc-Structure-Theorem]]). Then there are a map $g:E\to E$ and a Borel set $N\subseteq E$ such that

* $\mathcal L^d(N)=0$;
* $g$ is locally integrable on $U$;
* the restriction of $\mu$ to $E\setminus N$ is absolutely continuous with respect to $\mathcal L^d$;
* for every compact $K\subseteq U$ and every Borel set $A\subseteq K$,
$$\int_{A\setminus N}\sigma\,d\mu=\int_Ag\,dx,$$
as $E$-valued Bochner integrals.

In other words, the vector measure $\sigma\mu$ on $U$ is the sum of $\mathcal L^d\,g$ and $\sigma\,(\mu\llcorner N)$, the first absolutely continuous with respect to $\mathcal L^d$ and the second carried by a null set.

## Why it matters

It identifies the density $Df=g$ of the absolutely continuous part of the derivative $[Df]=\sigma\|Df\|$ of a function of locally bounded variation, and its singular part $[Df]_s=\sigma(\|Df\|\llcorner N)$, which are the objects of the later chapters on BV functions and sets of finite perimeter. It applies to the pair of [[BV-Loc-Structure-Theorem]], and, for sets of finite mass, the corresponding statement for the finite theory is [[BV-Coordinate-Derivative-Lebesgue-Decomposition]].

## Proof idea

The measure $\mu$ is $\sigma$-finite, because $\mu(E\setminus U)=0$ and $U$ is exhausted by compact sets of finite measure (the project's open exhaustion of $U$). Mathlib's Lebesgue decomposition of $\mu$ with respect to $\mathcal L^d$, $\mu=\mu_s+\rho\,\mathcal L^d$ with $\rho=d\mu/d\mathcal L^d$, gives a Borel set $S$ with $\mu_s(S)=0$ and $\mathcal L^d(E\setminus S)=0$. Put $N=E\setminus S$, a Borel null set. On $S$, $\mu$ coincides with $\rho\,\mathcal L^d$, so $\mu\llcorner N^c\ll\mathcal L^d$. Take a strongly measurable representative $\sigma'$ of $\sigma$ and set $g=\rho\,\sigma'$ on $S$ and $0$ on $N$. Since $\mu\{|\sigma'|>1\}=0$, $\rho=0$ a.e. on $\{|\sigma'|>1\}$, so $|g|\le\rho$ a.e. For compact $K\subseteq U$, $\int_K\rho\,dx\le\mu(K)<\infty$, so $g$ is integrable on $K$. The last identity is the formula $\int_B\sigma\,d\mu=\int_B\sigma\rho\,dx$ for the density of $\mu\llcorner S$, applied on $A\cap S$.

## Fidelity

Evans–Gariepy, revised edition, "More notation" after Notation (ii), printed pp. 196–197, with the Lebesgue Decomposition Theorem 1.31 (printed p. 52). The book sets $\mu^i=\|Df\|\sigma^i$ for $\sigma=(\sigma^1,\dots,\sigma^n)$, decomposes each as $\mu^i=\mu^i_{ac}+\mu^i_s$ with $\mu^i_{ac}\ll\mathcal L^n$ and $\mu^i_s\perp\mathcal L^n$ by Theorem 1.31, writes $\mu^i_{ac}=\mathcal L^nf_i$ with $f_i\in L^1_{\rm loc}(U)$, and sets $Df=(f_{x_1},\dots,f_{x_n})$, so that $[Df]=\mathcal L^nDf+[Df]_s$. Differences:

* Theorem 1.31 is stated for two Radon measures, and $\mu^i$ is a signed measure on $U$ (finite on compact sets), so the book's use of it needs an extension to signed measures, which the book does not spell out. The Lean avoids the signed measures: it decomposes the positive measure $\mu$ and carries $\sigma$ through the density.
* The Lean states the decomposition on one Borel null set $N$ common to all coordinates, with $\mu\llcorner N^c\ll\mathcal L^d$, and the identity of the vector integrals $\int_{A\setminus N}\sigma\,d\mu=\int_Ag\,dx$ on Borel sets $A$ inside a compact subset of $U$. This says that the absolutely continuous part of $\sigma\mu$ is $\sigma(\mu\llcorner N^c)=\mathcal L^dg$ and the singular part is $\sigma(\mu\llcorner N)$. The book's $[Df]_s=(\mu^1_s,\dots,\mu^n_s)$ is the same measure by the uniqueness of the Lebesgue decomposition, which the Lean does not state: the Lean statement gives *a* decomposition and does not assert that it is unique.
* The statement is for any $\mu$ and $\sigma$ with the stated properties, not only for $\|Df\|$ and its density; it does not mention $f$. The book's $U$ is open throughout, and here $U$ is assumed open, as the book does (the set $N$ and the exhaustion need it).
* $g$ and the identity are for $A$ inside a compact subset of $U$, which is where $\sigma\mu$ is a finite vector measure; the book's statement $Df\in L^1_{\rm loc}(U;\mathbb R^n)$ is the local integrability of $g$ on $U$.
* The Lean writes $\mu\llcorner N^c\ll\mathcal L^d$ (absolute continuity of the restriction), which is $\mu_{ac}=\mu\llcorner N^c$; the singular part $\mu\llcorner N$ is concentrated on the null set $N$, as required by $\mu_s\perp\mathcal L^d$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.StructureTheorem`

**Lean:** `AnalysisBase.BoundedVariation.bvLoc_lebesgue_decomposition`, in `AnalysisBase.BoundedVariation.StructureTheorem`

```lean
AnalysisBase.BoundedVariation.bvLoc_lebesgue_decomposition {d : ℕ}
  {U : Set (AnalysisBase.BoundedVariation.E d)} (hU : IsOpen U)
  {μ : MeasureTheory.Measure (AnalysisBase.BoundedVariation.E d)}
  {σ : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d} (hμ : μ Uᶜ = 0)
  (hμK : ∀ (K : Set (AnalysisBase.BoundedVariation.E d)), IsCompact K → K ⊆ U → μ K < ⊤)
  (hσm : MeasureTheory.AEStronglyMeasurable σ μ)
  (hσ : ∀ᵐ (x : AnalysisBase.BoundedVariation.E d) ∂μ, ‖σ x‖ = 1) :
  ∃ g N,
    MeasurableSet N ∧
      MeasureTheory.volume N = 0 ∧
        MeasureTheory.LocallyIntegrableOn g U MeasureTheory.volume ∧
          (μ.restrict Nᶜ).AbsolutelyContinuous MeasureTheory.volume ∧
            ∀ (K : Set (AnalysisBase.BoundedVariation.E d)),
              IsCompact K →
                K ⊆ U →
                  ∀ (A : Set (AnalysisBase.BoundedVariation.E d)),
                    MeasurableSet A →
                      A ⊆ K →
                        ∫ (x : AnalysisBase.BoundedVariation.E d) in A ∩ Nᶜ, σ x ∂μ =
                          ∫ (x : AnalysisBase.BoundedVariation.E d) in A, g x
```

**Proof record:** [[BV-Loc-Lebesgue-Decomposition.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
