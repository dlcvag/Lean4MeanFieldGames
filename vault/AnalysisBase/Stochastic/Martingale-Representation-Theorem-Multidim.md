---
type: "theorem"
title: "The martingale representation theorem in $n$ dimensions"
summary: "For an n-dimensional Brownian motion and the filtration of Definition 3.1.2, every martingale M with M_t ∈ L²(P) is M_t = E[M_0] + Σ_j ∫_0^t g_j dB_j for one process g in V^n(0, t) for every t, unique almost everywhere (Øksendal, Theorem 4.3.4)."
tags: ["analysis", "stochastic", "brownian-motion", "ito-integral", "martingale", "martingale-representation", "oksendal"]
aliases: ["Oksendal Theorem 4.3.4, n-dimensional", "martingale representation theorem in n dimensions"]
lean: ["AnalysisBase.Stochastic.exists_martingale_representation_multidim", "AnalysisBase.Stochastic.martingale_representation_unique_multidim"]
challenge: "Challenges.AnalysisBase.Stochastic.MartingaleRepresentationMultidim"
task: "OKSENDAL-MARTINGALE-REPRESENTATION-THEOREM-MULTIDIM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B=(B_1,\dots,B_n)$ be an $n$-dimensional pre-Brownian motion started at $0$, jointly measurable with almost every path continuous, and let $(\mathcal F_t)_{t\ge0}$ be the filtration $\mathcal F_t^{(n)}$ of Definition 3.1.2 ([[Brownian-Motion-Augmented-Filtration-Multidim]]).

1. (Existence.) Every martingale $(M_t)_{t\ge0}$ for $\mathcal F$ with $E[M_t^2]<\infty$ for all $t$ is
$$M_t=E[M_0]+\sum_{j=1}^n\int_0^tg_j(s,\omega)\,dB_j(s)\qquad\text{almost surely, for each }t\ge0,$$
for one process $g=(g_1,\dots,g_n)$ with each $g_j$ in $\mathcal V(0,t)$ for every $t\ge0$ ([[Ito-Class]]).
2. (Uniqueness.) Two such $g$ agree almost everywhere on $[0,t]\times\Omega$ for $dt\otimes P$, coordinate by coordinate, for every $t\ge0$. For uniqueness $B$ need only be a pre-Brownian motion with measurable values.

An $n$-dimensional pre-Brownian motion is meant in the sense of [[Brownian-Motion]]. The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

This is Theorem 4.3.4 as the book states it; the case $n=1$ is [[Martingale-Representation-Theorem]]. Every square integrable martingale of the Brownian filtration in $n$ dimensions is a sum of Itô integrals against the coordinates, so it has a continuous version.

## Proof idea

As for $n=1$ ([[Martingale-Representation-Theorem]]): apply [[Ito-Representation-Theorem-Multidim]] to $M_N$ on each $[0,N]$; the martingale property of the integral (Corollary 3.2.6, coordinate by coordinate) and uniqueness make the representations agree on common intervals, and they glue to one process.

## Fidelity

Øksendal (6th edition), Theorem 4.3.4, printed pp. 53–54: if $B$ is $n$-dimensional and $M_t$ is an $\mathcal F_t^{(n)}$-martingale for $P$ with $M_t\in L^2(P)$ for all $t\ge0$, then one and only one $g$, in $\mathcal V^{(n)}(0,t)$ for all $t\ge0$, satisfies $M_t(\omega)=E[M_0]+\int_0^tg(s,\omega)dB(s)$ a.s., for all $t\ge0$. Differences, all deliberate and to be confirmed by the owner:

- $g\in\mathcal V^{(n)}(0,t)$ and $\int_0^tg\,dB$ are written as in [[Ito-Representation-Theorem-Multidim]]: a family `g : Fin n → ℝ≥0 → Ω → ℝ` and $\sum_j\int_0^tg_j\,dB_j$.
- "a.s., for all $t\ge0$" is read as almost surely for each $t$, since nothing makes $M$ continuous, as in [[Martingale-Representation-Theorem]].
- "Unique" is read as unique up to $dt\otimes P$-null sets on each $[0,t]\times\Omega$, coordinate by coordinate; existence and uniqueness are two theorems. $B$ is jointly measurable with almost every path continuous in the existence statement only.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Stochastic.MartingaleRepresentationMultidim`

**Lean:** `AnalysisBase.Stochastic.exists_martingale_representation_multidim`, in `AnalysisBase.Stochastic.MartingaleRepresentationMultidim`

```lean
AnalysisBase.Stochastic.exists_martingale_representation_multidim.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B 0 P)
  (hBm : ∀ (t : NNReal), MeasureTheory.StronglyMeasurable (B t))
  (hBj : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (hℱ :
    ∀ (t : NNReal),
      ↑ℱ t =
        ↑(MeasureTheory.Filtration.natural B hBm) t ⊔
          MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
  {M : NNReal → Ω → ℝ} (hM : MeasureTheory.Martingale M ℱ P)
  (hM2 : ∀ (t : NNReal), MeasureTheory.MemLp (M t) 2 P) :
  ∃ g,
    (∀ (j : Fin n),
        Measurable (Function.uncurry (g j)) ∧
          MeasureTheory.Adapted ℱ (g j) ∧
            ∀ (t : NNReal),
              MeasureTheory.MemLp (Function.uncurry (g j)) 2
                ((AnalysisBase.Stochastic.timeVolume 0 t).prod P)) ∧
      ∀ (t : NNReal),
        M t =ᵐ[P] fun ω =>
          ∫ (ω' : Ω), M 0 ω' ∂P +
            ∑ j, ↑↑(AnalysisBase.Stochastic.itoIntegral (fun s ω => (B s ω).ofLp j) ℱ P 0 t (g j)) ω
```

**Proof record:** [[Martingale-Representation-Theorem-Multidim.proof]]

## Lean dependencies

- [[Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
<!-- generated:end -->
